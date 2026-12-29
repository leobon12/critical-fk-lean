import CriticalFK.P1676Jump

/-! P1676: two independent Cauchy paths. After a rational time `q`, the second path satisfies no relation whose other terms are special
values before `q` and values of the first path. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1676
open F04 MoT.Lev P143 P1644

variable {μ : Measure SP} {F : Set ℝ≥0}

/-- `x` is a special value of `f` at the time `t`; `g` is the other path, `F` the fixed times. -/
def Pl (F : Set ℝ≥0) (f g : ℝ≥0 → ℝ) (t : ℝ≥0) (x : ℝ) : Prop := Val f t x ∧ (t ∈ F ∨ J f t ∨ J g t ∨ (BackAt f t x ∧ FwdAt f t x))

/-- `x` is zero, or a special value of one of the paths before `q`. -/
def PAt (F : Set ℝ≥0) (q : ℝ≥0) (f g : ℝ≥0 → ℝ) (t : ℝ≥0) (x : ℝ) : Prop := x = 0 ∨ (t < q ∧ (Pl F f g t x ∨ Pl F g f t x))

theorem PAt.symm {q t : ℝ≥0} {f g : ℝ≥0 → ℝ} {x : ℝ} (h : PAt F q f g t x) : PAt F q g f t x := h.imp_right fun h => ⟨h.1, h.2.symm⟩

theorem pl_countable (hF : F.Countable) (u v : SP) : {x | ∃ t, Pl F u.val v.val t x}.Countable := by
  have h1 : (⋃ t ∈ F ∪ {t | J v.val t}, ({u.val t, Function.leftLim u.val t} : Set ℝ)).Countable :=
    (hF.union (MoT.S32L4.countable_jumps v.property)).biUnion fun t _ => (Set.toFinite _).countable
  refine (h1.union (spec_countable u)).mono ?_
  rintro x ⟨t, h2, h3 | h3 | h3 | h3⟩
  · exact .inl (mem_iUnion₂.2 ⟨t, .inl h3, h2.imp Eq.symm fun h => h.symm⟩)
  · exact .inr ⟨t, h2, .inr (.inl h3)⟩
  · exact .inl (mem_iUnion₂.2 ⟨t, .inr h3, h2.imp Eq.symm fun h => h.symm⟩)
  · exact .inr ⟨t, h2, .inr (.inr h3)⟩

theorem past_countable (hF : F.Countable) (q : ℝ≥0) (u v : SP) : {x | ∃ t, PAt F q u.val v.val t x}.Countable := by
  refine (((pl_countable hF u v).union (pl_countable hF v u)).union (countable_singleton 0)).mono ?_
  rintro x ⟨t, h | ⟨-, h | h⟩⟩
  · exact .inr h
  · exact .inl (.inl ⟨t, h⟩)
  · exact .inl (.inr ⟨t, h⟩)

theorem Pl.sh {q t : ℝ≥0} {u v u' v' : SP} (H : Sh q 0 u.val u'.val) (H' : Sh q 0 v.val v'.val) (ht : t < q) {x : ℝ}
    (h : Pl F u.val v.val t x) : Pl F u'.val v'.val t x := by
  have h1 := H.val u.property ht h.1
  rw [zero_add] at h1
  refine ⟨h1, h.2.imp_right fun h => h.imp (H.jump u.property ht) fun h => h.imp (H'.jump v.property ht) fun h => ?_⟩
  have h2 := H.back ht h.1
  have h3 := H.fwd ht h.2
  rw [zero_add] at h2 h3
  exact ⟨h2, h3⟩

theorem PAt.stop {q t : ℝ≥0} {u v : SP} {x : ℝ} (h : PAt F q u.val v.val t x) : PAt F q u.val (stopS q v).val t x := by
  have H : Sh q 0 u.val u.val := fun r _ => (zero_add _).symm
  have H' : Sh q 0 v.val (stopS q v).val := fun r hr => by rw [stopS_val, min_eq_left hr.le, zero_add]
  exact h.imp_right fun ⟨h1, h2⟩ => ⟨h1, h2.imp (Pl.sh H H' h1) (Pl.sh H' H h1)⟩

section meas
variable {X : Type*} [MeasurableSpace X]

theorem meas_Pl (hF : F.Countable) {u v : X → SP} (hu : Measurable u) (hv : Measurable v) {t : X → ℝ≥0} (ht : Measurable t) {x : X → ℝ}
    (hx : Measurable x) : MeasurableSet {a | Pl F (u a).val (v a).val (t a) (x a)} :=
  (meas_Val hu ht hx).inter ((ht hF.measurableSet).union ((meas_J hu ht).union ((meas_J hv ht).union
    ((meas_back hu ht hx).inter (meas_fwd hu ht hx)))))

theorem meas_PAt (hF : F.Countable) (q : ℝ≥0) {u v : X → SP} (hu : Measurable u) (hv : Measurable v) {t : X → ℝ≥0} (ht : Measurable t)
    {x : X → ℝ} (hx : Measurable x) : MeasurableSet {a | PAt F q (u a).val (v a).val (t a) (x a)} :=
  (measurableSet_eq_fun hx measurable_const).union ((measurableSet_lt ht measurable_const).inter
    ((meas_Pl hF hu hv ht hx).union (meas_Pl hF hv hu ht hx)))

end meas

/-- Fubini: the first path, the past of the second and the future of the second are independent. -/
theorem cond_ae (hμ : IsC μ) (q : ℝ≥0) {E : Set (SP × (SP × SP))} (hE : ∀ (ν : Measure (SP × (SP × SP))) [SFinite ν], NullMeasurableSet E ν)
    (h : ∀ᵐ u ∂μ, ∀ r, ∀ᵐ s ∂μ, (u, (r, s)) ∉ E) : ∀ᵐ p ∂μ.prod μ, (p.1, (stopS q p.2, shift q p.2)) ∉ E := by
  have := hμ.prob
  let φ : SP × SP → SP × (SP × SP) := fun p => (p.1, (stopS q p.2, shift q p.2))
  have hφ : Measurable φ := measurable_fst.prodMk (((measurable_stopS q).comp measurable_snd).prodMk ((measurable_shift q).comp measurable_snd))
  refine ae_swap (A := φ ⁻¹' E) (null_pre hφ hE _) ?_
  filter_upwards [h] with u hu
  exact split_ae hμ q (E := Prod.mk u ⁻¹' E) (fun ν _ => null_pre measurable_prodMk_left hE ν) (.of_forall fun w => hu _)

/-- What a relation reads: both paths (the second one cut at `q`), the numbers of the past, the time after `q`. -/
abbrev Rd (N : ℕ) := ((SP × SP) × SP) × ((Fin N → ℝ) × ℝ≥0)

/-- **The general step**: a relation which fails almost surely for fixed numbers fails for all numbers of the past. -/
theorem after (hμ : IsC μ) (hF : F.Countable) (q : ℝ≥0) {N : ℕ} {B : Set (Rd N)} (hB : MeasurableSet B)
    (h : ∀ᵐ u ∂μ, ∀ r, ∀ x : Fin N → ℝ, ∀ᵐ s ∂μ, ∀ T, 0 < T → (((u, r), s), (x, T)) ∉ B) :
    ∀ᵐ p ∂μ.prod μ, ∀ (x : Fin N → ℝ) (τ : Fin N → ℝ≥0) (T : ℝ≥0), (∀ k, PAt F q p.1.val p.2.val (τ k) (x k)) → q < T →
      (((p.1, stopS q p.2), shift q p.2), (x, T - q)) ∉ B := by
  let E : Set (SP × (SP × SP)) := {z | ∃ y : ((Fin N → ℝ) × ℝ≥0) × (Fin N → ℝ≥0), (z, y) ∈
    {w : (SP × (SP × SP)) × (((Fin N → ℝ) × ℝ≥0) × (Fin N → ℝ≥0)) | (∀ k, PAt F q w.1.1.val w.1.2.1.val (w.2.2 k) (w.2.1.1 k)) ∧
      0 < w.2.1.2 ∧ (((w.1.1, w.1.2.1), w.1.2.2), w.2.1) ∈ B}}
  have hE : ∀ (ν : Measure (SP × (SP × SP))) [SFinite ν], NullMeasurableSet E ν := fun ν _ => by
    refine MoT.Pf.S18_N7m.nullMeasurableSet_proj ν ?_
    refine MeasurableSet.inter ?_ ((measurableSet_lt measurable_const measurable_snd.fst.snd).inter ?_)
    · change MeasurableSet {w : (SP × (SP × SP)) × (((Fin N → ℝ) × ℝ≥0) × (Fin N → ℝ≥0)) | ∀ k, PAt F q w.1.1.val w.1.2.1.val (w.2.2 k) (w.2.1.1 k)}
      rw [ofPred_forall]
      exact .iInter fun k => meas_PAt hF q measurable_fst.fst measurable_fst.snd.fst ((measurable_pi_apply k).comp measurable_snd.snd)
        ((measurable_pi_apply k).comp measurable_snd.fst.fst)
    · exact (((measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_fst.snd.snd).prodMk measurable_snd.fst) hB
  have h1 := cond_ae hμ q hE (by
    filter_upwards [h] with u hu r
    have hc : {x : Fin N → ℝ | ∀ k, x k ∈ {x | ∃ t, PAt F q u.val r.val t x}}.Countable := countable_pi fun _ => past_countable hF q u r
    filter_upwards [(ae_ball_iff hc).2 fun x _ => hu r x] with s hs
    rintro ⟨⟨⟨x, T⟩, τ⟩, h2, h3, h4⟩
    exact hs x (fun k => ⟨τ k, h2 k⟩) T h3 h4)
  filter_upwards [h1] with p hp x τ T h2 h3 h4
  exact hp ⟨((x, T - q), τ), fun k => (h2 k).stop, tsub_pos_of_lt h3, h4⟩

/-- A path, read by the second part and the time. -/
theorem meas_two (a b : ℝ) {X : Type*} [MeasurableSpace X] {w : X → SP} (hw : Measurable w) {t : X → ℝ≥0} (ht : Measurable t) :
    Measurable fun x => a * Function.leftLim (w x).val (t x) + b * (w x).val (t x) :=
  ((meas_left hw ht).const_mul a).add ((meas_val hw ht).const_mul b)

theorem meas_sum {N : ℕ} (e : Fin N → ℤ) : Measurable fun x : Fin N → ℝ => ∑ k, (e k : ℝ) * x k :=
  Finset.measurable_sum _ fun k _ => (measurable_pi_apply k).const_mul _

/-- **One path after `q`** satisfies no relation, except the trivial one at a time without jump. -/
theorem one_after (hμ : IsC μ) (hF : F.Countable) (q : ℝ≥0) {N : ℕ} (e : Fin N → ℤ) (c : ℝ) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    ∀ᵐ p ∂μ.prod μ, ∀ (x : Fin N → ℝ) (τ : Fin N → ℝ≥0) (T : ℝ≥0), (∀ k, PAt F q p.1.val p.2.val (τ k) (x k)) → q < T →
      ∑ k, (e k : ℝ) * x k + (a * Function.leftLim p.2.val T + b * p.2.val T) = c → a + b = 0 ∧ ¬ J p.2.val T := by
  let B : Set (Rd N) := {y | ∑ k, (e k : ℝ) * y.2.1 k + (a + b) * y.1.1.2.val q + (a * Function.leftLim y.1.2.val y.2.2 + b * y.1.2.val y.2.2) = c ∧
    ¬ (a + b = 0 ∧ ¬ J y.1.2.val y.2.2)}
  have hB : MeasurableSet B := by
    refine (measurableSet_eq_fun ((((meas_sum e).comp measurable_snd.fst).add (((measurable_eval q).comp measurable_fst.fst.snd).const_mul _)).add
      (meas_two a b measurable_fst.snd measurable_snd.snd)) measurable_const).inter (MeasurableSet.compl ?_)
    exact (MeasurableSet.const _).inter (meas_J measurable_fst.snd measurable_snd.snd).compl
  have h1 := after hμ hF q hB (.of_forall fun u r x => by
    filter_upwards [rel_none hμ hab (c - ∑ k, (e k : ℝ) * x k - (a + b) * r.val q)] with s hs T hT
    rintro ⟨h2, h3⟩
    exact h3 (hs T hT (by simp only at h2; linarith)))
  filter_upwards [h1] with p hp x τ T h2 h3 h4
  by_contra h5
  refine hp x τ T h2 h3 ⟨?_, fun h6 => h5 ⟨h6.1, fun h7 => h6.2 fun h8 => h7 ?_⟩⟩
  · change ∑ k, (e k : ℝ) * x k + (a + b) * p.2.val (min q q) + (a * Function.leftLim (shift q p.2).val (T - q) + b * (shift q p.2).val (T - q)) = c
    rw [min_self, shift_left h3, shift_at h3, ← h4]; ring
  · change Function.leftLim (shift q p.2).val (T - q) = (shift q p.2).val (T - q) at h8
    rw [shift_left h3, shift_at h3] at h8; linarith

/-- **At a special time of the first path** the second one has no jump and its value satisfies no relation. -/
theorem other_after (hμ : IsC μ) (hF : F.Countable) (q : ℝ≥0) {N : ℕ} (e : Fin N → ℤ) (c a b a' b' : ℝ) :
    ∀ᵐ p ∂μ.prod μ, ∀ (x : Fin N → ℝ) (τ : Fin N → ℝ≥0) (T : ℝ≥0), (∀ k, PAt F q p.1.val p.2.val (τ k) (x k)) → q < T → Sp F p.1.val T →
      ∑ k, (e k : ℝ) * x k + (a * Function.leftLim p.1.val T + b * p.1.val T) + (a' * Function.leftLim p.2.val T + b' * p.2.val T) = c →
        a' + b' = 0 ∧ ¬ J p.2.val T := by
  have := hμ.prob
  let B : Set (Rd N) := {y | Sp F y.1.1.1.val (q + y.2.2) ∧ (∑ k, (e k : ℝ) * y.2.1 k +
    (a * Function.leftLim y.1.1.1.val (q + y.2.2) + b * y.1.1.1.val (q + y.2.2)) + (a' + b') * y.1.1.2.val q +
      (a' * Function.leftLim y.1.2.val y.2.2 + b' * y.1.2.val y.2.2) = c ∧ ¬ (a' + b' = 0 ∧ ¬ J y.1.2.val y.2.2))}
  have hB : MeasurableSet B := by
    have ht : Measurable fun y : Rd N => q + y.2.2 := measurable_snd.snd.const_add q
    refine (meas_Sp hF measurable_fst.fst.fst ht).inter ((measurableSet_eq_fun (((((meas_sum e).comp measurable_snd.fst).add
      (meas_two a b measurable_fst.fst.fst ht)).add (((measurable_eval q).comp measurable_fst.fst.snd).const_mul _)).add
      (meas_two a' b' measurable_fst.snd measurable_snd.snd)) measurable_const).inter (MeasurableSet.compl ?_))
    exact (MeasurableSet.const _).inter (meas_J measurable_fst.snd measurable_snd.snd).compl
  have h1 := after hμ hF q hB (by
    filter_upwards [sp_countable hμ hF] with u hu r x
    have hc : {T : ℝ≥0 | Sp F u.val (q + T)}.Countable := hu.preimage (add_right_injective q)
    have h2 : ∀ᵐ s ∂μ, ∀ T ∈ {T : ℝ≥0 | Sp F u.val (q + T)}, 0 < T → Function.leftLim s.val T = s.val T ∧
        (a' + b' ≠ 0 → s.val T ≠ (c - (∑ k, (e k : ℝ) * x k + (a * Function.leftLim u.val (q + T) + b * u.val (q + T)) + (a' + b') * r.val q)) / (a' + b')) := by
      refine (ae_ball_iff hc).2 fun T _ => ?_
      by_cases hT : 0 < T
      · filter_upwards [Jumps.no_fixed_jump hμ.levy T, value_ne hμ hT ((c - (∑ k, (e k : ℝ) * x k +
          (a * Function.leftLim u.val (q + T) + b * u.val (q + T)) + (a' + b') * r.val q)) / (a' + b'))] with s h3 h4 _
        exact ⟨h3, fun _ => h4⟩
      · exact .of_forall fun s h => absurd h hT
    filter_upwards [h2] with s hs T hT
    rintro ⟨h3, h4, h5⟩
    obtain ⟨h6, h7⟩ := hs T h3 hT
    simp only at h4
    rw [h6] at h4
    refine h5 ⟨?_, fun h => h h6⟩
    by_contra h8
    refine h7 h8 ?_
    rw [eq_div_iff h8]; linarith)
  filter_upwards [h1] with p hp x τ T h2 h3 h4 h5
  by_contra h6
  have e1 : q + (T - q) = T := add_tsub_cancel_of_le h3.le
  refine hp x τ T h2 h3 ⟨?_, ?_, fun h7 => h6 ⟨h7.1, fun h8 => h7.2 fun h9 => h8 ?_⟩⟩
  · change Sp F p.1.val (q + (T - q)); rw [e1]; exact h4
  · change ∑ k, (e k : ℝ) * x k + (a * Function.leftLim p.1.val (q + (T - q)) + b * p.1.val (q + (T - q))) + (a' + b') * p.2.val (min q q) +
      (a' * Function.leftLim (shift q p.2).val (T - q) + b' * (shift q p.2).val (T - q)) = c
    rw [min_self, e1, shift_left h3, shift_at h3, ← h5]; ring
  · change Function.leftLim (shift q p.2).val (T - q) = (shift q p.2).val (T - q) at h9
    rw [shift_left h3, shift_at h3] at h9; linarith

end CriticalFK.P1676
#print axioms CriticalFK.P1676.one_after
#print axioms CriticalFK.P1676.other_after
