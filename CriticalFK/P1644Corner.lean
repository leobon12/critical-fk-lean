import CriticalFK.P1644Fine
import CriticalFK.P105Cuts
import CriticalFK.P143Main
import CriticalFK.P1376Free
import CriticalFK.P1160Law

/-! P1644: the corner path, hence the path of every node of a fan, is typical. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1644
open F04 F04.Jumps P143 S07

/-- The two sides of a pair path. -/
def two (w : CadlagPath) : Fin 2 → SP := ![leftPath w, rightPath w]

theorem measurable_two : Measurable two := Measurable.of_eval fun i => by
  fin_cases i
  · exact measurable_leftPath
  · exact measurable_rightPath

/-- What is new at the raw path: no record at time 0, no return to a special value. -/
def Bad2 (W : Fin 2 → SP) (s t : ℝ≥0) (h : ℝ) : Prop := ∃ i j : Fin 2, i ≠ j ∧ (FwdAt (W i).val 0 ((W i).val 0) ∨
  (s < t ∧ (Spec (W i).val s h ∨ (J (W j).val s ∧ Val (W i).val s h)) ∧ Val (W i).val t h))

theorem meas_Bad2 {X : Type*} [MeasurableSpace X] {W : X → Fin 2 → SP} (hW : Measurable W) {s t : X → ℝ≥0} (hs : Measurable s) (ht : Measurable t)
    {h : X → ℝ} (hh : Measurable h) : MeasurableSet {x | Bad2 (W x) (s x) (t x) (h x)} := by
  have hi : ∀ i, Measurable fun x => W x i := fun i => (measurable_pi_apply i).comp hW
  have h0 : Measurable fun _ : X => (0 : ℝ≥0) := measurable_const
  have e : {x | Bad2 (W x) (s x) (t x) (h x)} = ⋃ i : Fin 2, ⋃ j : Fin 2, ⋃ _ : i ≠ j, {x | FwdAt (W x i).val 0 ((W x i).val 0) ∨
      (s x < t x ∧ (Spec (W x i).val (s x) (h x) ∨ (J (W x j).val (s x) ∧ Val (W x i).val (s x) (h x))) ∧ Val (W x i).val (t x) (h x))} := by
    ext x; simp only [Bad2, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [e]
  refine .iUnion fun i => .iUnion fun j => .iUnion fun _ => ?_
  exact (meas_fwd (hi i) h0 (meas_val (hi i) h0)).union
    ((measurableSet_lt hs ht).inter (((meas_Spec (hi i) hs hh).union ((meas_J (hi j) hs).inter (meas_Val (hi i) hs hh))).inter
      (meas_Val (hi i) ht hh)))

theorem raw_two {P : Measure CadlagPath} (hP : IsCauchyPairLaw P) : ∀ᵐ w ∂P, ∀ s t h, ¬ Bad2 (two w) s t h := by
  obtain ⟨μ, hμ, hpair⟩ := raw_pair hP
  have := hμ.prob
  have one : ∀ᵐ w ∂μ, ¬ FwdAt w.val 0 (w.val 0) ∧ ∀ s t h, s < t → Spec w.val s h → ¬ Val w.val t h := (dip_zero hμ).and (no_revisit hμ)
  have key : ∀ᵐ p ∂μ.prod μ, ∀ s t h, ¬ Bad2 ![p.1, p.2] s t h := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae one, Measure.quasiMeasurePreserving_snd.ae one, no_revisit_other hμ,
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving.ae (no_revisit_other hμ)] with p a b c d s t h hb
    have step : ∀ {f g : SP}, (¬ FwdAt f.val 0 (f.val 0) ∧ ∀ s t h, s < t → Spec f.val s h → ¬ Val f.val t h) →
        (∀ s t, s ≠ t → Function.leftLim g.val s ≠ g.val s → ¬ Val f.val t (f.val s)) →
        ¬ (FwdAt f.val 0 (f.val 0) ∨ (s < t ∧ (Spec f.val s h ∨ (J g.val s ∧ Val f.val s h)) ∧ Val f.val t h)) := by
      rintro f g h1 h2 (h3 | ⟨h3, h4 | ⟨h4, h5⟩, h6⟩)
      · exact h1.1 h3
      · exact h1.2 s t h h3 h4 h6
      · by_cases hj : Function.leftLim f.val s = f.val s
        · have e : f.val s = h := h5.elim id fun e => hj ▸ e
          exact h2 s t h3.ne h4 (e ▸ h6)
        · exact h1.2 s t h h3 ⟨h5, .inr (.inl hj)⟩ h6
    obtain ⟨i, j, hij, hb⟩ := hb
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact step a d hb
    · exact step b c hb
    · exact hij rfl
  exact hpair.quasiMeasurePreserving.ae key

/-- Two pair paths which agree before `q` up to a translation. -/
theorem sh_two {q : ℝ≥0} {c : ℝ × ℝ} {w w' : CadlagPath} (h : ∀ r < q, w'.val r = c + w.val r) (i : Fin 2) :
    Sh q (![c.1, c.2] i) (two w i).val (two w' i).val := by
  fin_cases i
  · exact sh_left h
  · exact sh_right h

theorem bad2_sh {q s t : ℝ≥0} {c : ℝ × ℝ} {w w' : CadlagPath} (H : ∀ r < q, w'.val r = c + w.val r) (ht : t < q) {h : ℝ}
    (hb : Bad2 (two w) s t h) : ∃ h', Bad2 (two w') s t h' := by
  obtain ⟨i, j, hij, hb⟩ := hb
  have Hi := sh_two H i
  have Hj := sh_two H j
  have ci := (two w i).property
  have cj := (two w j).property
  refine ⟨![c.1, c.2] i + h, i, j, hij, hb.imp (fun a => ?_) fun ⟨a, b, d⟩ => ⟨a, b.imp (Sh.spec Hi ci (a.trans ht)) fun b =>
    ⟨Hj.jump cj (a.trans ht) b.1, Hi.val ci (a.trans ht) b.2⟩, Hi.val ci ht d⟩⟩
  have h0 := zero_le.trans_lt ht
  rw [Hi 0 h0]
  exact Hi.fwd h0 a

/-- **Clauses of `Fine` for the corner path.** -/
theorem corner_two {P : Measure CadlagPath} (hP : IsCauchyPairLaw P) {z : ℝ × ℝ} {Q : Measure LifetimePath}
    (hQ : F04.IsCornerTransform P z Q) : ∀ᵐ v ∂Q, ∀ (s t : ℝ≥0) (h : ℝ), (t : ℝ≥0∞) < v.1 → ¬ Bad2 (two v.2) s t h := by
  have h0 := raw_two hP
  have h1 : ∀ᵐ v ∂Q, ∀ i : ℕ, (TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0∞) < v.1 →
      v.2 ∉ {w : CadlagPath | ∃ y : (ℝ≥0 × ℝ≥0) × ℝ, y.1.2 < TopologicalSpace.denseSeq ℝ≥0 i ∧ Bad2 (two w) y.1.1 y.1.2 y.2} := by
    refine ae_all_iff.2 fun i => transfer hQ (fun ν _ => ?_) ?_ _ ?_
    · apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := (ℝ≥0 × ℝ≥0) × ℝ) ν
        (E := {p : CadlagPath × ((ℝ≥0 × ℝ≥0) × ℝ) | p.2.1.2 < TopologicalSpace.denseSeq ℝ≥0 i ∧ Bad2 (two p.1) p.2.1.1 p.2.1.2 p.2.2})
      exact (measurableSet_lt measurable_snd.fst.snd measurable_const).inter
        (meas_Bad2 (measurable_two.comp measurable_fst) measurable_snd.fst.fst measurable_snd.fst.snd measurable_snd.snd)
    · filter_upwards [h0] with w hw
      rintro ⟨y, _, hy⟩
      exact hw _ _ _ hy
    · rintro w w' c h ⟨y, hy, hb⟩
      obtain ⟨h', hb'⟩ := bad2_sh h hy hb
      exact ⟨((y.1.1, y.1.2), h'), hy, hb'⟩
  filter_upwards [h1] with v hv s t h ht hb
  obtain ⟨i, h2, h3⟩ := exists_dn ht
  exact hv i h3 ⟨((s, t), h), h2, hb⟩

/-- The value at a fixed time is not taken at another time before the lifetime. -/
theorem corner_value {P : Measure CadlagPath} (hP : IsCauchyPairLaw P) {z : ℝ × ℝ} {Q : Measure LifetimePath}
    (hQ : F04.IsCornerTransform P z Q) {a : ℝ≥0} (ha : 0 < a) :
    ∀ᵐ v ∂Q, (a : ℝ≥0∞) < v.1 → ∀ t : ℝ≥0, (t : ℝ≥0∞) < v.1 → ∀ i, t ≠ a → ¬ Val (two v.2 i).val t ((two v.2 i).val a) := by
  have h0 : ∀ᵐ w ∂P, ∀ t i, t ≠ a → ¬ Val (two w i).val t ((two w i).val a) := by
    obtain ⟨μ, hμ, hpair⟩ := raw_pair hP
    have := hμ.prob
    filter_upwards [hpair.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae (fixed_value hμ ha)),
      hpair.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae (fixed_value hμ ha))] with w h1 h2 t i
    fin_cases i
    · exact h1 t
    · exact h2 t
  have h1 : ∀ᵐ v ∂Q, ∀ i : ℕ, (TopologicalSpace.denseSeq ℝ≥0 i : ℝ≥0∞) < v.1 →
      v.2 ∉ {w : CadlagPath | ∃ t : ℝ≥0, (t < TopologicalSpace.denseSeq ℝ≥0 i ∧ a < TopologicalSpace.denseSeq ℝ≥0 i) ∧
        ∃ k, t ≠ a ∧ Val (two w k).val t ((two w k).val a)} := by
    refine ae_all_iff.2 fun i => transfer hQ (fun ν _ => ?_) ?_ _ ?_
    · apply MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := ℝ≥0) ν
        (E := {p : CadlagPath × ℝ≥0 | (p.2 < TopologicalSpace.denseSeq ℝ≥0 i ∧ a < TopologicalSpace.denseSeq ℝ≥0 i) ∧
          ∃ k, p.2 ≠ a ∧ Val (two p.1 k).val p.2 ((two p.1 k).val a)})
      refine ((measurableSet_lt measurable_snd measurable_const).inter (.const _)).inter ?_
      have hk : ∀ k, Measurable fun p : CadlagPath × ℝ≥0 => two p.1 k := fun k => (measurable_pi_apply k).comp (measurable_two.comp measurable_fst)
      have e : {p : CadlagPath × ℝ≥0 | ∃ k, p.2 ≠ a ∧ Val (two p.1 k).val p.2 ((two p.1 k).val a)} =
          ⋃ k, {p : CadlagPath × ℝ≥0 | p.2 ≠ a ∧ Val (two p.1 k).val p.2 ((two p.1 k).val a)} := by
        ext p; simp only [mem_ofPred_eq, mem_iUnion]
      change MeasurableSet {p : CadlagPath × ℝ≥0 | ∃ k, p.2 ≠ a ∧ Val (two p.1 k).val p.2 ((two p.1 k).val a)}
      rw [e]
      exact .iUnion fun k => (measurableSet_eq_fun measurable_snd measurable_const).compl.inter
        (meas_Val (hk k) measurable_snd ((measurable_eval a).comp (hk k)))
    · filter_upwards [h0] with w hw
      rintro ⟨t, _, k, h1, h2⟩
      exact hw t k h1 h2
    · rintro w w' c h ⟨t, ⟨h1, h2⟩, k, h3, h4⟩
      refine ⟨t, ⟨h1, h2⟩, k, h3, ?_⟩
      rw [sh_two h k a h2]
      exact (sh_two h k).val (two w k).property h1 h4
  filter_upwards [h1] with v hv h2 t h3 i h4 h5
  obtain ⟨k, h6, h7⟩ := exists_dn (max_lt h2 h3 : max (a : ℝ≥0∞) t < v.1)
  exact hv k h7 ⟨t, ⟨(le_max_right a t).trans_lt h6, (le_max_left a t).trans_lt h6⟩, i, h4, h5⟩

/-- The sides of a corner path. -/
def sidesOf (v : CornerPath) : Sides := (two v.2, v.1)

theorem measurable_sidesOf : Measurable sidesOf := (measurable_two.comp measurable_snd).prodMk measurable_fst

theorem fine_of {v : CornerPath} (hr : CornerRegular v)
    (h1 : ∀ s t : ℝ≥0, (t : ℝ≥0∞) < v.1 → ¬ PairBad (leftPath v.2).val (rightPath v.2).val s t)
    (h2 : ∀ (s t : ℝ≥0) (h : ℝ), (t : ℝ≥0∞) < v.1 → ¬ Bad2 (two v.2) s t h) : Fine (sidesOf v) := by
  rintro s t h ht ⟨i, j, hij, hb⟩
  have hpos : ∀ i, 0 < (two v.2 i).val t := fun i => by
    have := hr.2.2.2.1 t ht
    fin_cases i
    · exact this.1
    · exact this.2
  have hleft : ∀ i, 0 < Function.leftLim (two v.2 i).val t := fun i => by
    rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | h0
    · rw [leftLim_zero]; exact hpos i
    · fin_cases i
      · exact hr.2.2.2.2.1 .left t h0 ht
      · exact hr.2.2.2.2.1 .right t h0 ht
  have hsplit : ¬ (J (leftPath v.2).val t ∧ J (rightPath v.2).val t) := fun ⟨a, b⟩ => by
    rcases hr.2.2.2.2.2.2 t with e | e
    · exact a (sub_eq_zero.1 e).symm
    · exact b (sub_eq_zero.1 e).symm
  rcases hb with ⟨a, b⟩ | a | ⟨a, b⟩ | ⟨a, b⟩ | a | a
  · fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact hsplit ⟨a, b⟩
    · exact hsplit ⟨b, a⟩
    · exact hij rfl
  · exact a.elim (not_le.2 (hpos i)) (not_le.2 (hleft i))
  · fin_cases i
    · exact h1 s t ht (.inr (.inr (.inl ⟨a, .inl b⟩)))
    · exact h1 s t ht (.inr (.inr (.inr ⟨a, .inl b⟩)))
  · fin_cases i <;> fin_cases j
    · exact hij rfl
    · exact h1 s t ht (.inr (.inr (.inl ⟨a, .inr b⟩)))
    · exact h1 s t ht (.inr (.inr (.inr ⟨a, .inr b⟩)))
    · exact hij rfl
  · exact h2 s t h ht ⟨i, j, hij, .inl a⟩
  · exact h2 s t h ht ⟨i, j, hij, .inr a⟩

/-- **The corner path is typical.** -/
theorem corner_typ {z : ℝ × ℝ} (hz : z ∈ positiveQuadrant) : ∀ᵐ v ∂cornerLaw z, Typ (sidesOf v) := by
  obtain ⟨hP, hL⟩ := P149.L5_1_of
  obtain ⟨hQ, hreg, -⟩ := hL z hz
  have hprob : IsProbabilityMeasure (cornerLaw z) := hQ.1
  have h1 : ∀ᵐ v ∂cornerLaw z, Fine (sidesOf v) := by
    filter_upwards [hreg, corner_good hP hQ, corner_two hP hQ] with v a b c using fine_of a b c
  have hn : NullMeasurableSet {q : CornerPath × ℝ | q.2 ∈ Rares (sidesOf q.1)} ((cornerLaw z).prod volume) :=
    (rares_null (((cornerLaw z).prod volume).map (Prod.map sidesOf id))).preimage
      ⟨measurable_sidesOf.prodMap measurable_id, Measure.AbsolutelyContinuous.rfl⟩
  have h2 : ∀ a : ℝ, ∀ᵐ v ∂cornerLaw z, a ∉ Rares (sidesOf v) := fun a => by
    rcases le_or_gt a 0 with h | h
    · exact .of_forall fun v hv => absurd hv.1 (not_lt.2 h)
    · have ha := Real.toNNReal_pos.2 h
      filter_upwards [corner_fixed hP hQ ha, corner_value hP hQ ha] with v h3 h4
      rintro ⟨-, h5, t, h6, i, h7 | ⟨h7, h8⟩⟩
      · refine h3 h5 ?_
        fin_cases i
        · exact .inl h7
        · exact .inr h7
      · exact h4 h5 t h6 i h7 h8
  have h3 : ∀ᵐ v ∂cornerLaw z, ∀ᵐ a : ℝ, a ∉ Rares (sidesOf v) := by
    have hn' : NullMeasurableSet {q : ℝ × CornerPath | q.1 ∈ Rares (sidesOf q.2)} (volume.prod (cornerLaw z)) := by
      rw [← Measure.prod_swap] at hn
      exact hn.preimage ⟨measurable_swap, Measure.AbsolutelyContinuous.rfl⟩
    have h4 := ae_swap hn' (.of_forall h2)
    rw [← Measure.prod_swap] at h4
    exact Measure.ae_ae_of_ae_prod (ae_of_ae_map measurable_swap.aemeasurable h4)
  filter_upwards [h1, h3] with v a b using ⟨a, b⟩

/-- "Almost everywhere" for a mixture, for a null-measurable property. -/
theorem ae_mix {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {m : Measure X} {k : X → Measure Y} (hk : AEMeasurable k m)
    {p : Y → Prop} (hp : NullMeasurableSet {y | p y} (m.bind k)) (h : ∀ᵐ x ∂m, ∀ᵐ y ∂k x, p y) : ∀ᵐ y ∂m.bind k, p y := by
  obtain ⟨S, hS, hm, e⟩ := hp.exists_measurable_superset_ae_eq
  have h1 : ∀ᵐ y ∂m.bind k, (y ∈ S ↔ p y) := e.mem_iff
  have h2 : ∀ᵐ y ∂m.bind k, y ∈ S := P105.ae_bind_of hk hm (h.mono fun x hx => hx.mono fun y hy => hS hy)
  filter_upwards [h1, h2] with y a b using a.1 b

theorem split_typ : ∀ᵐ v ∂uniformSplitLaw 1, Typ (sidesOf v) := by
  have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) := (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
  have hf : IsFiniteMeasure (uniformSplitLaw 1) := by
    refine ⟨?_⟩
    rw [uniformSplitLaw, Measure.bind_apply .univ hk.aemeasurable]
    calc _ ≤ ∫⁻ _ in Ioo (0:ℝ) 1, (1 : ℝ≥0∞) := lintegral_mono fun u => P165.cornerLaw_mass P149.L5_1_of _
      _ < ⊤ := by simp
  have hn : NullMeasurableSet {v | Typ (sidesOf v)} (uniformSplitLaw 1) :=
    (typ_null ((uniformSplitLaw 1).map sidesOf)).preimage ⟨measurable_sidesOf, Measure.AbsolutelyContinuous.rfl⟩
  refine ae_mix hk.aemeasurable hn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  refine corner_typ ⟨?_, ?_⟩
  · simpa using hu.1
  · simpa using hu.2

/-! Nodes. -/

/-- One side of a limit path. -/
def side (w : S12.SidePath) (i : Fin 2) : SP := ⟨P1311.cd w i, w.cadlag.continuous_comp (g := fun u : EuclideanSpace ℝ (Fin 2) => u i) (by fun_prop)⟩

theorem measurable_side : Measurable side := Measurable.of_eval fun i => Measurable.subtype_mk (Measurable.of_eval fun t => P661.eval_measurable t i)

/-- The property of a node of the limit tree. -/
def NodeTyp (e : ℝ × P1160.Part) : Prop := Typ (side e.2.2.2, e.2.1)

theorem nodeTyp_null (μ : Measure (ℝ × P1160.Part)) [SFinite μ] : NullMeasurableSet {e | NodeTyp e} μ := by
  have m : Measurable fun e : ℝ × P1160.Part => ((side e.2.2.2, e.2.1) : Sides) := (measurable_side.comp measurable_snd.snd.snd).prodMk measurable_snd.fst
  exact (typ_null (μ.map fun e : ℝ × P1160.Part => ((side e.2.2.2, e.2.1) : Sides))).preimage ⟨m, Measure.AbsolutelyContinuous.rfl⟩

theorem typ_limPath {v : CornerPath} (hv : Typ (sidesOf v)) (hfin : v.1 ≠ ⊤) {L : ℝ} (hL : 0 < L) :
    Typ (side (P661.limPath v L), ENNReal.ofReal (L * v.1.toReal)) := by
  have hc : 0 < Real.toNNReal L⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hL)
  refine typ_dil (S := sidesOf v) (c := Real.toNNReal L⁻¹) (L := L) (fun i => ⟨hL, hc, fun t => ?_, (two v.2 i).property⟩) (fun t ht => ?_) hv
  · fin_cases i <;> rfl
  · change (t : ℝ≥0∞) < ENNReal.ofReal (L * v.1.toReal) at ht
    change ((Real.toNNReal L⁻¹ * t : ℝ≥0) : ℝ≥0∞) < v.1
    rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg t.coe_nonneg] at ht
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (NNReal.coe_nonneg _), NNReal.coe_mul,
      Real.coe_toNNReal _ (inv_pos.2 hL).le, inv_mul_lt_iff₀ hL]
    exact ht

open S48 in
/-- **Every node of a fan is typical.** -/
theorem fan_typ {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} (h : IsFan Φ) :
    ∀ᵐ q ∂pairFanLaw Φ, P1376.Typical Φ q → 0 < q.1 → ∀ (s : Bool) (a : List ℕ) (n : ℕ) (d : Bool),
      NodeTyp (q.1, P1160.part (P661.nodeLim Φ n q.1 d (q.2 s) a)) := by
  have hp := h.2.2.2.1
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have h1 : ∀ᵐ z ∂Φ.law, ∀ a, Typ (sidesOf (Φ.path z a)) := by
    have h1 := split_typ
    rw [← (P488.path_law h.1).map_eq] at h1
    exact ae_all_iff.2 fun a => ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable
      ((P660.node_law h a).ae_le (ae_of_ae_map h.1.2.2.1.aemeasurable h1))
  have h2 : ∀ᵐ q ∂pairFanLaw Φ, ∀ s, ∀ a, Typ (sidesOf (Φ.path (q.2 s) a)) := ae_all_iff.2 fun s =>
    Measure.quasiMeasurePreserving_snd.ae ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae h1)
  filter_upwards [h2] with q hq hT hr s a n d
  have hreg := (hT.pair s).1.regular a
  exact typ_limPath (hq s a) hreg.2.1.ne (mul_pos hr (P660.size_pos (hT.pair s).2.1 a []))

end CriticalFK.P1644
#print axioms CriticalFK.P1644.fan_typ
