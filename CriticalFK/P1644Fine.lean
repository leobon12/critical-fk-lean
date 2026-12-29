import CriticalFK.P1644Raw
import CriticalFK.P1311Match

/-! P1644: what is asked of the two sides of a limit path before its lifetime, and what is asked of a neutral time.
Both are null-measurable, and both are kept by a change of scale. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1644
open F04 P143

def J (f : ℝ≥0 → ℝ) (t : ℝ≥0) : Prop := Function.leftLim f t ≠ f t

/-- Two sides with a lifetime. -/
abbrev Sides := (Fin 2 → SP) × ℝ≥0∞

/-- What must not happen at a time `t` before the lifetime, with an earlier time `s`. -/
def Bad (W : Fin 2 → SP) (s t : ℝ≥0) (h : ℝ) : Prop := ∃ i j : Fin 2, i ≠ j ∧
  ((J (W i).val t ∧ J (W j).val t) ∨ ((W i).val t ≤ 0 ∨ Function.leftLim (W i).val t ≤ 0) ∨
  (J (W i).val t ∧ (FwdAt (W i).val t ((W i).val t) ∨ BackAt (W i).val t (Function.leftLim (W i).val t))) ∨
  (J (W i).val t ∧ Loc (W j).val t) ∨ FwdAt (W i).val 0 ((W i).val 0) ∨
  (s < t ∧ (Spec (W i).val s h ∨ (J (W j).val s ∧ Val (W i).val s h)) ∧ Val (W i).val t h))

def Fine (S : Sides) : Prop := ∀ (s t : ℝ≥0) (h : ℝ), (t : ℝ≥0∞) < S.2 → ¬ Bad S.1 s t h

/-- What must not happen at a neutral time `a`, with another time `t`. -/
def Rare (W : Fin 2 → SP) (a t : ℝ≥0) : Prop := ∃ i, Loc (W i).val a ∨ (t ≠ a ∧ Val (W i).val t ((W i).val a))

/-- The neutral times which are not allowed. -/
def Rares (S : Sides) : Set ℝ := {a | 0 < a ∧ (a.toNNReal : ℝ≥0∞) < S.2 ∧ ∃ t : ℝ≥0, (t : ℝ≥0∞) < S.2 ∧ Rare S.1 a.toNNReal t}

def Typ (S : Sides) : Prop := Fine S ∧ ∀ᵐ a : ℝ, a ∉ Rares S

section meas
variable {X : Type*} [MeasurableSpace X]

theorem meas_J {w : X → SP} (hw : Measurable w) {t : X → ℝ≥0} (ht : Measurable t) : MeasurableSet {x | J (w x).val (t x)} :=
  (measurableSet_eq_fun (meas_left hw ht) (meas_val hw ht)).compl

theorem meas_Bad {W : X → Fin 2 → SP} (hW : Measurable W) {s t : X → ℝ≥0} (hs : Measurable s) (ht : Measurable t)
    {h : X → ℝ} (hh : Measurable h) : MeasurableSet {x | Bad (W x) (s x) (t x) (h x)} := by
  have hi : ∀ i, Measurable fun x => W x i := fun i => (measurable_pi_apply i).comp hW
  have h0 : Measurable fun _ : X => (0 : ℝ≥0) := measurable_const
  have e : {x | Bad (W x) (s x) (t x) (h x)} = ⋃ i : Fin 2, ⋃ j : Fin 2, ⋃ _ : i ≠ j, {x |
      ((J (W x i).val (t x) ∧ J (W x j).val (t x)) ∨ ((W x i).val (t x) ≤ 0 ∨ Function.leftLim (W x i).val (t x) ≤ 0) ∨
      (J (W x i).val (t x) ∧ (FwdAt (W x i).val (t x) ((W x i).val (t x)) ∨ BackAt (W x i).val (t x) (Function.leftLim (W x i).val (t x)))) ∨
      (J (W x i).val (t x) ∧ Loc (W x j).val (t x)) ∨ FwdAt (W x i).val 0 ((W x i).val 0) ∨
      (s x < t x ∧ (Spec (W x i).val (s x) (h x) ∨ (J (W x j).val (s x) ∧ Val (W x i).val (s x) (h x))) ∧ Val (W x i).val (t x) (h x)))} := by
    ext x; simp only [Bad, mem_ofPred_eq, mem_iUnion, exists_prop]
  rw [e]
  refine .iUnion fun i => .iUnion fun j => .iUnion fun _ => ?_
  exact ((meas_J (hi i) ht).inter (meas_J (hi j) ht)).union
    (((measurableSet_le (meas_val (hi i) ht) measurable_const).union (measurableSet_le (meas_left (hi i) ht) measurable_const)).union
    (((meas_J (hi i) ht).inter ((meas_fwd (hi i) ht (meas_val (hi i) ht)).union (meas_back (hi i) ht (meas_left (hi i) ht)))).union
    (((meas_J (hi i) ht).inter (meas_loc (hi j) ht)).union ((meas_fwd (hi i) h0 (meas_val (hi i) h0)).union
    ((measurableSet_lt hs ht).inter (((meas_Spec (hi i) hs hh).union ((meas_J (hi j) hs).inter (meas_Val (hi i) hs hh))).inter
      (meas_Val (hi i) ht hh)))))))

theorem meas_Rare {W : X → Fin 2 → SP} (hW : Measurable W) {a t : X → ℝ≥0} (ha : Measurable a) (ht : Measurable t) :
    MeasurableSet {x | Rare (W x) (a x) (t x)} := by
  have hi : ∀ i, Measurable fun x => W x i := fun i => (measurable_pi_apply i).comp hW
  have e : {x | Rare (W x) (a x) (t x)} = ⋃ i : Fin 2, {x | Loc (W x i).val (a x) ∨ (t x ≠ a x ∧ Val (W x i).val (t x) ((W x i).val (a x)))} := by
    ext x; simp only [Rare, mem_ofPred_eq, mem_iUnion]
  rw [e]
  exact .iUnion fun i => (meas_loc (hi i) ha).union ((measurableSet_eq_fun ht ha).compl.inter (meas_Val (hi i) ht (meas_val (hi i) ha)))

end meas

theorem fine_null (ν : Measure Sides) [SFinite ν] : NullMeasurableSet {S | Fine S} ν := by
  have e : {S | Fine S} = {S : Sides | ∃ y : (ℝ≥0 × ℝ≥0) × ℝ, (S, y) ∈ {q : Sides × ((ℝ≥0 × ℝ≥0) × ℝ) | (q.2.1.2 : ℝ≥0∞) < q.1.2 ∧
      Bad q.1.1 q.2.1.1 q.2.1.2 q.2.2}}ᶜ := by
    ext S
    simp only [Fine, mem_ofPred_eq, mem_compl_iff, not_exists, not_and, Prod.forall]
  rw [e]
  refine (MoT.Pf.S18_N7m.nullMeasurableSet_proj ν ?_).compl
  exact (measurableSet_lt measurable_snd.fst.snd.coe_nnreal_ennreal measurable_fst.snd).inter
    (meas_Bad measurable_fst.fst measurable_snd.fst.fst measurable_snd.fst.snd measurable_snd.snd)

theorem rares_null (ν : Measure (Sides × ℝ)) [SFinite ν] : NullMeasurableSet {q : Sides × ℝ | q.2 ∈ Rares q.1} ν := by
  have e : {q : Sides × ℝ | q.2 ∈ Rares q.1} = {q : Sides × ℝ | ∃ t : ℝ≥0, (q, t) ∈ {x : (Sides × ℝ) × ℝ≥0 |
      0 < x.1.2 ∧ (x.1.2.toNNReal : ℝ≥0∞) < x.1.1.2 ∧ (x.2 : ℝ≥0∞) < x.1.1.2 ∧ Rare x.1.1.1 x.1.2.toNNReal x.2}} := by
    ext q
    simp only [Rares, mem_ofPred_eq]
    exact ⟨fun ⟨a, b, t, c, d⟩ => ⟨t, a, b, c, d⟩, fun ⟨t, a, b, c, d⟩ => ⟨a, b, t, c, d⟩⟩
  rw [e]
  refine MoT.Pf.S18_N7m.nullMeasurableSet_proj ν ?_
  have ha : Measurable fun x : (Sides × ℝ) × ℝ≥0 => x.1.2.toNNReal := measurable_fst.snd.real_toNNReal
  exact (measurableSet_lt measurable_const measurable_fst.snd).inter ((measurableSet_lt ha.coe_nnreal_ennreal measurable_fst.fst.snd).inter
    ((measurableSet_lt measurable_snd.coe_nnreal_ennreal measurable_fst.fst.snd).inter (meas_Rare measurable_fst.fst.fst ha measurable_snd)))

/-- The set of points with a null section is null-measurable. -/
theorem section_null {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure X} {ρ : Measure Y} [SFinite ν] [SFinite ρ]
    {A : Set (X × Y)} (hA : NullMeasurableSet A (ν.prod ρ)) : NullMeasurableSet {x | ∀ᵐ y ∂ρ, (x, y) ∉ A} ν := by
  set B := toMeasurable (ν.prod ρ) A
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have h1 : MeasurableSet {x | ρ (Prod.mk x ⁻¹' B) = 0} := measurable_measure_prodMk_left hB (measurableSet_singleton 0)
  refine h1.nullMeasurableSet.congr ?_
  have h2 : ∀ᵐ q ∂ν.prod ρ, (q ∈ B ↔ q ∈ A) := (hA.toMeasurable_ae_eq).mem_iff
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with x hx
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · filter_upwards [measure_eq_zero_iff_ae_notMem.1 (show ρ (Prod.mk x ⁻¹' B) = 0 from h), hx] with y h3 h4 h5
    exact h3 (h4.2 h5)
  · refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [show ∀ᵐ y ∂ρ, (x, y) ∉ A from h, hx] with y h3 h4 h5
    exact h3 (h4.1 h5)

/-- Exchange of two "almost all" for a null-measurable set. -/
theorem ae_swap {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {ν : Measure X} {ρ : Measure Y} [SFinite ν] [SFinite ρ]
    {A : Set (X × Y)} (hA : NullMeasurableSet A (ν.prod ρ)) (h : ∀ᵐ x ∂ν, ∀ᵐ y ∂ρ, (x, y) ∉ A) : ∀ᵐ q ∂ν.prod ρ, q ∉ A := by
  refine measure_eq_zero_iff_ae_notMem.1 ?_
  rw [Measure.prod_apply₀ hA]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [h] with x hx using measure_eq_zero_iff_ae_notMem.2 hx

theorem typ_null (ν : Measure Sides) [SFinite ν] : NullMeasurableSet {S | Typ S} ν :=
  (fine_null ν).inter (section_null (rares_null (ν.prod volume)))

/-! Change of scale. -/

/-- `g` is `f` in another scale. -/
structure Dil (L : ℝ) (c : ℝ≥0) (f g : ℝ≥0 → ℝ) : Prop where
  pos : 0 < L
  cpos : 0 < c
  eq : ∀ t, g t = L * f (c * t)
  reg : IsCadlag f

variable {L : ℝ} {c t s : ℝ≥0} {f g : ℝ≥0 → ℝ} {h : ℝ}

theorem Dil.left (D : Dil L c f g) (t : ℝ≥0) : Function.leftLim g t = L * Function.leftLim f (c * t) := by
  rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | h0
  · rw [mul_zero, leftLim_zero, leftLim_zero, D.eq, mul_zero]
  · have := leftNeBot h0
    apply leftLim_eq_of_tendsto
    have h5 : Tendsto (fun u => c * u) (𝓝[<] t) (𝓝[<] (c * t)) :=
      tendsto_nhdsWithin_iff.2 ⟨((show Continuous fun u : ℝ≥0 => c * u by fun_prop).tendsto t).mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun u hu => mul_lt_mul_of_pos_left hu D.cpos⟩
    exact (((D.reg.tendsto_nhdsLT_leftLim _).comp h5).const_mul L).congr fun u => (D.eq u).symm

theorem Dil.jump (D : Dil L c f g) (hj : J g t) : J f (c * t) := fun e => hj (by rw [D.left, D.eq, e])

theorem Dil.val (D : Dil L c f g) (hv : Val g t h) : Val f (c * t) (h / L) := by
  unfold Val at hv ⊢
  rw [D.eq, D.left] at hv
  exact hv.imp (fun e => by rw [← e, mul_div_cancel_left₀ _ D.pos.ne']) fun e => by rw [← e, mul_div_cancel_left₀ _ D.pos.ne']

theorem Dil.time (D : Dil L c f g) {r : ℝ≥0} (h1 : c * s < r) (h2 : r < c * t) : r / c ∈ Ioo s t ∧ g (r / c) = L * f r := by
  refine ⟨⟨(lt_div_iff₀ D.cpos).2 (by rwa [mul_comm]), (div_lt_iff₀ D.cpos).2 (by rwa [mul_comm])⟩, ?_⟩
  rw [D.eq, mul_div_cancel₀ _ D.cpos.ne']

theorem Dil.back (D : Dil L c f g) (hv : BackAt g t h) : BackAt f (c * t) (h / L) := by
  obtain ⟨s, hs, hr⟩ := hv
  refine ⟨c * s, mul_lt_mul_of_pos_left hs D.cpos, fun r hr' => ?_⟩
  obtain ⟨h1, h2⟩ := D.time hr'.1 hr'.2
  have := hr _ h1
  rw [h2] at this
  exact (div_le_iff₀' D.pos).2 this

theorem Dil.fwd (D : Dil L c f g) (hv : FwdAt g t h) : FwdAt f (c * t) (h / L) := by
  obtain ⟨s, hs, hr⟩ := hv
  refine ⟨c * s, mul_lt_mul_of_pos_left hs D.cpos, fun r hr' => ?_⟩
  obtain ⟨h1, h2⟩ := D.time hr'.1 hr'.2
  have := hr _ h1
  rw [h2] at this
  exact (div_le_iff₀' D.pos).2 this

theorem Dil.at (D : Dil L c f g) (t : ℝ≥0) : g t / L = f (c * t) := by rw [D.eq, mul_div_cancel_left₀ _ D.pos.ne']
theorem Dil.at_left (D : Dil L c f g) (t : ℝ≥0) : Function.leftLim g t / L = Function.leftLim f (c * t) := by
  rw [D.left, mul_div_cancel_left₀ _ D.pos.ne']

theorem Dil.loc (D : Dil L c f g) (hv : Loc g t) : Loc f (c * t) := by
  obtain ⟨h, h1, h2⟩ := hv
  exact ⟨h / L, D.val h1, h2.imp D.back D.fwd⟩

theorem Dil.spec (D : Dil L c f g) (hv : Spec g s h) : Spec f (c * s) (h / L) :=
  ⟨D.val hv.1, hv.2.imp (fun e => by rw [e, mul_zero]) fun h => h.imp D.jump fun h => ⟨D.back h.1, D.fwd h.2⟩⟩

theorem bad_dil {W W' : Fin 2 → SP} (D : ∀ i, Dil L c (W i).val (W' i).val) (hb : Bad W' s t h) : Bad W (c * s) (c * t) (h / L) := by
  obtain ⟨i, j, hij, hb⟩ := hb
  refine ⟨i, j, hij, ?_⟩
  have Di := D i
  have Dj := D j
  rcases hb with ⟨a, b⟩ | a | ⟨a, b⟩ | ⟨a, b⟩ | a | ⟨a, b, d⟩
  · exact .inl ⟨Di.jump a, Dj.jump b⟩
  · refine .inr (.inl (a.imp (fun a => ?_) fun a => ?_))
    · rw [← Di.at]; exact div_nonpos_of_nonpos_of_nonneg a Di.pos.le
    · rw [← Di.at_left]; exact div_nonpos_of_nonpos_of_nonneg a Di.pos.le
  · refine .inr (.inr (.inl ⟨Di.jump a, b.imp (fun b => ?_) fun b => ?_⟩))
    · rw [← Di.at]; exact Di.fwd b
    · rw [← Di.at_left]; exact Di.back b
  · exact .inr (.inr (.inr (.inl ⟨Di.jump a, Dj.loc b⟩)))
  · refine .inr (.inr (.inr (.inr (.inl ?_))))
    have := Di.fwd a
    rwa [Di.at, mul_zero] at this
  · exact .inr (.inr (.inr (.inr (.inr ⟨mul_lt_mul_of_pos_left a Di.cpos,
      b.imp Di.spec fun b => ⟨Dj.jump b.1, Di.val b.2⟩, Di.val d⟩))))

theorem rare_dil {W W' : Fin 2 → SP} (D : ∀ i, Dil L c (W i).val (W' i).val) {a : ℝ≥0} (hb : Rare W' a t) : Rare W (c * a) (c * t) := by
  obtain ⟨i, hb⟩ := hb
  refine ⟨i, hb.imp (D i).loc fun ⟨h1, h2⟩ => ⟨fun e => h1 (mul_left_cancel₀ (D i).cpos.ne' e), ?_⟩⟩
  have := (D i).val h2
  rwa [(D i).at] at this

theorem typ_dil {S S' : Sides} (D : ∀ i, Dil L c (S.1 i).val (S'.1 i).val) (hl : ∀ t : ℝ≥0, (t : ℝ≥0∞) < S'.2 → ((c * t : ℝ≥0) : ℝ≥0∞) < S.2)
    (hS : Typ S) : Typ S' := by
  have hc := (D 0).cpos
  refine ⟨fun s t h ht hb => hS.1 _ _ _ (hl t ht) (bad_dil D hb), ?_⟩
  have h1 : ∀ᵐ a : ℝ, (c : ℝ) * a ∉ Rares S := by
    have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    have h2 : volume ((fun a : ℝ => (c : ℝ) * a) ⁻¹' Rares S) = 0 := by
      rw [Real.volume_preimage_mul_left hc', measure_eq_zero_iff_ae_notMem.2 hS.2, mul_zero]
    exact measure_eq_zero_iff_ae_notMem.1 h2
  filter_upwards [h1] with a ha
  rintro ⟨h0, h2, t, h3, h4⟩
  have e : ((c : ℝ) * a).toNNReal = c * a.toNNReal := by
    rw [Real.toNNReal_mul c.coe_nonneg, Real.toNNReal_coe]
  refine ha ⟨mul_pos (by exact_mod_cast hc) h0, ?_, c * t, hl _ h3, ?_⟩
  · rw [e]; exact hl _ h2
  · rw [e]; exact rare_dil D h4

end CriticalFK.P1644
