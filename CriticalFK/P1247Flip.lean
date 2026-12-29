import CriticalFK.P1247Windows
import CriticalFK.P1207Cond

/-! P1247: the measure identity. An event of the second system which contains the closed child cell
and is read off this cell has the same probability for the two labels of the child. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1247
open S10 P801 P1065 P1207

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel

/-- Windows whose closure is a compact subset of `D`. -/
def Sub (D : Window) : Set Window :=
  {W | Bornology.IsBounded (points W) ∧ closure (points W) ⊆ points D}

variable {ρ σ : Measure WallSample} [IsProbabilityMeasure ρ] [IsProbabilityMeasure σ]

/-- Fubini on the conditional product: the first sample, then the second system. -/
theorem fullPair_slice (hρ : ρ.map Prod.fst = auxiliaryLaw)
    {A : Set (WallSample × WallSystem)} (hA : MeasurableSet A) :
    fullPair ρ σ {y | (fstS y, y.2.2) ∈ A} =
      ∫⁻ x, σ.condKernel x.1 {T | (x, T) ∈ A} ∂ρ := by
  have hm : Measurable fun y : Pair => (fstS y, y.2.2) :=
    measurable_fstS.prodMk measurable_snd.snd
  have h1 : Measurable fun x : WallSample => σ.condKernel x.1 {T | (x, T) ∈ A} :=
    Kernel.measurable_kernel_prodMk_left (κ := σ.condKernel.comap Prod.fst measurable_fst) hA
  conv_rhs => rw [← disintegrated hρ]
  rw [Measure.lintegral_compProd h1]
  change auxiliaryLaw.compProd (ρ.condKernel.prod σ.condKernel)
    ((fun y : Pair => (fstS y, y.2.2)) ⁻¹' A) = _
  rw [Measure.compProd_apply (hm hA)]
  refine lintegral_congr fun J => ?_
  rw [Kernel.prod_apply, Measure.prod_apply (measurable_prodMk_left (hm hA))]
  rfl

theorem flip_eq (hρ : ρ.map Prod.fst = auxiliaryLaw) (hσ : σ.map Prod.fst = auxiliaryLaw)
    {E U : Set WallSample} {K F : WallSample → PlaneField} {V : WallSample → Window}
    (mE : MeasurableSet E) (mU : MeasurableSet U) (mK : Measurable K) (mF : Measurable F)
    (mV : Measurable V)
    (hlift : ∀ᵐ x ∂ρ, x ∈ E → IsRealLift x.1 (K x) ∧ IsCompact (closure (points (V x))) ∧
      ∀ φ : PlaneTest, F x φ = K x φ - 4 * heightGap * ∫ z in points (V x), φ z)
    (hlaw : (ρ.restrict (E ∩ U)).map (fun x => (F x, V x)) =
      (ρ.restrict (E \ U)).map (fun x => (K x, V x)))
    {W : ℕ → Window} (hW : ∀ C O : Set ℂ, IsCompact C → IsOpen O → C ⊆ O →
      ∃ j, C ⊆ points (W j) ∧ closure (points (W j)) ⊆ O)
    {M : ℕ → Set (PlaneField × WallSystem)} {w : ℕ → PlaneField → ℝ≥0∞}
    (mM : ∀ j, MeasurableSet (M j)) (mw : ∀ j, Measurable (w j))
    {H : WallSample → PlaneField → ℕ → Prop}
    (hH : ∀ x L i j, closure (points (W i)) ⊆ closure (points (W j)) → H x L j → H x L i)
    (hM : ∀ᵐ x ∂σ, ∀ j L, IsRealLift x.1 L → ((L, x.2) ∈ M j ↔ H x L j))
    (hw : ∀ᵐ J ∂auxiliaryLaw, ∀ j L, IsRealLift J L →
      σ.condKernel J {T | (L, T) ∈ M j} = w j L)
    (hoff : ∀ j L L', SameOff (W j) L L' → w j L = w j L') :
    fullPair ρ σ {y | fstS y ∈ E ∩ U ∧ ∃ j, V (fstS y) ∈ Sub (W j) ∧ (K (fstS y), y.2.2) ∈ M j} =
      fullPair ρ σ {y | fstS y ∈ E \ U ∧
        ∃ j, V (fstS y) ∈ Sub (W j) ∧ (K (fstS y), y.2.2) ∈ M j} := by
  let A : Set (WallSample × WallSystem) :=
    {q | ∃ j, V q.1 ∈ Sub (W j) ∧ (K q.1, q.2) ∈ M j}
  have mA : MeasurableSet A := by
    have : A = ⋃ j, {q | V q.1 ∈ Sub (W j) ∧ (K q.1, q.2) ∈ M j} := by
      ext q; simp [A]
    rw [this]
    exact .iUnion fun j => ((mV.comp measurable_fst) (measurable_closure_sub (W j))).inter
      (((mK.comp measurable_fst).prodMk measurable_snd) (mM j))
  let Φ : PlaneField × Window → ℝ≥0∞ := fun q => ⨆ j, if q.2 ∈ Sub (W j) then w j q.1 else 0
  have mΦ : Measurable Φ := Measurable.iSup fun j =>
    Measurable.ite (measurable_snd (measurable_closure_sub (W j)))
      ((mw j).comp measurable_fst) measurable_const
  -- the conditional probability of the event
  have hσd := disintegrated hσ
  have hM' : ∀ᵐ J ∂auxiliaryLaw, ∀ᵐ T ∂σ.condKernel J, ∀ j L, IsRealLift J L →
      ((L, T) ∈ M j ↔ H (J, T) L j) := by
    rw [← hσd] at hM
    exact Measure.ae_ae_of_ae_compProd hM
  have hslice : ∀ᵐ x ∂ρ, x ∈ E → σ.condKernel x.1 {T | (x, T) ∈ A} = Φ (K x, V x) := by
    have e1 := ae_of_ae_map (f := Prod.fst) (μ := ρ) measurable_fst.aemeasurable (hρ ▸ hM')
    have e2 := ae_of_ae_map (f := Prod.fst) (μ := ρ) measurable_fst.aemeasurable (hρ ▸ hw)
    filter_upwards [hlift, e1, e2] with x hx h1 h2 hE
    obtain ⟨hl, hc, -⟩ := hx hE
    let s : ℕ → Set WallSystem := fun j => {T | V x ∈ Sub (W j) ∧ (K x, T) ∈ M j}
    let t : ℕ → Set WallSystem := fun j => {T | V x ∈ Sub (W j) ∧ H (x.1, T) (K x) j}
    have hst : ∀ j, s j =ᵐ[σ.condKernel x.1] t j := fun j => by
      filter_upwards [h1] with T hT
      exact propext (and_congr_right fun _ => hT j (K x) hl)
    have hd : Directed (· ⊆ ·) t := by
      intro i j
      by_cases hi : V x ∈ Sub (W i)
      swap; · exact ⟨j, fun T hT => (hi hT.1).elim, Subset.rfl⟩
      by_cases hj : V x ∈ Sub (W j)
      swap; · exact ⟨i, Subset.rfl, fun T hT => (hj hT.1).elim⟩
      obtain ⟨l, h3, h4⟩ := hW _ (points (W i) ∩ points (W j)) hc
        ((W i).isOpen.inter (W j).isOpen) (subset_inter hi.2 hj.2)
      exact ⟨l, fun T hT => ⟨⟨hi.1, h3⟩, hH _ _ _ _
          ((h4.trans inter_subset_left).trans subset_closure) hT.2⟩,
        fun T hT => ⟨⟨hi.1, h3⟩, hH _ _ _ _
          ((h4.trans inter_subset_right).trans subset_closure) hT.2⟩⟩
    have hA : {T | (x, T) ∈ A} = ⋃ j, s j := by ext T; simp [A, s]
    rw [hA, measure_iUnion_ae hst hd]
    refine iSup_congr fun j => ?_
    by_cases hj : V x ∈ Sub (W j)
    · simp only [s, hj, true_and, ite_true]
      exact h2 j _ hl
    · simp only [s, hj, false_and, ite_false, ofPred_false, measure_empty]
  have key : ∀ O : Set WallSample, MeasurableSet O → O ⊆ E →
      fullPair ρ σ {y | fstS y ∈ O ∧ ∃ j, V (fstS y) ∈ Sub (W j) ∧ (K (fstS y), y.2.2) ∈ M j} =
        ∫⁻ x in O, Φ (K x, V x) ∂ρ := by
    intro O mO hO
    have h1 := fullPair_slice (σ := σ) hρ ((measurable_fst mO).inter mA)
    refine h1.trans ?_
    rw [← lintegral_indicator mO]
    refine lintegral_congr_ae ?_
    filter_upwards [hslice] with x hx
    by_cases hxO : x ∈ O
    · rw [indicator_of_mem hxO, ← hx (hO hxO)]
      congr 1; ext T; simp [hxO]
    · rw [indicator_of_notMem hxO]
      refine measure_mono_null (fun T hT => ?_) (measure_empty (μ := σ.condKernel x.1))
      exact (hxO hT.1).elim
  rw [key _ (mE.inter mU) inter_subset_left, key _ (mE.diff mU) sdiff_subset]
  have h1 : ∫⁻ x in E ∩ U, Φ (K x, V x) ∂ρ = ∫⁻ x in E ∩ U, Φ (F x, V x) ∂ρ := by
    refine lintegral_congr_ae ((ae_restrict_iff' (mE.inter mU)).2 ?_)
    filter_upwards [hlift] with x hx hxE
    obtain ⟨-, -, hF⟩ := hx hxE.1
    refine iSup_congr fun j => ?_
    by_cases hj : V x ∈ Sub (W j)
    · simp only [hj, ite_true]
      refine hoff j _ _ fun φ hφ => ?_
      have h0 : ∫ z in points (V x), φ z = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
        by_contra hne
        exact hφ.le_bot ⟨subset_tsupport _ hne, subset_closure (hj.2 (subset_closure hz))⟩
      rw [hF, h0, mul_zero, sub_zero]
    · simp only [hj, ite_false]
  rw [h1, ← lintegral_map (f := Φ) (g := fun x => (F x, V x)) mΦ (mF.prodMk mV), hlaw,
    lintegral_map mΦ (mK.prodMk mV)]

end CriticalFK.P1247
