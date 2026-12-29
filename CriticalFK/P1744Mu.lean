import CriticalFK.P1744Cell

/-! P1744: for the given law, the probability that all aligned codes of a stopped cell are bad is at most the mean of the product of the bounds. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1744
open MoT.S03S2 S10 S15 P348

variable {Rl : ℝ} (F : FT Rl)

/-- The local fields of a window. -/
abbrev loc (W : Window) (f : PlaneField × AuxiliaryField) : LocalPair W := S16.localFields W f

theorem meas_loc (W : Window) : Measurable (loc W) :=
  ((Lib.N2_3R.measurable_restrictField le_top).comp measurable_fst).prodMk
    ((Lib.N21_2Fin.measurable_reduce _).comp ((Lib.N2_3R.measurable_restrictField le_top).comp ((Lib.N21_2Fin.measurable_rep commonPeriod_pos).comp measurable_snd)))

theorem locW_loc {W : Window} {c : GridCode} (h : In Uw W gT c) (f : PlaneField × AuxiliaryField) :
    locW Uw gT (loc W f) c = P546.trialPair c f := by
  have e0 : labelHeight gT.displacement (gridShell gT c).label = ((gridShell gT c).label : ℝ) * Real.log 2 := add_zero _
  refine Prod.ext ?_ ?_
  · change shift (MoT.S03F1.comp Uw _ (restrictField W f.1)) _ = shift (MoT.S03F1.comp Uw _ f.1) _
    rw [comp_rest h.conf le_top, e0]; rfl
  · exact (pull_local Uw_ne h.conf f.2).symm

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {E : Ω → PlaneField × AuxiliaryField}
  {Φ : ℤ → LocalPair Uw → ℝ≥0∞} {T : Set (LocalPair Uw)} {bad : GridCode → Set Ω} {O : Set ℂ}

/-- The hypothesis of the engine: products along disjoint annuli. -/
def Prods (μ : Measure Ω) (E : Ω → PlaneField × AuxiliaryField) (Φ : ℤ → LocalPair Uw → ℝ≥0∞) (bad : GridCode → Set Ω) (O : Set ℂ) : Prop :=
  ∀ C : Finset GridCode, (∀ c ∈ C, P546.Clear O c) →
    (∀ c ∈ C, ∀ c' ∈ C, c ≠ c' → Disjoint (P546.trialAnnulus c) (P546.trialAnnulus c')) →
    ∀ B : Set (PlaneField × AuxiliaryField), MeasurableSet B →
      μ (E ⁻¹' B ∩ ⋂ c ∈ C, bad c) ≤ ∫⁻ ω in E ⁻¹' B, ∏ c ∈ C, Φ (I01.actualShell c).label (P546.trialPair c (E ω)) ∂μ

theorem clear_of {W : Window} (hW : points W ⊆ O) {j : ℕ} {n : ℤ × ℤ}
    (h : Metric.closedBall (lat gT.gridMesh F.M j n) (2 * (rr F.M j * F.e.Ro)) ⊆ points W) (i : ℤ) : P546.Clear O (cd F.k0 j n i) := by
  have hr := rr_pos F.hM2 j
  rw [Ro30] at h
  unfold P546.Clear
  rw [act_eq, shell_cd]
  exact (Metric.closedBall_subset_closedBall (by simp only; linarith)).trans (h.trans hW)

/-- **One cell.** -/
theorem mu_cell (hE : Measurable E) (hP : Prods μ E Φ bad O) (hT : MeasurableSet T) {W : Window} (hW : points W ⊆ O)
    {N r : ℕ} {G : Finset ℤ} {ρ b : ℝ} {k : ℕ} {z : ℂ} (h : Lc F W ρ k z) {B : Set (PlaneField × AuxiliaryField)} (hB : MeasurableSet B) :
    μ (E ⁻¹' B ∩ {ω | SR F ρ b k z (loc W (E ω)) ∧ ∀ c ∈ DD F T N r G ρ k z (loc W (E ω)), ω ∈ bad c}) ≤
      ∫⁻ ω in E ⁻¹' B, psi F Φ T N r G ρ b k z (loc W (E ω)) ∂μ := by
  let P := (CD F N r G ρ k z).powerset
  let BC : Finset GridCode → Set (PlaneField × AuxiliaryField) := fun C =>
    B ∩ loc W ⁻¹' ({p | SR F ρ b k z p} ∩ {p | DD F T N r G ρ k z p = C})
  have mBC : ∀ C, MeasurableSet (BC C) := fun C => hB.inter (meas_loc W ((meas_SR F ρ b k z).inter (meas_DD F hT h C)))
  have hsub : E ⁻¹' B ∩ {ω | SR F ρ b k z (loc W (E ω)) ∧ ∀ c ∈ DD F T N r G ρ k z (loc W (E ω)), ω ∈ bad c} ⊆
      ⋃ C ∈ P, E ⁻¹' BC C ∩ ⋂ c ∈ C, bad c := by
    rintro ω ⟨h1, h2, h3⟩
    exact mem_iUnion₂.2 ⟨_, Finset.mem_powerset.2 (Finset.filter_subset _ _), ⟨h1, h2, rfl⟩, mem_iInter₂.2 h3⟩
  have hone : ∀ C ∈ P, μ (E ⁻¹' BC C ∩ ⋂ c ∈ C, bad c) ≤ ∫⁻ ω in E ⁻¹' BC C, psi F Φ T N r G ρ b k z (loc W (E ω)) ∂μ := by
    intro C hC
    rcases (E ⁻¹' BC C).eq_empty_or_nonempty with h0 | ⟨ω₀, h0⟩
    · rw [h0, empty_inter, measure_empty]; exact zero_le
    have hCD : ∀ c ∈ C, c ∈ CD F N r G ρ k z := Finset.mem_powerset.1 hC
    have e0 : DD F T N r G ρ k z (loc W (E ω₀)) = C := h0.2.2
    refine (hP C (fun c hc => ?_) (by rw [← e0]; exact DD_disj F) _ (mBC C)).trans (le_of_eq ?_)
    · obtain ⟨j, h1, h2, l, -, -, rfl⟩ := (mem_CD F).1 (hCD c hc)
      exact clear_of F hW (h j h1.le h2) _
    · refine setLIntegral_congr_fun (hE (mBC C)) fun ω hω => ?_
      have e1 : DD F T N r G ρ k z (loc W (E ω)) = C := hω.2.2
      have e2 : SR F ρ b k z (loc W (E ω)) := hω.2.1
      simp only [psi]
      rw [ite_eq_left e2, e1]
      exact Finset.prod_congr rfl fun c hc => by rw [locW_loc (in_CD F h (hCD c hc))]; rfl
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum hone).trans ?_))
  rw [← lintegral_biUnion_finset (fun C _ C' _ hne => disjoint_left.2 fun ω h1 h2 => hne (h1.2.2.symm.trans h2.2.2))
    (fun C _ => hE (mBC C))]
  exact lintegral_mono_set (iUnion₂_subset fun C _ ω hω => hω.1)

end CriticalFK.P1744
