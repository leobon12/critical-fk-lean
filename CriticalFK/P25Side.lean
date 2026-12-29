import CriticalFK.P25MeasDens

/-! P25: the error on one side, averaged over the sample and over the weighted disc. -/
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H greenH zeroGFFTestCov)
open LQGMetric (DistOn TestOn IsZeroBoundaryGFF measurable_distOn_apply)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.P25
open Disc
universe u

/-- A closed set with its record, the mean `g` given the record, and the mean as a function. -/
structure LSet {Ω : Type u} (𝒢 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω) (h : Ω → DistOn upperHalfPlaneOpens)
    (A : Ω → Set ℂ) (g : Ω → DistOn upperHalfPlaneOpens) (v : Ω → ℂ → ℝ) : Prop where
  le : 𝒢 ≤ mΩ
  meas : Measurable[𝒢, hittingSigma] A
  rel : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω)
  gm : Measurable[𝒢] g
  cond : IsCondZeroBoundaryGFF P 𝒢 (fun ω => H \ A ω) fun ω => h ω - g ω
  harm : ∀ᵐ ω ∂P, InnerProductSpace.HarmonicOnNhd (v ω) (H \ A ω)
  eq : ∀ᵐ ω ∂P, ∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ H \ A ω → g ω φ = ∫ x, v ω x * φ x
  cells : ∀ᵐ ω ∂P, ∀ y ∈ H \ A ω, IsSimplyConnected (connectedComponentIn (H \ A ω) y)

variable {Ω : Type u} [mΩ : MeasurableSpace Ω]

/-- The mean at a point, from a bump. -/
def pt (δ : ℝ) (hδ : 0 < δ) (T : DistOn upperHalfPlaneOpens) (y : ℂ) : ℝ :=
  T (bumpTestH δ hδ y) / (δ ^ 2 * bumpMass)

theorem pt_eq {T : DistOn upperHalfPlaneOpens} {v : ℂ → ℝ} {S : Set ℂ} (hS : IsOpen (H \ S))
    (hv : InnerProductSpace.HarmonicOnNhd v (H \ S))
    (hT : ∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ H \ S → T φ = ∫ x, v x * φ x)
    {δ : ℝ} (hδ : 0 < δ) {y : ℂ} (hy : Fr (2 * δ) S y) : pt δ hδ T y = v y := by
  have hb := hy.sub hδ
  have hi : δ < y.im := by have := hy.1; linarith
  have e : (bumpTestH δ hδ y : ℂ → ℝ) = bumpFun y δ := coe_bumpTestH_of_lt hδ hi
  have hm : δ ^ 2 * bumpMass ≠ 0 := by have := bumpMass_pos; positivity
  rw [pt, hT _ (by
      show tsupport (bumpTestH δ hδ y : ℂ → ℝ) ⊆ _
      rw [e]; exact (tsupport_bumpFun_subset hδ).trans hb), e,
    integral_mul_bumpFun_of_harmonic hS hv hδ hb]
  exact mul_div_cancel_right₀ _ hm

/-- The integrand of the error with bumps of size `δ`. -/
def err (δ : ℝ) (hδ : 0 < δ) (η T : ℝ) (S C : Set ℂ) (gA gC : DistOn upperHalfPlaneOpens) (y : ℂ) :
    ℝ≥0∞ :=
  {y | Fr (2 * δ) C y ∧ rd δ hδ S C y ≤ η ^ 2}.indicator
      (fun y => ENNReal.ofReal |pt δ hδ gC y - pt δ hδ gA y|) y +
    {y | Fr (2 * δ) C y ∧ rd δ hδ S C y ≤ Real.log 48}.indicator
      (fun y => ENNReal.ofReal ((pt δ hδ gC y - pt δ hδ gA y) ^ 2)) y * ENNReal.ofReal T⁻¹

/-- The sequence of sizes. -/
def dn (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
theorem dn_pos (n : ℕ) : 0 < dn n := by unfold dn; positivity
theorem dn_lim : Tendsto dn atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n => dn_pos n⟩

/-- The weight in the cell of `z`. -/
def W (ρ : ℝ) (S : Set ℂ) (z y : ℂ) : ℝ≥0∞ := liminf (fun n => densA (dn n) ρ S z y) atTop

section Cells
variable {S C : Set ℂ} {z : ℂ}

theorem cell_facts (hS : IsOpen (H \ S)) {V : Set ℂ} (hVd : V = connectedComponentIn (H \ S) z) :
    IsOpen ((H \ S) \ V) ∧
    (∀ y ∈ (H \ S) \ V, ∀ δ : ℝ, closedBall y δ ⊆ H \ S → closedBall y δ ⊆ (H \ S) \ V) ∧
    ∀ y ∈ V, ∀ δ : ℝ, closedBall y δ ⊆ H \ S → closedBall y δ ⊆ V := by
  subst hVd
  have k2 : ∀ y ∈ (H \ S) \ connectedComponentIn (H \ S) z, ∀ D : Set ℂ, IsPreconnected D →
      y ∈ D → D ⊆ H \ S → D ⊆ (H \ S) \ connectedComponentIn (H \ S) z := by
    intro y hy D hD hyD hDS w hw
    refine ⟨hDS hw, fun hwz => hy.2 ?_⟩
    rw [connectedComponentIn_eq hwz]
    exact hD.subset_connectedComponentIn hw hDS hyD
  refine ⟨isOpen_iff.2 fun y hy => ?_, fun y hy δ hb => ?_, fun y hy δ hb => ?_⟩
  · obtain ⟨r, hr, hr2⟩ := isOpen_iff.1 hS y hy.1
    exact ⟨r, hr, k2 y hy _ (convex_ball y r).isPreconnected (mem_ball_self hr) hr2⟩
  · by_cases h : 0 ≤ δ
    · exact k2 y hy _ (convex_closedBall y δ).isPreconnected (mem_closedBall_self h) hb
    · rw [closedBall_eq_empty.2 (not_le.1 h)]; exact empty_subset _
  · by_cases h : 0 ≤ δ
    · rw [connectedComponentIn_eq hy]
      exact (convex_closedBall y δ).isPreconnected.subset_connectedComponentIn
        (mem_closedBall_self h) hb
    · rw [closedBall_eq_empty.2 (not_le.1 h)]; exact empty_subset _

/-- The Riemann map of the component of `z`. -/
theorem cell_of (hS : IsOpen (H \ S)) (hz : z ∈ H \ S)
    (hs : IsSimplyConnected (connectedComponentIn (H \ S) z)) :
    ∃ φ f, Cell (connectedComponentIn (H \ S) z) z φ f :=
  exists_cell hS.connectedComponentIn (isConnected_connectedComponentIn_iff.2 hz) hs (fun h => by
    have : (0 : ℂ) ∈ H := (connectedComponentIn_subset (H \ S) z (h ▸ mem_univ (0 : ℂ))).1
    exact lt_irrefl (0 : ℝ) this) (mem_connectedComponentIn hz)

theorem W_eq (hS : IsOpen (H \ S)) {φ f : ℂ → ℂ} {V : Set ℂ}
    (hVd : V = connectedComponentIn (H \ S) z) (hV : Cell V z φ f) {ρ : ℝ} (hρ : ρ < 1) {y : ℂ}
    (hy : y ≠ z) : W ρ S z y = dens V φ ρ y := by
  obtain ⟨h1, h2, h3⟩ := cell_facts hS hVd
  have := densA_eq (z := z) (y := y) hS hV (hVd ▸ connectedComponentIn_subset _ _) h1 h2 h3 hy hρ
  exact ((tendsto_const_nhds.congr' ((dn_lim.eventually this).mono fun n hn => hn.symm))).liminf_eq

theorem W_zero (hz : z ∉ H \ S) {ρ : ℝ} {y : ℂ} : W ρ S z y = 0 := by
  have : ∀ n, densA (dn n) ρ S z y = 0 := fun n => by
    rw [densA, if_neg fun h => hz (h.1.sub (dn_pos n) (mem_closedBall_self (dn_pos n).le))]
  simp only [W, this]; exact liminf_const _

theorem lintegral_W (hS : IsOpen (H \ S))
    (hs : ∀ y ∈ H \ S, IsSimplyConnected (connectedComponentIn (H \ S) y)) {ρ : ℝ} (hρ : ρ < 1) :
    ∫⁻ y, W ρ S z y ≤ mass (ball 0 ρ) := by
  by_cases hz : z ∈ H \ S
  · obtain ⟨φ, f, hV⟩ := cell_of hS hz (hs z hz)
    rw [← hV.lintegral_dens_one hρ.le]
    refine le_of_eq (lintegral_congr_ae ?_)
    have : ∀ᵐ y : ℂ, y ≠ z := by
      rw [ae_iff]; simp
    filter_upwards [this] with y hy
    exact W_eq hS rfl hV hρ hy
  · simp [W_zero hz]

end Cells

theorem mul_liminf_le (a : ℝ≥0∞) (u : ℕ → ℝ≥0∞) :
    a * liminf u atTop ≤ liminf (fun n => a * u n) atTop := by
  rw [liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat, ENNReal.mul_iSup]
  exact iSup_mono fun n => le_iInf₂ fun i hi => mul_le_mul_right (iInf₂_le i hi) a

section JointErr
variable {A C : Ω → Set ℂ} {gA gC : Ω → DistOn upperHalfPlaneOpens}

theorem measurable_pt (hg : Measurable gA) {δ : ℝ} (hδ : 0 < δ) :
    Measurable fun p : Ω × ℂ => pt δ hδ (gA p.1) p.2 := by
  have := (measurable_bumpPair hg hδ).div_const (δ ^ 2 * bumpMass)
  refine (congrArg Measurable (funext fun p => ?_)).mp this
  rw [pt, bumpPair]
  split_ifs with h
  · rfl
  · have : ¬ closedBall p.2 δ ⊆ (upperHalfPlaneOpens : Set ℂ) := fun hc =>
      h ((closedBall_subset_upper_iff hδ.le).1 hc)
    simp only [bumpTestH, this, dite_false, map_zero]

theorem measurableSet_E (hA : Measurable[_, hittingSigma] A)
    (hAc : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω)) (hC : Measurable[_, hittingSigma] C)
    (hCc : ∀ ω, C ω ⊆ H ∧ IsOpen (H \ C ω)) {δ : ℝ} (hδ : 0 < δ) (c : ℝ) :
    MeasurableSet {p : Ω × ℂ | Fr (2 * δ) (C p.1) p.2 ∧ rd δ hδ (A p.1) (C p.1) p.2 ≤ c} :=
  (measurableSet_Fr' hC (fun ω => (hCc ω).1) _).inter
    (measurableSet_le (measurable_rd hA hAc hC hCc hδ) measurable_const)

theorem measurable_err (hA : Measurable[_, hittingSigma] A)
    (hAc : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω)) (hC : Measurable[_, hittingSigma] C)
    (hCc : ∀ ω, C ω ⊆ H ∧ IsOpen (H \ C ω)) (hgA : Measurable gA) (hgC : Measurable gC)
    {δ : ℝ} (hδ : 0 < δ) (η T : ℝ) :
    Measurable fun p : Ω × ℂ => err δ hδ η T (A p.1) (C p.1) (gA p.1) (gC p.1) p.2 := by
  have h1 := measurableSet_E hA hAc hC hCc hδ (η ^ 2)
  have h2 := measurableSet_E hA hAc hC hCc hδ (Real.log 48)
  have h3 := (measurable_pt hgC hδ).sub (measurable_pt hgA hδ)
  have h4 : Measurable fun p : Ω × ℂ =>
      ENNReal.ofReal |pt δ hδ (gC p.1) p.2 - pt δ hδ (gA p.1) p.2| :=
    ENNReal.measurable_ofReal.comp (measurable_norm.comp h3)
  have h5 : Measurable fun p : Ω × ℂ =>
      ENNReal.ofReal ((pt δ hδ (gC p.1) p.2 - pt δ hδ (gA p.1) p.2) ^ 2) :=
    ENNReal.measurable_ofReal.comp (h3.pow_const 2)
  exact (h4.indicator h1).add ((h5.indicator h2).mul_const _)

theorem measurable_W (hA : Measurable[_, hittingSigma] A)
    (hAc : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω)) (ρ : ℝ) (z : ℂ) :
    Measurable fun p : Ω × ℂ => W ρ (A p.1) z p.2 :=
  Measurable.liminf fun n => measurable_densA hA hAc (dn_pos n) ρ z

end JointErr
end CriticalFK.P25
