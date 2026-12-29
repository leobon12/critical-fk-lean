import CriticalFK.P1142Point

/-! P1142: the mixed mean, read from the two records alone, and its weighted average. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H)
open LQGMetric (DistOn TestOn)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.P1142
open P25 P25.Disc

open Classical in
/-- One size of bumps. -/
def qn (n : ℕ) (S C : Set ℂ) (g g' : DistOn upperHalfPlaneOpens) (y : ℂ) : ℝ :=
  if rd (dn n) (dn_pos n) S C y ≤ Real.log 48 then pt (dn n) (dn_pos n) g y
  else pt (dn n) (dn_pos n) g' y

/-- The mean of the set with the comparable conformal radius. -/
def Q (S C : Set ℂ) (g g' : DistOn upperHalfPlaneOpens) (y : ℂ) : ℝ :=
  limUnder atTop fun n => qn n S C g g' y

/-- Its weighted average over the cell of `z`. -/
def Rk (ρ : ℝ) (S C : Set ℂ) (g g' : DistOn upperHalfPlaneOpens) (z : ℂ) : ℝ :=
  (mass (ball 0 ρ)).toReal⁻¹ * ∫ y, (W ρ C z y).toReal * Q S C g g' y

section Meas
variable {Ω : Type} [MeasurableSpace Ω] {A C : Ω → Set ℂ}
  {gA gB : Ω → DistOn upperHalfPlaneOpens}

theorem measurable_Q (hA : Measurable[_, hittingSigma] A)
    (hAc : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω)) (hC : Measurable[_, hittingSigma] C)
    (hCc : ∀ ω, C ω ⊆ H ∧ IsOpen (H \ C ω)) (hgA : Measurable gA) (hgB : Measurable gB) :
    Measurable fun p : Ω × ℂ => Q (A p.1) (C p.1) (gA p.1) (gB p.1) p.2 := by
  refine (StronglyMeasurable.limUnder fun n => ?_).measurable
  refine Measurable.stronglyMeasurable ?_
  exact Measurable.ite (measurableSet_le (measurable_rd hA hAc hC hCc (dn_pos n)) measurable_const)
    (measurable_pt hgA (dn_pos n)) (measurable_pt hgB (dn_pos n))

theorem measurable_Rk (hA : Measurable[_, hittingSigma] A)
    (hAc : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω)) (hC : Measurable[_, hittingSigma] C)
    (hCc : ∀ ω, C ω ⊆ H ∧ IsOpen (H \ C ω)) (hgA : Measurable gA) (hgB : Measurable gB)
    (ρ : ℝ) (z : ℂ) :
    Measurable fun ω => Rk ρ (A ω) (C ω) (gA ω) (gB ω) z := by
  have h1 : Measurable fun p : Ω × ℂ => (W ρ (C p.1) z p.2).toReal *
      Q (A p.1) (C p.1) (gA p.1) (gB p.1) p.2 :=
    (measurable_W hC hCc ρ z).ennreal_toReal.mul (measurable_Q hA hAc hC hCc hgA hgB)
  exact (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable.const_mul _

end Meas

section Cells
variable {S C : Set ℂ} {z : ℂ} {φ f φ' f' : ℂ → ℂ}

theorem rd_eq (hS : IsOpen (H \ S)) (hC : IsOpen (H \ C)) (hSC : S ⊆ C)
    (hO : Cell (connectedComponentIn (H \ C) z) z φ f)
    (hV : Cell (connectedComponentIn (H \ S) z) z φ' f') {y : ℂ}
    (hy : y ∈ connectedComponentIn (H \ C) z) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hδ : 0 < δ,
      rd δ hδ S C y = Real.log (cr φ' y) - Real.log (cr φ y) := by
  have hsub : H \ C ⊆ H \ S := sdiff_subset_sdiff_right hSC
  have hyV : y ∈ connectedComponentIn (H \ S) z := connectedComponentIn_mono z hsub hy
  have hyC : y ∈ H \ C := connectedComponentIn_subset _ _ hy
  obtain ⟨o1, -, o3⟩ := cell_facts hC (z := z) rfl
  obtain ⟨s1, -, s3⟩ := cell_facts hS (z := z) rfl
  filter_upwards [eventually_Fr hC hyC] with δ hF hδ
  have hFS : Fr (2 * δ) S y := ⟨hF.1, hF.2.mono_left hSC⟩
  have hi : δ < y.im := by have := hF.1; linarith
  have bC := o3 y hy δ (hF.sub hδ)
  have bS := s3 y hyV δ (hFS.sub hδ)
  have hOH : connectedComponentIn (H \ C) z ⊆ H :=
    (connectedComponentIn_subset _ _).trans sdiff_subset
  have hVH : connectedComponentIn (H \ S) z ⊆ H :=
    (connectedComponentIn_subset _ _).trans sdiff_subset
  have e1 := rcov_cell sdiff_subset hO (connectedComponentIn_subset _ _) o1 hδ bC bC
  have e2 := rcov_cell sdiff_subset hV (connectedComponentIn_subset _ _) s1 hδ bS bS
  rw [greenDiff_diag hOH hO hy] at e1
  rw [greenDiff_diag hVH hV hyV] at e2
  have e3 : rd δ hδ S C y = rcov (H \ C) δ y y - rcov (H \ S) δ y y := by
    rw [rd, covJ_eq hδ _ hi hi, covJ_eq hδ _ hi hi, rcov, rcov, ← sub_div]; congr 1; ring
  rw [e3, e1, e2]; ring

/-- The mixed mean in the cell of the union. -/
theorem Q_eq {S' : Set ℂ} (hS : IsOpen (H \ S)) (hS' : IsOpen (H \ S')) (hC : IsOpen (H \ C))
    (hSC : S ⊆ C) (hSC' : S' ⊆ C)
    (hO : Cell (connectedComponentIn (H \ C) z) z φ f)
    (hV : Cell (connectedComponentIn (H \ S) z) z φ' f')
    {g g' : DistOn upperHalfPlaneOpens} {v v' : ℂ → ℝ}
    (hv : InnerProductSpace.HarmonicOnNhd v (H \ S))
    (hT : ∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ H \ S → g φ = ∫ x, v x * φ x)
    (hv' : InnerProductSpace.HarmonicOnNhd v' (H \ S'))
    (hT' : ∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ H \ S' → g' φ = ∫ x, v' x * φ x)
    {y : ℂ} (hy : y ∈ connectedComponentIn (H \ C) z) :
    (1 / 48 * cr φ' y ≤ cr φ y → Q S C g g' y = v y) ∧
      (¬ 1 / 48 * cr φ' y ≤ cr φ y → Q S C g g' y = v' y) := by
  have hyC : y ∈ H \ C := connectedComponentIn_subset _ _ hy
  have hyV : y ∈ connectedComponentIn (H \ S) z :=
    connectedComponentIn_mono z (sdiff_subset_sdiff_right hSC) hy
  have hc := hO.cr_pos hy
  have hc' := hV.cr_pos hyV
  have hiff : 1 / 48 * cr φ' y ≤ cr φ y ↔
      Real.log (cr φ' y) - Real.log (cr φ y) ≤ Real.log 48 := by
    rw [← Real.log_le_log_iff (by positivity) hc, Real.log_mul (by norm_num) hc'.ne',
      one_div, Real.log_inv]
    constructor <;> intro h <;> linarith
  have h1 := dn_lim.eventually (rd_eq hS hC hSC hO hV hy)
  have h2 := dn_lim.eventually (eventually_Fr hC hyC)
  constructor
  · intro h
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [h1, h2] with n k1 k2
    rw [qn, if_pos (by rw [k1 (dn_pos n)]; exact hiff.1 h),
      pt_eq hS hv hT (dn_pos n) ⟨k2.1, k2.2.mono_left hSC⟩]
  · intro h
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [h1, h2] with n k1 k2
    rw [qn, if_neg (by rw [k1 (dn_pos n)]; exact fun k => h (hiff.2 k)),
      pt_eq hS' hv' hT' (dn_pos n) ⟨k2.1, k2.2.mono_left hSC'⟩]

end Cells

/-- One sample point: the mean of the union against the recorded average. -/
theorem point_close {S₁ S₂ : Set ℂ} (h1 : IsOpen (H \ S₁)) (h2 : IsOpen (H \ S₂))
    (hC : IsOpen (H \ (S₁ ∪ S₂))) {z : ℂ} (hz : z ∈ H \ (S₁ ∪ S₂))
    (s1 : IsSimplyConnected (connectedComponentIn (H \ S₁) z))
    (s2 : IsSimplyConnected (connectedComponentIn (H \ S₂) z))
    (s3 : IsSimplyConnected (connectedComponentIn (H \ (S₁ ∪ S₂)) z))
    {g₁ g₂ g : DistOn upperHalfPlaneOpens} {v₁ v₂ v : ℂ → ℝ}
    (hv₁ : InnerProductSpace.HarmonicOnNhd v₁ (H \ S₁))
    (hT₁ : ∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ H \ S₁ → g₁ φ = ∫ x, v₁ x * φ x)
    (hv₂ : InnerProductSpace.HarmonicOnNhd v₂ (H \ S₂))
    (hT₂ : ∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ H \ S₂ → g₂ φ = ∫ x, v₂ x * φ x)
    (hv : InnerProductSpace.HarmonicOnNhd v (H \ (S₁ ∪ S₂)))
    (hT : ∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ H \ (S₁ ∪ S₂) → g φ = ∫ x, v x * φ x)
    (hQ : Measurable fun y => Q S₁ (S₁ ∪ S₂) g₁ g₂ y)
    {η T ε : ℝ} (hη : 0 < η) (hT0 : 0 < T) (hε : 0 < ε) :
    ∃ R < 1, ∀ ρ, R < ρ → 0 < ρ → ρ < 1 →
      ENNReal.ofReal |v z - Rk ρ S₁ (S₁ ∪ S₂) g₁ g₂ z| * mass (ball 0 ρ) ≤
        ENNReal.ofReal ε * mass (ball 0 ρ) + ENNReal.ofReal (48 ^ 2) *
          (I η T ρ S₁ (S₁ ∪ S₂) z g₁ g + I η T ρ S₂ (S₁ ∪ S₂) z g₂ g) := by
  have u1 : H \ (S₁ ∪ S₂) ⊆ H \ S₁ := sdiff_subset_sdiff_right subset_union_left
  have u2 : H \ (S₁ ∪ S₂) ⊆ H \ S₂ := sdiff_subset_sdiff_right subset_union_right
  obtain ⟨φ, f, hO⟩ := cell_of hC hz s3
  obtain ⟨φ₁, f₁, hA⟩ := cell_of h1 (u1 hz) s1
  obtain ⟨φ₂, f₂, hB⟩ := cell_of h2 (u2 hz) s2
  have hOs : connectedComponentIn (H \ (S₁ ∪ S₂)) z ⊆ H \ (S₁ ∪ S₂) :=
    connectedComponentIn_subset _ _
  have hq := fun y (hy : y ∈ connectedComponentIn (H \ (S₁ ∪ S₂)) z) =>
    Q_eq h1 h2 hC subset_union_left subset_union_right hO hA hv₁ hT₁ hv₂ hT₂ hy
  obtain ⟨R, hR, hR2⟩ := close_sum hO hA hB (connectedComponentIn_mono z u1)
    (connectedComponentIn_mono z u2) (fun y hy => cov_dist hC hy) (u := v)
    (fun y hy => (hq y hy).1) (fun y hy => (hq y hy).2)
    (η := 1 - Real.exp (-η ^ 2)) (by
      have : Real.exp (-η ^ 2) < 1 := by
        rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (neg_lt_zero.2 (pow_pos hη 2))
      linarith) hT0 hε
  have hae : ∀ᵐ y : ℂ, y ≠ z := by rw [ae_iff]; simp
  refine ⟨R, hR, fun ρ h3 h0 h4 => ?_⟩
  have hw : (fun y => (W ρ (S₁ ∪ S₂) z y).toReal) =ᵐ[volume] fun y =>
      (dens (connectedComponentIn (H \ (S₁ ∪ S₂)) z) φ ρ y).toReal := by
    filter_upwards [hae] with y hy
    rw [W_eq hC rfl hO h4 hy]
  refine (mean_close hO (fun x hx => hv x (hOs hx)) hQ h0 h4 hw).trans ((hR2 ρ h3 h4).trans ?_)
  refine add_le_add le_rfl (mul_le_mul_right (add_le_add ?_ ?_) _)
  · refine lintegral_mono_ae ?_
    filter_upwards [hae] with y hy
    rw [W_eq h1 rfl hA h4 hy]
    exact mul_le_mul_right (part_le h1 hC subset_union_left hO hA hv₁ hT₁ hv hT y) _
  · refine lintegral_mono_ae ?_
    filter_upwards [hae] with y hy
    rw [W_eq h2 rfl hB h4 hy]
    exact mul_le_mul_right (part_le h2 hC subset_union_right hO hB hv₂ hT₂ hv hT y) _

end CriticalFK.P1142
