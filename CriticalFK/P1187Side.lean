import CriticalFK.P1187Gauss
import CriticalFK.P25Mean

/-! P1187: the averaged error on one side of the comparison, for the plane windows
moved into the half-plane. The difference `w` of the two means is a function
of the sample and the point; no field on the half-plane is needed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H zeroGFFTestCov)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.P1187
open P25 P25.Disc

/-- The integrand of the error with bumps of size `δ`, with the difference `w` of the means. -/
def errF (δ : ℝ) (hδ : 0 < δ) (η T : ℝ) (S C : Set ℂ) (w : ℂ → ℝ) (y : ℂ) : ℝ≥0∞ :=
  {y | Fr (2 * δ) C y ∧ rd δ hδ S C y ≤ η ^ 2}.indicator (fun y => ENNReal.ofReal |w y|) y +
    {y | Fr (2 * δ) C y ∧ rd δ hδ S C y ≤ Real.log 48}.indicator
      (fun y => ENNReal.ofReal (w y ^ 2)) y * ENNReal.ofReal T⁻¹

def errFL (η T : ℝ) (S C : Set ℂ) (w : ℂ → ℝ) (y : ℂ) : ℝ≥0∞ :=
  liminf (fun n => errF (dn n) (dn_pos n) η T S C w y) atTop

variable {Ω : Type} {𝒢 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {A C : Ω → Set ℂ} {w : Ω × ℂ → ℝ}

/-- The Gaussian input: for each size and point, two nested laws of one variable on the
event where the point is free. -/
def Nested (𝒢 𝒥 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (A C : Ω → Set ℂ) (w : Ω × ℂ → ℝ) : Prop :=
  ∀ (δ : ℝ) (hδ : 0 < δ) (y : ℂ), (∀ ω, ¬ Fr (2 * δ) (C ω) y) ∨
    ∃ X X₂ m₀ m₂ V₀ V₂ : Ω → ℝ, Measurable X ∧ Measurable X₂ ∧
      CondGauss 𝒢 P X₂ m₂ V₂ ∧ CondGauss 𝒥 P X m₀ V₀ ∧
      ∀ᵐ ω ∂P, Fr (2 * δ) (C ω) y → X ω = X₂ ω ∧ m₀ ω - m₂ ω = w (ω, y) ∧
        V₂ ω - V₀ ω = rd δ hδ (A ω) (C ω) y

theorem side_one (hN : Nested 𝒢 𝒥 P A C w) (hJ : 𝒢 ≤ 𝒥)
    (hA : Measurable[𝒢, hittingSigma] A) (hAr : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω))
    (hC : Measurable[𝒥, hittingSigma] C) (hCr : ∀ ω, C ω ⊆ H ∧ IsOpen (H \ C ω))
    (hwm : Measurable w) (hle : 𝒥 ≤ mΩ)
    {η : ℝ} (hη : 0 < η) (T : ℝ) {δ : ℝ} (hδ : 0 < δ) {q : Ω → ℝ≥0∞}
    (hq : Measurable[𝒢] q) (y : ℂ) :
    ∫⁻ ω, q ω * errF δ hδ η T (A ω) (C ω) (fun y => w (ω, y)) y ∂P ≤
      kap η T * ∫⁻ ω, q ω ∂P := by
  rcases hN δ hδ y with h | ⟨X, X₂, m₀, m₂, V₀, V₂, hX, hX2, c2, c0, hF⟩
  · have e : ∀ ω, errF δ hδ η T (A ω) (C ω) (fun y => w (ω, y)) y = 0 := fun ω => by
      rw [errF, indicator_of_notMem fun k => h ω k.1, indicator_of_notMem fun k => h ω k.1]
      simp
    simp [e]
  have hAJ : Measurable[𝒥, hittingSigma] A := hA.mono hJ le_rfl
  have hE : ∀ c, MeasurableSet[𝒥]
      {ω | Fr (2 * δ) (C ω) y ∧ rd δ hδ (A ω) (C ω) y ≤ c} := fun c =>
    (@measurable_prodMk_right Ω ℂ 𝒥 _ y) (@measurableSet_E Ω 𝒥 A C hAJ hAr hC hCr δ hδ c)
  have hag : ∀ c, ∀ᵐ ω ∂P, ω ∈ {ω | Fr (2 * δ) (C ω) y ∧ rd δ hδ (A ω) (C ω) y ≤ c} →
      X ω = X₂ ω := fun c => hF.mono fun ω h k => (h k.1).1
  have r : ∀ c, ∀ᵐ ω ∂P, ω ∈ {ω | Fr (2 * δ) (C ω) y ∧ rd δ hδ (A ω) (C ω) y ≤ c} →
      V₂ ω - V₀ ω ≤ c := fun c => hF.mono fun ω h k => (h k.1).2.2.trans_le k.2
  have b1 := w_abs hX hX2 c2 c0 (hag _) hJ hq (hE (η ^ 2)) hη (r _)
  have b2 := w_sq hX hX2 c2 c0 (hag _) hJ hq (hE (Real.log 48)) (r _)
  have hqm : Measurable q := hq.mono (hJ.trans hle) le_rfl
  have hw1 : Measurable fun ω => w (ω, y) := hwm.comp measurable_prodMk_right
  have m1 : Measurable fun ω => q ω *
      {ω | Fr (2 * δ) (C ω) y ∧ rd δ hδ (A ω) (C ω) y ≤ η ^ 2}.indicator
        (fun ω => ENNReal.ofReal |w (ω, y)|) ω :=
    hqm.mul ((ENNReal.measurable_ofReal.comp (measurable_norm.comp hw1)).indicator (hle _ (hE _)))
  calc _ = ∫⁻ ω, (q ω * {ω | Fr (2 * δ) (C ω) y ∧ rd δ hδ (A ω) (C ω) y ≤ η ^ 2}.indicator
        (fun ω => ENNReal.ofReal |w (ω, y)|) ω +
        q ω * {ω | Fr (2 * δ) (C ω) y ∧ rd δ hδ (A ω) (C ω) y ≤ Real.log 48}.indicator
        (fun ω => ENNReal.ofReal (w (ω, y) ^ 2)) ω * ENNReal.ofReal T⁻¹) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [errF, mul_add, ← mul_assoc]; rfl
    _ ≤ _ := by
        rw [lintegral_add_left m1, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, kap, add_mul]
        refine add_le_add (le_trans (le_of_eq (lintegral_congr_ae ?_)) b1) ?_
        · filter_upwards [hF] with ω h
          by_cases k : ω ∈ {ω | Fr (2 * δ) (C ω) y ∧ rd δ hδ (A ω) (C ω) y ≤ η ^ 2}
          · rw [indicator_of_mem k, indicator_of_mem k, (h k.1).2.1]
          · rw [indicator_of_notMem k, indicator_of_notMem k]
        rw [mul_right_comm]
        refine mul_le_mul_left (le_trans (le_of_eq (lintegral_congr_ae ?_)) b2) _
        filter_upwards [hF] with ω h
        by_cases k : ω ∈ {ω | Fr (2 * δ) (C ω) y ∧ rd δ hδ (A ω) (C ω) y ≤ Real.log 48}
        · rw [indicator_of_mem k, indicator_of_mem k, (h k.1).2.1]
        · rw [indicator_of_notMem k, indicator_of_notMem k]

theorem measurable_errF (hA : Measurable[_, hittingSigma] A)
    (hAr : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω)) (hC : Measurable[_, hittingSigma] C)
    (hCr : ∀ ω, C ω ⊆ H ∧ IsOpen (H \ C ω)) (hw : Measurable w)
    {δ : ℝ} (hδ : 0 < δ) (η T : ℝ) :
    Measurable fun p : Ω × ℂ => errF δ hδ η T (A p.1) (C p.1) (fun y => w (p.1, y)) p.2 := by
  have h1 := measurableSet_E hA hAr hC hCr hδ (η ^ 2)
  have h2 := measurableSet_E hA hAr hC hCr hδ (Real.log 48)
  have h4 : Measurable fun p : Ω × ℂ => ENNReal.ofReal |w (p.1, p.2)| :=
    ENNReal.measurable_ofReal.comp (measurable_norm.comp hw)
  have h5 : Measurable fun p : Ω × ℂ => ENNReal.ofReal (w (p.1, p.2) ^ 2) :=
    ENNReal.measurable_ofReal.comp (hw.pow_const 2)
  exact (h4.indicator h1).add ((h5.indicator h2).mul_const _)

/-- The averaged error over the weighted disc of radius `ρ`. -/
def J (η T ρ : ℝ) (S C : Set ℂ) (z : ℂ) (w : ℂ → ℝ) : ℝ≥0∞ :=
  ∫⁻ y, W ρ S z y * errFL η T S C w y

theorem measurable_J (hA : Measurable[_, hittingSigma] A)
    (hAr : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω)) (hC : Measurable[_, hittingSigma] C)
    (hCr : ∀ ω, C ω ⊆ H ∧ IsOpen (H \ C ω)) (hw : Measurable w) (η T ρ : ℝ) (z : ℂ) :
    Measurable fun ω => J η T ρ (A ω) (C ω) z fun y => w (ω, y) := by
  have : Measurable fun p : Ω × ℂ => W ρ (A p.1) z p.2 *
      errFL η T (A p.1) (C p.1) (fun y => w (p.1, y)) p.2 :=
    (measurable_W hA hAr ρ z).mul (Measurable.liminf fun n =>
      measurable_errF hA hAr hC hCr hw (dn_pos n) η T)
  exact this.lintegral_prod_right'

theorem side_bound (hN : Nested 𝒢 𝒥 P A C w) (hJ : 𝒢 ≤ 𝒥)
    (hA : Measurable[𝒢, hittingSigma] A) (hAr : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω))
    (hC : Measurable[𝒥, hittingSigma] C) (hCr : ∀ ω, C ω ⊆ H ∧ IsOpen (H \ C ω))
    (hw : Measurable w) (hle : 𝒥 ≤ mΩ)
    (hs : ∀ᵐ ω ∂P, ∀ y ∈ H \ A ω, IsSimplyConnected (connectedComponentIn (H \ A ω) y))
    {η : ℝ} (hη : 0 < η) (T : ℝ) {ρ : ℝ} (hρ : ρ < 1) (z : ℂ) :
    ∫⁻ ω, J η T ρ (A ω) (C ω) z (fun y => w (ω, y)) ∂P ≤ kap η T * mass (ball 0 ρ) := by
  have mA : Measurable[mΩ, hittingSigma] A := hA.mono (hJ.trans hle) le_rfl
  have mC : Measurable[mΩ, hittingSigma] C := hC.mono hle le_rfl
  have mW : Measurable fun p : Ω × ℂ => W ρ (A p.1) z p.2 := measurable_W mA hAr ρ z
  have hk : kap η T ≠ ⊤ := by
    unfold kap
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have h1 := fub (P := P) (w := fun p : Ω × ℂ => W ρ (A p.1) z p.2)
    (e := fun n p => errF (dn n) (dn_pos n) η T (A p.1) (C p.1) (fun y => w (p.1, y)) p.2) mW
    (fun n => measurable_errF mA hAr mC hCr hw (dn_pos n) η T) hk fun n y =>
      side_one hN hJ hA hAr hC hCr hw hle hη T (dn_pos n)
        ((@measurable_W Ω 𝒢 A hA hAr ρ z).comp (@measurable_prodMk_right Ω ℂ 𝒢 _ y)) y
  refine h1.trans (mul_le_mul_right ?_ _)
  calc _ ≤ ∫⁻ _, mass (ball 0 ρ) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hs] with ω hω
        exact lintegral_W (hAr ω).2 hω hρ
    _ = _ := by simp

/-- At one sample point the error contains the error of `P25CellCmp`. -/
theorem part_le {S C : Set ℂ} (hS : IsOpen (H \ S)) (hC : IsOpen (H \ C)) (hSC : S ⊆ C) {z : ℂ}
    {φ f φ' f' : ℂ → ℂ} (hO : Cell (connectedComponentIn (H \ C) z) z φ f)
    (hV : Cell (connectedComponentIn (H \ S) z) z φ' f') {η T : ℝ} (w : ℂ → ℝ) (y : ℂ) :
    part (connectedComponentIn (H \ C) z) φ φ' (1 / 48) (1 - Real.exp (-η ^ 2)) T w y ≤
      errFL η T S C w y := by
  have hsub : H \ C ⊆ H \ S := sdiff_subset_sdiff_right hSC
  by_cases hy : y ∈ connectedComponentIn (H \ C) z
  swap
  · rw [part, indicator_of_notMem fun h => hy h.1, indicator_of_notMem fun h => hy h.1]; simp
  have hyV : y ∈ connectedComponentIn (H \ S) z := connectedComponentIn_mono z hsub hy
  have hyC : y ∈ H \ C := connectedComponentIn_subset _ _ hy
  obtain ⟨o1, -, o3⟩ := cell_facts hC (z := z) rfl
  obtain ⟨s1, -, s3⟩ := cell_facts hS (z := z) rfl
  have hc := hO.cr_pos hy
  have hc' := hV.cr_pos hyV
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ hδ : 0 < δ,
      part (connectedComponentIn (H \ C) z) φ φ' (1 / 48) (1 - Real.exp (-η ^ 2)) T
        w y ≤ errF δ hδ η T S C w y := by
    filter_upwards [eventually_Fr hC hyC] with δ hF hδ
    have hFS : Fr (2 * δ) S y := ⟨hF.1, hF.2.mono_left hSC⟩
    have hi : δ < y.im := by have := hF.1; linarith
    have bC := o3 y hy δ (hF.sub hδ)
    have bS := s3 y hyV δ (hFS.sub hδ)
    have hOH : connectedComponentIn (H \ C) z ⊆ H :=
      (connectedComponentIn_subset _ _).trans sdiff_subset
    have hVH : connectedComponentIn (H \ S) z ⊆ H :=
      (connectedComponentIn_subset _ _).trans sdiff_subset
    have hr : rd δ hδ S C y = Real.log (cr φ' y) - Real.log (cr φ y) := by
      have e1 := rcov_cell sdiff_subset hO (connectedComponentIn_subset _ _) o1 hδ bC bC
      have e2 := rcov_cell sdiff_subset hV (connectedComponentIn_subset _ _) s1 hδ bS bS
      rw [greenDiff_diag hOH hO hy] at e1
      rw [greenDiff_diag hVH hV hyV] at e2
      have e3 : rd δ hδ S C y = rcov (H \ C) δ y y - rcov (H \ S) δ y y := by
        rw [rd, covJ_eq hδ _ hi hi, covJ_eq hδ _ hi hi, rcov, rcov, ← sub_div]; congr 1; ring
      rw [e3, e1, e2]; ring
    have hl : ∀ c, 0 < c → c * cr φ' y ≤ cr φ y → rd δ hδ S C y ≤ -Real.log c := by
      intro c hc0 h
      have := Real.log_le_log (by positivity) h
      rw [Real.log_mul hc0.ne' hc'.ne'] at this
      rw [hr]; linarith
    unfold part errF
    refine add_le_add ?_ ?_
    · by_cases h : (1 - (1 - Real.exp (-η ^ 2))) * cr φ' y ≤ cr φ y
      · have hm : y ∈ {y | Fr (2 * δ) C y ∧ rd δ hδ S C y ≤ η ^ 2} := ⟨hF, by
          have := hl _ (by rw [sub_sub_cancel]; exact Real.exp_pos _) h
          rwa [sub_sub_cancel, Real.log_exp, neg_neg] at this⟩
        rw [indicator_of_mem hm]
        exact indicator_le_self _ _ _
      · rw [indicator_of_notMem fun k => h k.2]; exact zero_le
    · by_cases h : 1 / 48 * cr φ' y ≤ cr φ y
      · have hm : y ∈ {y | Fr (2 * δ) C y ∧ rd δ hδ S C y ≤ Real.log 48} := ⟨hF, by
          have := hl _ (by norm_num) h
          rwa [one_div, Real.log_inv, neg_neg] at this⟩
        rw [indicator_of_mem hm, ← ENNReal.ofReal_mul (sq_nonneg _), ← div_eq_mul_inv]
        exact indicator_le_self _ _ _
      · rw [indicator_of_notMem fun k => h k.2]; exact zero_le
  refine le_liminf_of_le (by isBoundedDefault) ?_
  exact (dn_lim.eventually hev).mono fun n hn => hn (dn_pos n)

end CriticalFK.P1187
