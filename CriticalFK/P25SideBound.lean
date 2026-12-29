import CriticalFK.P25Side

/-! P25: the averaged error on one side is small. -/
noncomputable section
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H greenH zeroGFFTestCov)
open LQGMetric (DistOn TestOn IsZeroBoundaryGFF measurable_distOn_apply)
open InteractingSLE InteractingSLE.GFF InteractingSLE.Sec6 InteractingSLE.LocalSets
namespace CriticalFK.P25
open Disc
universe u
variable {Ω : Type u} {𝒢 𝒥 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {h gA gC : Ω → DistOn upperHalfPlaneOpens} {A C : Ω → Set ℂ}
  {vA vC : Ω → ℂ → ℝ}

/-- The error with all sizes of bumps. -/
def errL (η T : ℝ) (S C : Set ℂ) (gA gC : DistOn upperHalfPlaneOpens) (y : ℂ) : ℝ≥0∞ :=
  liminf (fun n => err (dn n) (dn_pos n) η T S C gA gC y) atTop

/-- The size of the error. -/
def kap (η T : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (4 * η) + ENNReal.ofReal (4 * Real.exp (Real.log 48 / 2)) * ENNReal.ofReal T⁻¹

theorem side_one (hh : Measurable h) (hA : LSet 𝒢 P h A gA vA) (hC : LSet 𝒥 P h C gC vC)
    (hJ : 𝒢 ≤ 𝒥) {η : ℝ} (hη : 0 < η) (T : ℝ) {δ : ℝ} (hδ : 0 < δ) {w : Ω → ℝ≥0∞}
    (hw : Measurable[𝒢] w) (y : ℂ) :
    ∫⁻ ω, w ω * err δ hδ η T (A ω) (C ω) (gA ω) (gC ω) y ∂P ≤ kap η T * ∫⁻ ω, w ω ∂P := by
  have cA := condGauss_bump hA.le hA.meas hA.rel hA.gm hA.cond hδ y
  have cC := condGauss_bump hC.le hC.meas hC.rel hC.gm hC.cond hδ y
  have hX : Measurable fun ω => h ω (bumpTestH δ hδ y) / (δ ^ 2 * bumpMass) :=
    ((measurable_distOn_apply _).comp hh).div_const _
  have hAJ : Measurable[𝒥, hittingSigma] A := hA.meas.mono hJ le_rfl
  have hE : ∀ c, MeasurableSet[𝒥]
      {ω | Fr (2 * δ) (C ω) y ∧ rd δ hδ (A ω) (C ω) y ≤ c} := fun c =>
    (@measurable_prodMk_right Ω ℂ 𝒥 _ y) (@measurableSet_E Ω 𝒥 A C hAJ hA.rel hC.meas hC.rel δ hδ c)
  have r : ∀ c, ∀ ω ∈ {ω | Fr (2 * δ) (C ω) y ∧ rd δ hδ (A ω) (C ω) y ≤ c},
      covJ δ hδ (A ω) y y / (δ ^ 2 * bumpMass) ^ 2 - covJ δ hδ (C ω) y y / (δ ^ 2 * bumpMass) ^ 2
        ≤ c := fun c ω hω => by rw [← sub_div]; exact hω.2
  have b1 := w_abs hX cA cC hJ hw (hE (η ^ 2)) hη (r _)
  have b2 := w_sq hX cA cC hJ hw (hE (Real.log 48)) (r _)
  have hwm : Measurable w := hw.mono hA.le le_rfl
  have hM : Measurable fun ω => gC ω (bumpTestH δ hδ y) / (δ ^ 2 * bumpMass) -
      gA ω (bumpTestH δ hδ y) / (δ ^ 2 * bumpMass) :=
    (cC.meanM.mono hC.le le_rfl).sub (cA.meanM.mono hA.le le_rfl)
  have m1 : Measurable fun ω => w ω * {ω | Fr (2 * δ) (C ω) y ∧ rd δ hδ (A ω) (C ω) y ≤ η ^ 2}.indicator
      (fun ω => ENNReal.ofReal |gC ω (bumpTestH δ hδ y) / (δ ^ 2 * bumpMass) -
      gA ω (bumpTestH δ hδ y) / (δ ^ 2 * bumpMass)|) ω :=
    hwm.mul ((ENNReal.measurable_ofReal.comp (measurable_norm.comp hM)).indicator (hC.le _ (hE _)))
  calc _ = ∫⁻ ω, (w ω * {ω | Fr (2 * δ) (C ω) y ∧ rd δ hδ (A ω) (C ω) y ≤ η ^ 2}.indicator
        (fun ω => ENNReal.ofReal |gC ω (bumpTestH δ hδ y) / (δ ^ 2 * bumpMass) -
          gA ω (bumpTestH δ hδ y) / (δ ^ 2 * bumpMass)|) ω +
        w ω * {ω | Fr (2 * δ) (C ω) y ∧ rd δ hδ (A ω) (C ω) y ≤ Real.log 48}.indicator
        (fun ω => ENNReal.ofReal ((gC ω (bumpTestH δ hδ y) / (δ ^ 2 * bumpMass) -
          gA ω (bumpTestH δ hδ y) / (δ ^ 2 * bumpMass)) ^ 2)) ω * ENNReal.ofReal T⁻¹) ∂P := by
        refine lintegral_congr fun ω => ?_
        rw [err, mul_add, ← mul_assoc]; rfl
    _ ≤ _ := by
        rw [lintegral_add_left m1, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, kap, add_mul]
        refine add_le_add b1 ?_
        rw [mul_right_comm]
        exact mul_le_mul_left b2 _

omit [IsProbabilityMeasure P] in
theorem fub [SFinite P] {w : Ω × ℂ → ℝ≥0∞} {e : ℕ → Ω × ℂ → ℝ≥0∞} (hw : Measurable w)
    (he : ∀ n, Measurable (e n)) {k : ℝ≥0∞} (hk : k ≠ ⊤)
    (h1 : ∀ n y, ∫⁻ ω, w (ω, y) * e n (ω, y) ∂P ≤ k * ∫⁻ ω, w (ω, y) ∂P) :
    ∫⁻ ω, (∫⁻ y, w (ω, y) * liminf (fun n => e n (ω, y)) atTop) ∂P ≤
      k * ∫⁻ ω, (∫⁻ y, w (ω, y)) ∂P := by
  have mF : ∀ n, Measurable fun p => w p * e n p := fun n => hw.mul (he n)
  have hn : ∀ n, ∫⁻ ω, (∫⁻ y, w (ω, y) * e n (ω, y)) ∂P ≤ k * ∫⁻ ω, (∫⁻ y, w (ω, y)) ∂P := fun n => by
    rw [lintegral_lintegral_swap (f := fun ω y => w (ω, y) * e n (ω, y)) (mF n).aemeasurable,
      lintegral_lintegral_swap (f := fun ω y => w (ω, y)) hw.aemeasurable,
      ← lintegral_const_mul' _ _ hk]
    exact lintegral_mono fun y => h1 n y
  calc _ ≤ ∫⁻ ω, liminf (fun n => ∫⁻ y, w (ω, y) * e n (ω, y)) atTop ∂P := by
        refine lintegral_mono fun ω => (lintegral_mono fun y => mul_liminf_le _ _).trans ?_
        exact lintegral_liminf_le fun n => (mF n).comp measurable_prodMk_left
    _ ≤ liminf (fun n => ∫⁻ ω, (∫⁻ y, w (ω, y) * e n (ω, y)) ∂P) atTop :=
        lintegral_liminf_le fun n => (mF n).lintegral_prod_right'
    _ ≤ _ := liminf_le_of_le (by isBoundedDefault) fun b hb => by
        obtain ⟨n, hn'⟩ := hb.exists
        exact hn'.trans (hn n)

theorem side_bound (hh : Measurable h) (hA : LSet 𝒢 P h A gA vA) (hC : LSet 𝒥 P h C gC vC)
    (hJ : 𝒢 ≤ 𝒥) {η : ℝ} (hη : 0 < η) (T : ℝ) {ρ : ℝ} (hρ : ρ < 1) (z : ℂ) :
    ∫⁻ ω, (∫⁻ y, W ρ (A ω) z y * errL η T (A ω) (C ω) (gA ω) (gC ω) y) ∂P ≤
      kap η T * mass (ball 0 ρ) := by
  have mA : Measurable[mΩ, hittingSigma] A := hA.meas.mono hA.le le_rfl
  have mC : Measurable[mΩ, hittingSigma] C := hC.meas.mono hC.le le_rfl
  have mgA : Measurable gA := hA.gm.mono hA.le le_rfl
  have mgC : Measurable gC := hC.gm.mono hC.le le_rfl
  have mW : Measurable fun p : Ω × ℂ => W ρ (A p.1) z p.2 := measurable_W mA hA.rel ρ z
  have hk : kap η T ≠ ⊤ := by
    unfold kap
    exact ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  have h1 := fub (P := P) (w := fun p : Ω × ℂ => W ρ (A p.1) z p.2)
    (e := fun n p => err (dn n) (dn_pos n) η T (A p.1) (C p.1) (gA p.1) (gC p.1) p.2) mW
    (fun n => measurable_err mA hA.rel mC hC.rel mgA mgC (dn_pos n) η T) hk fun n y =>
      side_one hh hA hC hJ hη T (dn_pos n)
        ((@measurable_W Ω 𝒢 A hA.meas hA.rel ρ z).comp (@measurable_prodMk_right Ω ℂ 𝒢 _ y)) y
  refine h1.trans (mul_le_mul_right ?_ _)
  calc _ ≤ ∫⁻ _, mass (ball 0 ρ) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [hA.cells] with ω hω
        exact lintegral_W (hA.rel ω).2 hω hρ
    _ = _ := by simp

/-- Below, at one sample point: the error contains the error of `P25CellCmp`. -/
theorem part_le {S C : Set ℂ} (hS : IsOpen (H \ S)) (hC : IsOpen (H \ C)) (hSC : S ⊆ C) {z : ℂ}
    {φ f φ' f' : ℂ → ℂ} (hO : Cell (connectedComponentIn (H \ C) z) z φ f)
    (hV : Cell (connectedComponentIn (H \ S) z) z φ' f')
    {gA gC : DistOn upperHalfPlaneOpens} {vA vC : ℂ → ℝ}
    (hvA : InnerProductSpace.HarmonicOnNhd vA (H \ S))
    (hTA : ∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ H \ S → gA φ = ∫ x, vA x * φ x)
    (hvC : InnerProductSpace.HarmonicOnNhd vC (H \ C))
    (hTC : ∀ φ : TestOn upperHalfPlaneOpens, tsupport φ ⊆ H \ C → gC φ = ∫ x, vC x * φ x)
    {η T : ℝ} (y : ℂ) :
    part (connectedComponentIn (H \ C) z) φ φ' (1 / 48) (1 - Real.exp (-η ^ 2)) T
      (fun y => vC y - vA y) y ≤ errL η T S C gA gC y := by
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
        (fun y => vC y - vA y) y ≤ err δ hδ η T S C gA gC y := by
    filter_upwards [eventually_Fr hC hyC] with δ hF hδ
    have hFS : Fr (2 * δ) S y := ⟨hF.1, hF.2.mono_left hSC⟩
    have hi : δ < y.im := by have := hF.1; linarith
    have pC := pt_eq hC hvC hTC hδ hF
    have pA := pt_eq hS hvA hTA hδ hFS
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
    unfold part err
    refine add_le_add ?_ ?_
    · by_cases h : (1 - (1 - Real.exp (-η ^ 2))) * cr φ' y ≤ cr φ y
      · have hm : y ∈ {y | Fr (2 * δ) C y ∧ rd δ hδ S C y ≤ η ^ 2} := ⟨hF, by
          have := hl _ (by rw [sub_sub_cancel]; exact Real.exp_pos _) h
          rwa [sub_sub_cancel, Real.log_exp, neg_neg] at this⟩
        rw [indicator_of_mem hm, pC, pA]
        exact indicator_le_self _ _ _
      · rw [indicator_of_notMem fun k => h k.2]; exact zero_le
    · by_cases h : 1 / 48 * cr φ' y ≤ cr φ y
      · have hm : y ∈ {y | Fr (2 * δ) C y ∧ rd δ hδ S C y ≤ Real.log 48} := ⟨hF, by
          have := hl _ (by norm_num) h
          rwa [one_div, Real.log_inv, neg_neg] at this⟩
        rw [indicator_of_mem hm, pC, pA, ← ENNReal.ofReal_mul (sq_nonneg _), ← div_eq_mul_inv]
        exact indicator_le_self _ _ _
      · rw [indicator_of_notMem fun k => h k.2]; exact zero_le
  refine le_liminf_of_le (by isBoundedDefault) ?_
  exact (dn_lim.eventually hev).mono fun n hn => hn (dn_pos n)

end CriticalFK.P25
