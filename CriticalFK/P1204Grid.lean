import CriticalFK.P200Removal
import CriticalFK.P202Measurable
import CriticalFK.P1143Green

/-! P1204: the part of a test which keeps off a closed set, at the mesh `2^(-n)`. Grid pieces whose
ball meets the set are removed. The remaining tests converge in every sense which is needed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P1204
open S10 P200

theorem hat_nonneg (x : ℝ) : 0 ≤ hat x :=
  sub_nonneg.2 (Real.smoothTransition.monotone (by linarith))

theorem tile_nonneg (u : ℂ) : 0 ≤ tile u := mul_nonneg (hat_nonneg _) (hat_nonneg _)

def mesh (n : ℕ) : ℝ := (2 : ℝ) ^ (-(n : ℤ))

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_lim : Tendsto mesh atTop (𝓝 0) := by
  have := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine this.congr fun n => ?_
  rw [mesh, zpow_neg, zpow_natCast, one_div, inv_pow]

variable {U : Window} (φ : Test U)

theorem exists_size (n : ℕ) : ∃ N : ℕ, ∀ z ∈ tsupport (φ : ℂ → ℝ),
    |z.re / (mesh n / 4)| ≤ N ∧ |z.im / (mesh n / 4)| ≤ N := by
  have hη : 0 < mesh n / 4 := by linarith [mesh_pos n]
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_ge (R / (mesh n / 4))
  refine ⟨N, fun z hz => ⟨?_, ?_⟩⟩ <;> rw [abs_div, abs_of_pos hη]
  · exact (div_le_div_of_nonneg_right ((Complex.abs_re_le_norm z).trans (hR z hz)) hη.le).trans hN
  · exact (div_le_div_of_nonneg_right ((Complex.abs_im_le_norm z).trans (hR z hz)) hη.le).trans hN

def size (n : ℕ) : ℕ := (exists_size φ n).choose

def ctr (n : ℕ) (i : ℕ × ℕ) : ℂ := node (mesh n / 4) (size φ n) i

def pc (n : ℕ) (i : ℕ × ℕ) : Test U := piece φ (mesh n) (ctr φ n i)

theorem pc_apply (n : ℕ) (i : ℕ × ℕ) (z : ℂ) :
    pc φ n i z = φ z * tile ((z - ctr φ n i) / (mesh n : ℂ)) := rfl

/-- The pieces near the support of the test. -/
def idx (n : ℕ) : Finset (ℕ × ℕ) := (nodes (size φ n)).filter fun i =>
  (Metric.closedBall (ctr φ n i) (mesh n / 2) ∩ tsupport (φ : ℂ → ℝ)).Nonempty

theorem tile_near {n : ℕ} {i : ℕ × ℕ} {z : ℂ} (h : tile ((z - ctr φ n i) / (mesh n : ℂ)) ≠ 0) :
    z ∈ Metric.closedBall (ctr φ n i) (mesh n / 2) := by
  have h := tile_support h
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (mesh_pos n).le, div_le_iff₀ (mesh_pos n)] at h
  rw [mem_closedBall_iff_norm]
  linarith

theorem sum_idx (n : ℕ) {z : ℂ} (hz : z ∈ tsupport (φ : ℂ → ℝ)) :
    ∑ i ∈ idx φ n, tile ((z - ctr φ n i) / (mesh n : ℂ)) = 1 := by
  have h := (exists_size φ n).choose_spec z hz
  rw [← sum_tile (η := mesh n / 4) (δ := mesh n) (by linarith [mesh_pos n]) (by ring) h.1 h.2]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hn => ?_
  by_contra hne
  exact hn (Finset.mem_filter.2 ⟨hi, z, tile_near φ hne, hz⟩)

/-- The pieces which come near a set. -/
def bad (n : ℕ) (A : Set ℂ) : Finset (ℕ × ℕ) := (idx φ n).filter fun i =>
  (Metric.closedBall (ctr φ n i) (mesh n / 2) ∩ A).Nonempty

/-- What is left of the test when the pieces in `S` are removed. -/
def good (n : ℕ) (S : Finset (ℕ × ℕ)) : Test U := ∑ i ∈ idx φ n \ S, pc φ n i

theorem sum_pc (n : ℕ) : ∑ i ∈ idx φ n, pc φ n i = φ := by
  refine DFunLike.ext _ _ fun z => ?_
  rw [sum_test_apply]
  simp only [pc_apply]
  rw [← Finset.mul_sum]
  by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
  · rw [sum_idx φ n hz, mul_one]
  · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]

theorem bad_add_good (n : ℕ) (A : Set ℂ) :
    ∑ i ∈ bad φ n A, pc φ n i + good φ n (bad φ n A) = φ := by
  rw [good, add_comm, Finset.sum_sdiff (show bad φ n A ⊆ idx φ n from Finset.filter_subset _ _), sum_pc]

theorem tsupport_sum (s : Finset (ℕ × ℕ)) (T : ℕ × ℕ → Test U) :
    tsupport (∑ i ∈ s, T i : Test U) ⊆ ⋃ i ∈ s, tsupport (T i) := by
  refine closure_minimal (fun z hz => ?_)
    (s.finite_toSet.isClosed_biUnion fun i _ => isClosed_closure)
  have hz' : (∑ i ∈ s, T i : Test U) z ≠ 0 := hz
  rw [sum_test_apply] at hz'
  obtain ⟨i, hi, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hz'
  exact mem_iUnion₂.2 ⟨i, hi, subset_tsupport _ h⟩

theorem good_off (n : ℕ) (A : Set ℂ) :
    Disjoint (tsupport (good φ n (bad φ n A))) A := by
  refine disjoint_left.2 fun z hz hA => ?_
  obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (tsupport_sum _ _ hz)
  obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hi
  exact h2 (Finset.mem_filter.2 ⟨h1, z, piece_near φ _ (mesh_pos n) h, hA⟩)

/-- The removed part. -/
theorem diff_eq (n : ℕ) (A : Set ℂ) (z : ℂ) : φ z - good φ n (bad φ n A) z =
    φ z * ∑ i ∈ bad φ n A, tile ((z - ctr φ n i) / (mesh n : ℂ)) := by
  have h := congrArg (fun ψ : Test U => ψ z) (bad_add_good φ n A)
  have e : (∑ i ∈ bad φ n A, pc φ n i : Test U) z + good φ n (bad φ n A) z = φ z := h
  rw [sum_test_apply] at e
  simp only [pc_apply] at e
  rw [← Finset.mul_sum] at e
  linarith

theorem abs_diff_le (n : ℕ) (A : Set ℂ) (z : ℂ) :
    |φ z - good φ n (bad φ n A) z| ≤ |φ z| := by
  rw [diff_eq, abs_mul]
  by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
  · refine mul_le_of_le_one_right (abs_nonneg _) ?_
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => tile_nonneg _), ← sum_idx φ n hz]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => tile_nonneg _
  · rw [image_eq_zero_of_notMem_tsupport hz]; simp

/-- Off the closed set nothing is removed in the end. -/
theorem diff_zero {A : Set ℂ} (hA : IsClosed A) {z : ℂ} (hz : z ∉ A) :
    ∀ᶠ n in atTop, φ z - good φ n (bad φ n A) z = 0 := by
  obtain ⟨r, hr, hrA⟩ := Metric.isOpen_iff.1 hA.isOpen_compl z hz
  filter_upwards [mesh_lim.eventually_lt_const hr] with n hn
  rw [diff_eq, Finset.sum_eq_zero, mul_zero]
  intro i hi
  by_contra hne
  obtain ⟨w, hw, hwA⟩ := (Finset.mem_filter.1 hi).2
  have h1 := Metric.mem_closedBall.1 (tile_near φ hne)
  have h2 := Metric.mem_closedBall.1 hw
  have h3 := dist_triangle_right w z (ctr φ n i)
  exact hrA (Metric.mem_ball.2 (by linarith)) hwA

variable {A : Set ℂ}

theorem ae_diff (hA : IsClosed A) (h0 : volume (A ∩ points U) = 0) :
    ∀ᵐ z, ∀ᶠ n in atTop, φ z - good φ n (bad φ n A) z = 0 := by
  have h1 : ∀ᵐ z, z ∉ A ∩ points U := measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [h1] with z hz
  by_cases hzA : z ∈ A
  · have h2 : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz ⟨hzA, φ.tsupport_subset h⟩
    exact Eventually.of_forall fun n => by rw [diff_eq, h2, zero_mul]
  · exact diff_zero φ hA hzA

/-- The means converge. -/
theorem lim_mean (hA : IsClosed A) (h0 : volume (A ∩ points U) = 0) {m : ℂ → ℝ}
    (hm : Measurable m) {B : ℝ} (hB : ∀ z, |m z| ≤ B) :
    Tendsto (fun n => ∫ z, m z * good φ n (bad φ n A) z) atTop (𝓝 (∫ z, m z * φ z)) := by
  refine tendsto_integral_of_dominated_convergence (fun z => B * (2 * |φ z|))
    (fun n => (hm.mul (good φ n _).continuous.measurable).aestronglyMeasurable)
    (((P201.test_int φ).abs.const_mul 2).const_mul B) (fun n => ae_of_all _ fun z => ?_) ?_
  · rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hB z) ?_ (abs_nonneg _) ((abs_nonneg _).trans (hB z))
    have h1 := abs_le.1 (abs_diff_le φ n A z)
    have h2 := abs_le.1 (le_refl |φ z|)
    exact abs_le.2 ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
  · filter_upwards [ae_diff φ hA h0] with z hz
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hz] with n hn
    rw [sub_eq_zero.1 hn]

theorem lim_sq (hA : IsClosed A) (h0 : volume (A ∩ points U) = 0) :
    Tendsto (fun n => ∫ z, (good φ n (bad φ n A) - φ) z ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∫ z, (good φ n (bad φ n A) - φ) z ^ 2) atTop (𝓝 (∫ _z : ℂ, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun z => φ z ^ 2)
      (fun n => ((good φ n _ - φ).continuous.pow 2).aestronglyMeasurable)
      (P201.sq_int φ.continuous φ.hasCompactSupport) (fun n => ae_of_all _ fun z => ?_) ?_
    · show ‖(good φ n (bad φ n A) z - φ z) ^ 2‖ ≤ _
      rw [Real.norm_eq_abs, abs_pow, abs_sub_comm]
      exact (pow_le_pow_left₀ (abs_nonneg _) (abs_diff_le φ n A z) 2).trans_eq (sq_abs _)
    · filter_upwards [ae_diff φ hA h0] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hz] with n hn
      show (0 : ℝ) = (good φ n (bad φ n A) z - φ z) ^ 2
      rw [sub_eq_zero.1 hn]; ring
  simpa using h

/-- The variances converge, on every open subset of an admissible window. -/
theorem lim_var (hU : LQGMetric.ZBAdmissible U) (hA : IsClosed A) (h0 : volume (A ∩ points U) = 0)
    {W : Window} (hW : W ≤ U) :
    Tendsto (fun n => P201.gv (W : Set ℂ) (good φ n (bad φ n A))) atTop
      (𝓝 (P201.gv (W : Set ℂ) φ)) := by
  obtain ⟨C, hC, hP⟩ := P1143.gv_le_l2 hU φ.hasCompactSupport.isCompact
  have h1 := (lim_sq φ hA h0).const_mul C
  rw [mul_zero] at h1
  have h2 : Tendsto (fun n => P201.gv (W : Set ℂ) (good φ n (bad φ n A) - φ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => P201.Adm.gv_nonneg hU hW _) (fun n => ?_) h1
    refine (hP W hW _ fun z hz => ?_).trans (mul_le_mul_of_nonneg_left
      (setIntegral_le_integral (P201.sq_int (good φ n _ - φ).continuous
        (good φ n _ - φ).hasCompactSupport) (ae_of_all _ fun _ => sq_nonneg _)) hC.le)
    show good φ n (bad φ n A) z - φ z = 0
    have h3 := diff_eq φ n A z
    rw [image_eq_zero_of_notMem_tsupport hz, zero_mul] at h3
    rw [image_eq_zero_of_notMem_tsupport hz]
    linarith
  refine (P1143.gv_tendsto hU hW φ h2).congr fun n => ?_
  rw [sub_add_cancel]

/-- The removed cells are few. -/
theorem card_bad {n : ℕ} {r : ℝ} (hr : mesh n ≤ r) :
    ENNReal.ofReal ((bad φ n A).card * (mesh n / 4) ^ 2) ≤
      volume {z : ℂ | ∃ w ∈ A ∩ Metric.cthickening r (tsupport (φ : ℂ → ℝ)), dist z w < mesh n} := by
  have hη : 0 < mesh n / 4 := by linarith [mesh_pos n]
  have hm : volume (⋃ i ∈ bad φ n A, cellBox (mesh n / 4) (size φ n) i) =
      ENNReal.ofReal ((bad φ n A).card * (mesh n / 4) ^ 2) := by
    rw [measure_biUnion_finset (fun i _ j _ hij => disjoint_cellBox hη _ hij)
      fun i _ => measurableSet_cellBox _ _ i]
    simp only [volume_cellBox, Finset.sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_mul hη.le, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast, sq]
  rw [← hm]
  refine measure_mono (iUnion₂_subset fun i hi z hz => ?_)
  obtain ⟨h1, w, hw, hwA⟩ := Finset.mem_filter.1 hi
  obtain ⟨-, u, hu, huφ⟩ := Finset.mem_filter.1 h1
  have a1 := Metric.mem_closedBall.1 hw
  have a2 := Metric.mem_closedBall.1 hu
  have a3 : dist z (ctr φ n i) < 2 * (mesh n / 4) := cellBox_near hz
  refine ⟨w, ⟨hwA, Metric.mem_cthickening_of_dist_le w u r _ huφ ?_⟩, ?_⟩
  · linarith [dist_triangle_right w u (ctr φ n i)]
  · linarith [dist_triangle_right z w (ctr φ n i)]

/-- **The field converges**: few removed pieces, and a regular field is small on each of them. -/
theorem lim_field (hS : SmallCarpet U A) {h : Fld U} (hh : NegativeRegularity h) :
    Tendsto (fun n => h (good φ n (bad φ n A))) atTop (𝓝 (h φ)) := by
  have hK : IsCompact (tsupport (φ : ℂ → ℝ)) := φ.hasCompactSupport.isCompact
  obtain ⟨r, hr, hrU⟩ := hK.exists_cthickening_subset_open U.isOpen φ.tsupport_subset
  obtain ⟨C, d, hC, hd, N₀, hvol⟩ := hS _ hK.cthickening hrU
  obtain ⟨ε, hε, hεd⟩ := exists_rat_btwn hd
  obtain ⟨C₁, hC₁, h₁⟩ := hh _ hK.cthickening hrU ε (by exact_mod_cast hε)
  obtain ⟨B, hB, hb⟩ := exists_zoomed_bound φ.contDiff φ.hasCompactSupport
  have hlim : Tendsto (fun n : ℕ => 16 * C * B * C₁ * (Real.rpow 2 (-(d - ε))) ^ n)
      atTop (𝓝 0) := by
    have hq := tendsto_pow_atTop_nhds_zero_of_lt_one (r := Real.rpow 2 (-(d - ε)))
      (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    simpa using hq.const_mul (16 * C * B * C₁)
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [eventually_ge_atTop N₀, mesh_lim.eventually_le_const (by positivity : 0 < r / 2),
    mesh_lim.eventually_le_const one_pos] with n hn hnr hn1
  have hδ := mesh_pos n
  have e : h φ - h (good φ n (bad φ n A)) = ∑ i ∈ bad φ n A, h (pc φ n i) := by
    rw [← map_sum]
    have h3 := congrArg h (bad_add_good φ n A)
    rw [map_add] at h3
    linarith
  rw [dist_comm, Real.dist_eq, e]
  have h2 : |∑ i ∈ bad φ n A, h (pc φ n i)| ≤
      (bad φ n A).card * (B * (C₁ * Real.rpow (mesh n) (2 - (ε : ℝ)))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
    obtain ⟨-, u, hu, huφ⟩ := Finset.mem_filter.1 (Finset.mem_filter.1 hi).1
    have a2 := Metric.mem_closedBall'.1 hu
    obtain ⟨ψ, hψ, he⟩ := piece_scaled φ (ctr φ n i) hB hδ hn1 hb
    show |h (piece φ (mesh n) (ctr φ n i))| ≤ _
    rw [he, map_smul, smul_eq_mul, abs_mul, abs_of_pos hB]
    refine mul_le_mul_of_nonneg_left (h₁ ψ hψ _
      (Metric.mem_cthickening_of_dist_le _ u r _ huφ (by linarith)) _ hδ hn1 ?_) hB.le
    intro y hy
    refine hrU (Metric.mem_cthickening_of_dist_le y u r _ huφ ?_)
    linarith [dist_triangle y (ctr φ n i) u, Metric.mem_closedBall.1 hy]
  refine h2.trans (power_count hB.le hC₁.le rfl ?_)
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hC.le (Real.rpow_nonneg (by norm_num) _))).1
      ((card_bad φ (by linarith)).trans (hvol n hn))

end CriticalFK.P1204
