import CriticalFK.P200Bumps
import IGBlueprint.Lib.N79_1PosFrmBox

/-! U6.1c, removal: one scale of the grid decomposition of a test. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal

namespace CriticalFK.P200
open CriticalFK.S10

/-- Grid point with side length `η`, shifted by `N`. -/
def node (η : ℝ) (N : ℕ) (i : ℕ × ℕ) : ℂ := ⟨η * ((i.1 : ℝ) - N), η * ((i.2 : ℝ) - N)⟩

def nodes (N : ℕ) : Finset (ℕ × ℕ) := Finset.range (2 * N + 1) ×ˢ Finset.range (2 * N + 1)

theorem tile_node {η δ : ℝ} (hη : 0 < η) (hδ : δ = 4 * η) (N : ℕ) (i : ℕ × ℕ) (z : ℂ) :
    tile ((z - node η N i) / (δ : ℂ)) =
      hat (z.re / η - ((i.1 : ℝ) - N)) * hat (z.im / η - ((i.2 : ℝ) - N)) := by
  unfold tile
  rw [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.sub_re, Complex.sub_im]
  simp only [node, hδ]
  congr 2 <;> field_simp

theorem sum_tile {η δ : ℝ} (hη : 0 < η) (hδ : δ = 4 * η) {N : ℕ} {z : ℂ}
    (h1 : |z.re / η| ≤ N) (h2 : |z.im / η| ≤ N) :
    ∑ i ∈ nodes N, tile ((z - node η N i) / (δ : ℂ)) = 1 := by
  simp only [tile_node hη hδ]
  rw [nodes, Finset.sum_product]
  simp only [← Finset.mul_sum, sum_hat h2, mul_one, sum_hat h1]

theorem asTest_of {U : Window} {f : ℂ → ℝ} (T : Test U) (hT : ∀ z, T z = f z) :
    asTest U f = T := by
  have h : ∀ z, asTest U f z = f z :=
    Classical.epsilon_spec (p := fun φ : Test U => ∀ z, φ z = f z) ⟨T, hT⟩
  exact DFunLike.ext _ _ fun z => (h z).trans (hT z).symm

theorem sum_test_apply {U : Window} {ι : Type} (s : Finset ι) (T : ι → Test U) (z : ℂ) :
    (∑ i ∈ s, T i) z = ∑ i ∈ s, T i z := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    rfl

section OneScale
variable {U : Window} (φ : Test U) (δ : ℝ) (c : ℂ)

theorem piece_tsupport :
    tsupport (fun z => φ z * tile ((z - c) / (δ : ℂ))) ⊆ tsupport (φ : ℂ → ℝ) :=
  tsupport_mul_subset_left

/-- The part of a test near the grid point `c`. -/
def piece : Test U :=
  ⟨fun z => φ z * tile ((z - c) / (δ : ℂ)),
    φ.contDiff.mul (contDiff_tile.comp ((contDiff_id.sub contDiff_const).div_const _)),
    φ.hasCompactSupport.of_isClosed_subset isClosed_closure (piece_tsupport φ δ c),
    (piece_tsupport φ δ c).trans φ.tsupport_subset⟩

theorem piece_apply (z : ℂ) : piece φ δ c z = φ z * tile ((z - c) / (δ : ℂ)) := rfl

theorem piece_near {δ : ℝ} (hδ : 0 < δ) :
    tsupport (piece φ δ c) ⊆ Metric.closedBall c (δ / 2) := by
  refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
  have h := tile_support (right_ne_zero_of_mul (Function.mem_support.1 hz))
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hδ.le, div_le_iff₀ hδ] at h
  rw [mem_closedBall_iff_norm]
  linarith

/-- The piece is a multiple of a normalized test at the scale `δ`. -/
theorem piece_scaled {B δ : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hb : ∀ (c : ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ k ≤ 3, ∀ z,
      ‖iteratedFDeriv ℝ k (zoomed φ c δ) z‖ ≤ B) :
    ∃ ψ : PlaneTest, NormalizedTest ψ ∧ piece φ δ c = B • scaledTest U ψ c δ := by
  have hsub : tsupport (B⁻¹ • zoomed φ c δ) ⊆ Metric.closedBall 0 (1 / 2) := by
    refine closure_minimal (fun u hu => ?_) Metric.isClosed_closedBall
    have h1 : zoomed φ c δ u ≠ 0 := right_ne_zero_of_mul (Function.mem_support.1 hu)
    simpa using tile_support (right_ne_zero_of_mul h1)
  have hz := contDiff_zoomed φ.contDiff c δ
  let ψ : PlaneTest := ⟨B⁻¹ • zoomed φ c δ, contDiff_const.smul hz,
    (isCompact_closedBall (0 : ℂ) (1 / 2)).of_isClosed_subset isClosed_closure hsub,
    subset_univ _⟩
  have hd (k : ℕ) (hk : k ≤ 3) (z : ℂ) : ‖iteratedFDeriv ℝ k (fun w => ψ w) z‖ ≤ 1 := by
    show ‖iteratedFDeriv ℝ k (B⁻¹ • zoomed φ c δ) z‖ ≤ 1
    rw [iteratedFDeriv_const_smul_apply (hz.contDiffAt.of_le (by exact_mod_cast le_top)),
      norm_smul, norm_inv, Real.norm_of_nonneg hB.le, inv_mul_le_iff₀ hB, mul_one]
    exact hb c δ hδ hδ1 k hk z
  refine ⟨ψ, ⟨hsub.trans (Metric.closedBall_subset_closedBall (by norm_num)), fun z =>
    ⟨by simpa [Real.norm_eq_abs] using hd 0 (by norm_num) z,
      fun k hk => hd k (by have := Finset.mem_range.1 hk; omega) z⟩⟩, ?_⟩
  have hs : scaledTest U ψ c δ = B⁻¹ • piece φ δ c := by
    refine asTest_of _ fun w => ?_
    show B⁻¹ * (φ w * tile ((w - c) / (δ : ℂ))) =
      B⁻¹ * (φ (c + (δ : ℂ) * ((w - c) / (δ : ℂ))) * tile ((w - c) / (δ : ℂ)))
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hδ.ne'), add_sub_cancel]
  rw [hs, smul_smul, mul_inv_cancel₀ hB.ne', one_smul]

end OneScale

/-- Half-open grid cells. -/
def cellBox (η : ℝ) (N : ℕ) (i : ℕ × ℕ) : Set ℂ :=
  Ico (node η N i).re ((node η N i).re + η) ×ℂ Ico (node η N i).im ((node η N i).im + η)

theorem measurableSet_cellBox (η : ℝ) (N : ℕ) (i : ℕ × ℕ) : MeasurableSet (cellBox η N i) :=
  (Complex.measurable_re measurableSet_Ico).inter (Complex.measurable_im measurableSet_Ico)

theorem volume_cellBox (η : ℝ) (N : ℕ) (i : ℕ × ℕ) :
    volume (cellBox η N i) = ENNReal.ofReal η * ENNReal.ofReal η := by
  unfold cellBox
  rw [IGBlueprint.Lib.N79_1Pos.Frm.vol_box, Real.volume_Ico, Real.volume_Ico]
  simp

theorem grid_index {η x : ℝ} (hη : 0 < η) {N a b : ℕ}
    (ha : x ∈ Ico (η * ((a : ℝ) - N)) (η * ((a : ℝ) - N) + η))
    (hb : x ∈ Ico (η * ((b : ℝ) - N)) (η * ((b : ℝ) - N) + η)) : a = b := by
  have h1 : (a : ℝ) < b + 1 := by
    have := ha.1.trans_lt hb.2
    nlinarith
  have h2 : (b : ℝ) < a + 1 := by
    have := hb.1.trans_lt ha.2
    nlinarith
  have h1' : a < b + 1 := by exact_mod_cast h1
  have h2' : b < a + 1 := by exact_mod_cast h2
  omega

theorem disjoint_cellBox {η : ℝ} (hη : 0 < η) (N : ℕ) :
    Pairwise (Function.onFun Disjoint (cellBox η N)) := by
  intro i j hij
  refine Set.disjoint_left.2 fun z hi hj => hij ?_
  exact Prod.ext (grid_index hη hi.1 hj.1) (grid_index hη hi.2 hj.2)

theorem cellBox_near {η : ℝ} {N : ℕ} {i : ℕ × ℕ} {z : ℂ} (hz : z ∈ cellBox η N i) :
    dist z (node η N i) < 2 * η := by
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
  have h1 := hz.1
  have h2 := hz.2
  simp only [mem_preimage, mem_Ico] at h1 h2
  rw [Complex.sub_re, Complex.sub_im, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  linarith

open Classical in
/-- One scale: the difference is paid only by the cells near the exceptional set. -/
theorem one_scale {U : Window} {A : Set ℂ} {h k : Fld U} (hag : AgreeOff A h k) (φ : Test U)
    {B δ E : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hb : ∀ (c : ℂ) (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ k ≤ 3, ∀ z,
      ‖iteratedFDeriv ℝ k (zoomed φ c δ) z‖ ≤ B)
    (hE : ∀ ψ : PlaneTest, NormalizedTest ψ → ∀ z : ℂ,
      (∃ w ∈ tsupport (φ : ℂ → ℝ), dist z w ≤ δ / 2) → |(h - k) (scaledTest U ψ z δ)| ≤ E) :
    ∃ q : ℕ, |h φ - k φ| ≤ q * (B * E) ∧
      ENNReal.ofReal (q * (δ / 4) ^ 2) ≤
        volume {z : ℂ | ∃ w ∈ A ∩ tsupport (φ : ℂ → ℝ), dist z w < δ} := by
  set η : ℝ := δ / 4 with hηdef
  have hη : 0 < η := by positivity
  have hδη : δ = 4 * η := by rw [hηdef]; ring
  obtain ⟨R, hR⟩ := φ.hasCompactSupport.isCompact.isBounded.exists_norm_le
  obtain ⟨N, hN⟩ := exists_nat_ge (R / η)
  have hin (z : ℂ) (hz : z ∈ tsupport (φ : ℂ → ℝ)) (x : ℝ) (hx : |x| ≤ ‖z‖) : |x / η| ≤ N := by
    rw [abs_div, abs_of_pos hη]
    exact (div_le_div_of_nonneg_right (hx.trans (hR z hz)) hη.le).trans hN
  let T : ℕ × ℕ → Test U := fun i => piece φ δ (node η N i)
  have hsum : φ = ∑ i ∈ nodes N, T i := by
    refine DFunLike.ext _ _ fun z => ?_
    have e : (∑ i ∈ nodes N, T i) z = ∑ i ∈ nodes N, φ z * tile ((z - node η N i) / (δ : ℂ)) :=
      sum_test_apply _ _ _
    rw [e, ← Finset.mul_sum]
    by_cases hz : z ∈ tsupport (φ : ℂ → ℝ)
    · rw [sum_tile hη hδη (hin z hz _ (Complex.abs_re_le_norm z))
        (hin z hz _ (Complex.abs_im_le_norm z)), mul_one]
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
  let bad := (nodes N).filter fun i => ¬ Disjoint (tsupport (T i : ℂ → ℝ)) A
  have hw (i : ℕ × ℕ) (hi : i ∈ bad) :
      ∃ w ∈ A ∩ tsupport (φ : ℂ → ℝ), dist (node η N i) w ≤ δ / 2 := by
    obtain ⟨w, h1, h2⟩ := Set.not_disjoint_iff.1 (Finset.mem_filter.1 hi).2
    refine ⟨w, ⟨h2, piece_tsupport φ δ _ h1⟩, ?_⟩
    rw [dist_comm]
    exact piece_near φ _ hδ h1
  refine ⟨bad.card, ?_, ?_⟩
  · have e : h φ - k φ = ∑ i ∈ bad, (h - k) (T i) := by
      have e1 : h φ - k φ = (h - k) (∑ i ∈ nodes N, T i) := by rw [← hsum]; rfl
      rw [e1, map_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hd : Disjoint (tsupport (T i : ℂ → ℝ)) A
      · rw [ite_eq_right (not_not.2 hd)]
        show h (T i) - k (T i) = 0
        rw [hag (T i) hd, sub_self]
      · rw [ite_eq_left hd]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
    obtain ⟨ψ, hψ, he⟩ := piece_scaled φ (node η N i) hB hδ hδ1 hb
    obtain ⟨w, hw1, hw2⟩ := hw i hi
    show |(h - k) (piece φ δ (node η N i))| ≤ _
    rw [he, map_smul, smul_eq_mul, abs_mul, abs_of_pos hB]
    exact mul_le_mul_of_nonneg_left (hE ψ hψ _ ⟨w, hw1.2, hw2⟩) hB.le
  · have hm : volume (⋃ i ∈ bad, cellBox η N i) = ENNReal.ofReal (bad.card * η ^ 2) := by
      rw [measure_biUnion_finset (fun i _ j _ hij => disjoint_cellBox hη N hij)
        fun i _ => measurableSet_cellBox η N i]
      simp only [volume_cellBox, Finset.sum_const, nsmul_eq_mul]
      rw [← ENNReal.ofReal_mul hη.le, ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ENNReal.ofReal_natCast, sq]
    rw [← hm]
    refine measure_mono (iUnion₂_subset fun i hi z hz => ?_)
    obtain ⟨w, hw1, hw2⟩ := hw i hi
    refine ⟨w, hw1, (dist_triangle z (node η N i) w).trans_lt ?_⟩
    have := cellBox_near hz
    linarith

end CriticalFK.P200
