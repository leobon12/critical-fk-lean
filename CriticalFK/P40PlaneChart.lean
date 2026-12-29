import CriticalFK.P40PlaneVariance

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P40
open IGBlueprint.Lib N76_1Fin N76_1CircleIndex N76_1ScaleExtension N76_1IndexEdges

theorem plane_edge_law {R B a m : ℝ} (ha : 0 < a) (hm : 0 < m) {n : ℕ}
    {x y : closure (good (⊤ : Window) R B a m n)} (hx : x.val ∈ good (⊤ : Window) R B a m n)
    (hy : y.val ∈ good (⊤ : Window) R B a m n) {D : ℝ} (hD : 0 < D) (hsmall : D * (m * (1 / 2 : ℝ) ^ n) ≤ 1)
    (hdist : 2 * dist x y ≤ D) :
    let v := (logCov (test ha ⟨x.val, hx⟩ - test ha ⟨y.val, hy⟩ : TestC)
      (test ha ⟨x.val, hx⟩ - test ha ⟨y.val, hy⟩ : TestC)).toNNReal
    Measurable (fun h : PlaneField => readOn ha n h x - readOn ha n h y) ∧
    (S01.wholePlaneLaw).map (fun h => readOn ha n h x - readOn ha n h y) = gaussianReal 0 v ∧
    (v : ℝ) ≤ 14 * √(D / (m * (1 / 2 : ℝ) ^ n)) := by
  intro v
  have he : (fun h : PlaneField => readOn ha n h x - readOn ha n h y) =
      fun h => h (test ha ⟨x.val, hx⟩) - h (test ha ⟨y.val, hy⟩) := by
    funext h
    simp only [readOn, hx, hy, ↓reduceDIte]
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · exact (LQGMetric.measurable_distOn_apply _).sub (LQGMetric.measurable_distOn_apply _)
  · have hm (w : good (⊤ : Window) R B a m n) : ∫ z, test ha w z = 1 :=
      N76_1TargetSmooth.targetKernel_integral w.property.1.1 _
    have hm0 : ∫ z, (test ha ⟨x.val, hx⟩ - test ha ⟨y.val, hy⟩ : TestC) z = 0 := by
      simp only [TestFunction.coe_sub, Pi.sub_apply]
      rw [integral_sub (MoT.S03F1.integrable_test _) (MoT.S03F1.integrable_test _), hm, hm, sub_self]
    simpa only [map_sub] using wholePlane_neutral_law _ hm0
  · rw [Real.coe_toNNReal']
    exact max_le (index_log_variance ha hm ⟨x.val, hx⟩ ⟨y.val, hy⟩ hD hsmall hdist)
      (by positivity)

theorem plane_chart_class {R B a : ℝ} (hR : 1 < R) {N : ℕ}
    (hB : B = N) (ha : 0 < a) (haB : a ≤ B) (l : ℕ) :
    ∀ᵐ h ∂S01.wholePlaneLaw, ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, ∃ G : closure (good (⊤ : Window) R B a (mm l) n) → ℝ,
      UniformContinuous G ∧
      (∀ x : good (⊤ : Window) R B a (mm l) n, G ⟨x.val, subset_closure x.property⟩ = h (test ha x)) ∧
      ∀ x y, dist x y ≤ ((l : ℝ) + 2) * (1 / 2 : ℝ) ^ (2 * n) → dist (G x) (G y) ≤ M * qq ^ n := by
  have hprob : IsProbabilityMeasure (S01.wholePlaneLaw) :=
    ReferenceObjects_of.1
  have hm : 0 < mm l := by unfold mm; positivity
  subst hB
  obtain ⟨C₀, hC₀, hmesh⟩ := N76_1IndexMesh.exists_index_mesh (⊤ : Window) (R := ⟨R, by linarith⟩) hR N
    (m := mm l) ha haB
  change ∀ n j : ℕ, ∃ E : Finset (closure (good (⊤ : Window) R (N : ℝ) a (mm l) n)),
      (E.card : ℝ) ≤ Real.exp (C₀ * ((n : ℝ) + j + 1) ^ 2) ∧
      (∀ x ∈ E, x.val ∈ good (⊤ : Window) R (N : ℝ) a (mm l) n) ∧
      ∀ x : closure (good (⊤ : Window) R (N : ℝ) a (mm l) n), ∃ y ∈ E, dist y x ≤ (1 / 2 : ℝ) ^ (2 * n + j) at hmesh
  choose E hcard hEA hcov using hmesh
  let δ : ℕ → ℕ → ℝ := fun n j => (1 / 2 : ℝ) ^ (2 * n + j)
  let K : ℝ := (l : ℝ) + 4
  have hK : 4 ≤ K := by have : (0 : ℝ) ≤ l := Nat.cast_nonneg l; simp only [K]; linarith
  have hKm : 2 * K * mm l = 1 := by
    have : (l : ℝ) + 4 ≠ 0 := by positivity
    simp only [K, mm]
    field_simp
  let A : ∀ n, Set (closure (good (⊤ : Window) R (N : ℝ) a (mm l) n)) := fun n =>
    {x | x.val ∈ good (⊤ : Window) R (N : ℝ) a (mm l) n}
  have hEA' : ∀ n j, ↑(E n j) ⊆ A n := fun n j x hx => hEA n j x hx
  have hmem1 : ∀ n j (i : Edge E δ K n j), i.val.1.val.val ∈ good (⊤ : Window) R (N : ℝ) a (mm l) n :=
    fun n j i => hEA' n j i.val.1.property
  have hmem2 : ∀ n j (i : Edge E δ K n j), (rightPoint E i.val.2).val ∈ good (⊤ : Window) R (N : ℝ) a (mm l) n :=
    fun n j i => rightPoint_mem (A := A) E hEA' i.val.2
  have hD : ∀ n j : ℕ, 0 < 2 * K * δ n j := fun n j => by positivity
  have hsmall : ∀ n j : ℕ, 2 * K * δ n j * (mm l * (1 / 2 : ℝ) ^ n) ≤ 1 := by
    intro n j
    have h1 : δ n j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h3 : 0 ≤ δ n j := by positivity
    have h4 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
    calc 2 * K * δ n j * (mm l * (1 / 2 : ℝ) ^ n) = 2 * K * mm l * (δ n j * (1 / 2 : ℝ) ^ n) := by ring
      _ = δ n j * (1 / 2 : ℝ) ^ n := by rw [hKm, one_mul]
      _ ≤ 1 := mul_le_one₀ h1 h4 h2
  have hedge := fun n j (i : Edge E δ K n j) => plane_edge_law ha hm (hmem1 n j i) (hmem2 n j i)
    (hD n j) (hsmall n j) (by nlinarith [i.property])
  have hq4 : ∀ n j : ℕ, √(2 * K * δ n j / (mm l * (1 / 2 : ℝ) ^ n)) =
      √(2 * K / mm l) * (qq ^ 4) ^ (n + j) := by
    intro n j
    have h1 : 2 * K * δ n j / (mm l * (1 / 2 : ℝ) ^ n) = 2 * K / mm l * (1 / 2 : ℝ) ^ (n + j) := by
      simp only [δ]
      rw [show 2 * n + j = n + (n + j) by ring, pow_add]
      field_simp
    rw [h1, Real.sqrt_mul (by positivity), qq_pow]
    congr 1
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow,
      Real.mul_self_sqrt (by norm_num)]
  have h := ae_extensions (P := S01.wholePlaneLaw) E A δ K hK (fun n j => by positivity)
    (fun n => by
      have : δ n = fun j => (1 / 2 : ℝ) ^ (2 * n) * (1 / 2 : ℝ) ^ j := by
        funext j; simp only [δ, pow_add]
      rw [this]
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul ((1 / 2 : ℝ) ^ (2 * n)))
    (fun n j => pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hEA'
    (fun n j x => by
      obtain ⟨y, hy, hxy⟩ := hcov n j x
      exact ⟨⟨y, hy⟩, hxy⟩)
    (fun n h => readOn ha n h) (fun n h => readOn_cont ha n h) (fun n j i => _)
    (C := 14 * √(2 * K / mm l)) (q := qq) (B := 8 * C₀ + 1) (by positivity) qq_pos qq_lt_one
    (fun n j i => (hedge n j i).1) (fun n j i => (hedge n j i).2.1)
    (fun n j i => ((hedge n j i).2.2.trans (le_of_eq (by rw [hq4, mul_assoc]))))
    (fun n j => edge_card_bound E hC₀ hcard δ K n j)
  filter_upwards [h] with ω ⟨M, hM, hG⟩
  refine ⟨M * (2 / (1 - qq) + 1), mul_pos hM (by have := qq_lt_one; positivity), fun n => ?_⟩
  obtain ⟨G, g1, g2, -, g4⟩ := hG n
  refine ⟨G, g1, fun x => ?_, fun x y hxy => ?_⟩
  · rw [g2 (show (⟨x.val, subset_closure x.property⟩ : closure _) ∈ A n from x.property)]
    exact readOn_eq ha n ω x
  · refine (g4 x y (hxy.trans (le_of_eq ?_))).trans (le_of_eq ?_)
    · simp only [K, δ, add_zero]
      ring
    · ring

theorem plane_chart : ∀ᵐ h ∂S01.wholePlaneLaw, ChartGood h := by
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun B => ae_all_iff.2 fun k => ae_all_iff.2 fun l => ?_
  refine plane_chart_class (N := B + 1) ?_ (by push_cast; ring) (aa_pos k) ?_ l
  · unfold rr
    have : (0 : ℝ) < ((i : ℝ) + 1)⁻¹ := by positivity
    linarith
  · have h1 : aa k ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith [Nat.cast_nonneg (α := ℝ) B]

end CriticalFK.P40
