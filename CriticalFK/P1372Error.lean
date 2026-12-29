import CriticalFK.P1372Nested

/-! P1372: at one point, the error of a sum against a larger loss. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory
open IGBlueprint hiding H
open scoped Classical ENNReal
open QuantumZipper (H)
open InteractingSLE.GFF InteractingSLE.LocalSets
namespace CriticalFK.P1372
open S10 P801 P1209
open P1183 hiding dsk up rd
open P25 (Fr rd covJ)
open P1187 (up errF errFL)

theorem up_anti {l : ℂ} {C O : Window} (h : C ≤ O) : up l O ⊆ up l C := fun _ hz =>
  ⟨hz.1, fun k => hz.2 (h k)⟩

/-- The loss of `O` against `A` is at most the loss of a smaller `C` against a larger `S`. -/
theorem rd_mono {n : ℕ} {S A C O : Window} (hS : S ≤ dsk n) (hAS : A ≤ S) (hCO : C ≤ O)
    (hO : O ≤ dsk n) (hC : C ≤ dsk n) {δ : ℝ} (hδ : 0 < δ) {y : ℂ}
    (hF : Fr (2 * δ) (up (lft n) C) y) :
    rd δ hδ (up (lft n) A) (up (lft n) O) y ≤ rd δ hδ (up (lft n) S) (up (lft n) C) y := by
  have hy : δ < y.im := by have := hF.1; linarith
  have hb := (P1187.free_ball hδ hF).trans hC
  have hadm : LQGMetric.ZBAdmissible (dsk n) :=
    LQGMetric.zbAdmissible_of_isBounded isBounded_ball
  set β : Test (dsk n) := (δ ^ 2 * bumpMass)⁻¹ • bumpTest (y - lft n) hδ hb with hβ
  have hc : ⇑(bumpTest (y - lft n) hδ hb : Test (dsk n)) = bumpFun (y - lft n) δ :=
    coe_bumpTest _ _ _
  have hβc : ∀ z, β z = (δ ^ 2 * bumpMass)⁻¹ * bumpFun (y - lft n) δ z := fun z => by
    rw [← hc]; rfl
  have e := fun (V : Window) (hV : V ≤ dsk n) => green_bump hV hδ hy hb hβc
  have h1 := (Lib.N30_5FinMkCov.green_mono (zbAdmissible_mono hS hadm) hAS β).2
  have h2 := (Lib.N30_5FinMkCov.green_mono (zbAdmissible_mono hO hadm) hCO β).2
  rw [e _ (hAS.trans hS), e _ hS] at h1
  rw [e _ hC, e _ hO] at h2
  rw [rd, rd, sub_div, sub_div]
  linarith

/-- The boundary part of the error. -/
def rest (T : ℝ) (C : Set ℂ) (q : ℂ → ℝ) (y : ℂ) : ℝ≥0∞ :=
  (H \ C).indicator (fun y => ENNReal.ofReal |q y| + ENNReal.ofReal (2 * q y ^ 2) *
    ENNReal.ofReal T⁻¹) y

theorem errF_le {δ η T : ℝ} (hδ : 0 < δ) {S C S' C' : Set ℂ} {w w' q : ℂ → ℝ} {y : ℂ}
    (hF : Fr (2 * δ) C y → Fr (2 * δ) C' y ∧ rd δ hδ S' C' y ≤ rd δ hδ S C y)
    (hw : y ∈ H \ C → w y = w' y + q y) :
    errF δ hδ η T S C w y ≤ 2 * errF δ hδ η T S' C' w' y + rest T C q y := by
  by_cases h : Fr (2 * δ) C y
  swap
  · have : errF δ hδ η T S C w y = 0 := by
      rw [errF, indicator_of_notMem fun k => h k.1, indicator_of_notMem fun k => h k.1]; simp
    rw [this]; exact zero_le
  obtain ⟨h1, h2⟩ := hF h
  have hy : y ∈ H \ C := h.sub hδ (mem_closedBall_self hδ.le)
  have hw := hw hy
  have a1 : ENNReal.ofReal |w y| ≤ 2 * ENNReal.ofReal |w' y| + ENNReal.ofReal |q y| := by
    rw [hw, two_mul, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((abs_add_le _ _).trans ?_)
    linarith [abs_nonneg (w' y)]
  have a2 : ENNReal.ofReal (w y ^ 2) ≤
      2 * ENNReal.ofReal (w' y ^ 2) + ENNReal.ofReal (2 * q y ^ 2) := by
    rw [hw, two_mul, ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (w' y - q y)])
  have b1 : ∀ c : ℝ, y ∈ {y | Fr (2 * δ) C y ∧ rd δ hδ S C y ≤ c} →
      y ∈ {y | Fr (2 * δ) C' y ∧ rd δ hδ S' C' y ≤ c} := fun c k => ⟨h1, h2.trans k.2⟩
  have c1 : {y | Fr (2 * δ) C y ∧ rd δ hδ S C y ≤ η ^ 2}.indicator
      (fun y => ENNReal.ofReal |w y|) y ≤
      2 * {y | Fr (2 * δ) C' y ∧ rd δ hδ S' C' y ≤ η ^ 2}.indicator
        (fun y => ENNReal.ofReal |w' y|) y + ENNReal.ofReal |q y| := by
    by_cases k : y ∈ {y | Fr (2 * δ) C y ∧ rd δ hδ S C y ≤ η ^ 2}
    · rw [indicator_of_mem k, indicator_of_mem (b1 _ k)]; exact a1
    · rw [indicator_of_notMem k]; exact zero_le
  have c2 : {y | Fr (2 * δ) C y ∧ rd δ hδ S C y ≤ Real.log 48}.indicator
      (fun y => ENNReal.ofReal (w y ^ 2)) y ≤
      2 * {y | Fr (2 * δ) C' y ∧ rd δ hδ S' C' y ≤ Real.log 48}.indicator
        (fun y => ENNReal.ofReal (w' y ^ 2)) y + ENNReal.ofReal (2 * q y ^ 2) := by
    by_cases k : y ∈ {y | Fr (2 * δ) C y ∧ rd δ hδ S C y ≤ Real.log 48}
    · rw [indicator_of_mem k, indicator_of_mem (b1 _ k)]; exact a2
    · rw [indicator_of_notMem k]; exact zero_le
  rw [errF, errF, rest, indicator_of_mem hy]
  refine (add_le_add c1 (mul_le_mul_left c2 _)).trans (le_of_eq ?_)
  ring

theorem errFL_le {η T : ℝ} {S C S' C' : Set ℂ} {w w' q : ℂ → ℝ} {y : ℂ}
    (hF : ∀ δ (hδ : 0 < δ), Fr (2 * δ) C y → Fr (2 * δ) C' y ∧ rd δ hδ S' C' y ≤ rd δ hδ S C y)
    (hw : y ∈ H \ C → w y = w' y + q y) :
    errFL η T S C w y ≤ 2 * errFL η T S' C' w' y + rest T C q y := by
  have hm : Monotone fun x : ℝ≥0∞ => 2 * x + rest T C q y := fun a b h => by
    simp only; gcongr
  have hc : Continuous fun x : ℝ≥0∞ => 2 * x + rest T C q y :=
    (ENNReal.continuous_const_mul (by simp)).add continuous_const
  have h1 := hm.map_liminf_of_continuousAt
    (fun n => errF (P25.dn n) (P25.dn_pos n) η T S' C' w' y) (F := atTop) hc.continuousAt
  unfold errFL
  refine le_trans ?_ h1.ge
  exact liminf_le_liminf (Eventually.of_forall fun n => errF_le (P25.dn_pos n) (hF _ _) hw)

/-- The boundary part is small where `q` is small. -/
theorem rest_small {T : ℝ} (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) : ∃ η : ℝ, 0 < η ∧
    ∀ (C : Set ℂ) (q : ℂ → ℝ) (y : ℂ), (y ∈ H \ C → |q y| ≤ η) →
      rest T C q y ≤ ENNReal.ofReal ε := by
  have hT' : 0 < 1 + 2 * T⁻¹ := by positivity
  refine ⟨min 1 (ε / (1 + 2 * T⁻¹)), lt_min one_pos (div_pos hε hT'), fun C q y h => ?_⟩
  by_cases hy : y ∈ H \ C
  · rw [rest, indicator_of_mem hy, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (abs_nonneg _) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := (h hy).trans (min_le_left _ _)
    have h2 := (le_div_iff₀ hT').1 ((h hy).trans (min_le_right _ _))
    have h3 : q y ^ 2 ≤ |q y| := by rw [← sq_abs]; nlinarith [abs_nonneg (q y)]
    have h4 := mul_le_mul_of_nonneg_right h3 (inv_pos.2 hT).le
    nlinarith
  · rw [rest, indicator_of_notMem hy]; exact zero_le

theorem rest_bound (T : ℝ) (C : Set ℂ) {q : ℂ → ℝ} {K : ℝ} (h : ∀ y ∈ H \ C, |q y| ≤ K) (y : ℂ) :
    rest T C q y ≤ ENNReal.ofReal K + ENNReal.ofReal (2 * K ^ 2) * ENNReal.ofReal T⁻¹ := by
  by_cases hy : y ∈ H \ C
  · rw [rest, indicator_of_mem hy]
    have h1 := h y hy
    have h2 : q y ^ 2 ≤ K ^ 2 := by rw [← sq_abs]; gcongr
    gcongr
  · rw [rest, indicator_of_notMem hy]; exact zero_le

end CriticalFK.P1372
