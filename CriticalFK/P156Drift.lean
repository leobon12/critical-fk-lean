import CriticalFK.P156Split
import CriticalFK.S07StatementsTiling
import CriticalFK.F04GeneratorScaling

/-! L5.8a: assembly with the definitions of Section 7. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P156
open S07

lemma trunc_eq (p l ε R : ℝ) : powerCostTruncation p l ε R =
    (∫ u in -l..-ε, ff (p - 2) u) + (∫ u in ε..R, ff (p - 2) u) - 1 / l +
      ∫ u in (0 : ℝ)..l, cc (p - 2) u := rfl

theorem trunc_limit {p : ℝ} (h1 : 1 < p) (h2 : p ≤ 2) {l : ℝ} (hl : 0 < l) (hl1 : l < 1) :
    Tendsto (fun e : ℝ × ℝ => powerCostTruncation p l e.1 e.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 (side (p - 2) l)) :=
  side_limit (by linarith) (by linarith) hl hl1

theorem split_limit {p : ℝ} (h1 : 1 < p) (h2 : p ≤ 2) {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    Tendsto (fun e : ℝ × ℝ => splitPowerCost p x e.1 e.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 (-2 * cd (p - 2))) := by
  rw [← side_add (by linarith) (by linarith) hx hx1]
  exact (trunc_limit h1 h2 hx hx1).add (trunc_limit h1 h2 (by linarith) (by linarith))

theorem contractionDrift_eq {p : ℝ} (h1 : 1 < p) (h2 : p ≤ 2) :
    contractionDrift p = cd (p - 2) := by
  have h := (split_limit h1 h2 (x := 1 / 2) (by norm_num) (by norm_num)).limUnder_eq
  rw [contractionDrift, powerCost, h]; ring

/-- One side at total length `S`. -/
def genSide (q S l ε R : ℝ) : ℝ :=
  (∫ u in -l..-ε, ((S + u) ^ q - S ^ q) / u ^ 2) +
    (∫ u in ε..R, ((S + u) ^ q - S ^ q) / u ^ 2) - S ^ q / l +
    ∫ u in (0 : ℝ)..l, u ^ q / (S - u) ^ 2

lemma genSide_eq {q S l ε R : ℝ} (hS : 0 < S) (hl : 0 < l) (hlS : l ≤ S) (hε : 0 < ε)
    (hεl : ε < l) (hR : 0 < R) :
    genSide q S l ε R = S ^ (q - 1) * ((∫ u in -(l / S)..-(ε / S), ff q u) +
      (∫ u in ε / S..R / S, ff q u) - 1 / (l / S) + ∫ u in (0 : ℝ)..l / S, cc q u) := by
  unfold genSide
  rw [int_scale hS q (g := ff q) (a := -l) (b := -ε) fun u hu => ff_scale hS q (by
      rw [uIcc_of_le (by linarith)] at hu; linarith [hu.1]),
    int_scale hS q (g := ff q) (a := ε) (b := R) fun u hu => ff_scale hS q (by
      have := (lt_min hε hR).trans_le hu.1; linarith),
    int_scale hS q (g := cc q) (a := 0) (b := l) fun u hu => cc_scale hS q (by
      rw [uIcc_of_le hl.le] at hu; exact hu.1)]
  have : S ^ q / l = S ^ (q - 1) * (1 / (l / S)) := by
    rw [Real.rpow_sub_one hS.ne']; field_simp
  rw [this, neg_div, neg_div, zero_div]; ring

theorem general_limit {p : ℝ} (h1 : 1 < p) (h2 : p ≤ 2) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Tendsto (fun e : ℝ × ℝ => generalPowerTruncation p x y e.1 e.2)
      ((𝓝[>] (0 : ℝ)) ×ˢ atTop) (𝓝 (-cd (p - 2) * Real.rpow (x + y) (p - 1))) := by
  have hS : 0 < x + y := add_pos hx hy
  have hxS : 0 < x / (x + y) := div_pos hx hS
  have hyS : 0 < y / (x + y) := div_pos hy hS
  have hs : x / (x + y) + y / (x + y) = 1 := by rw [← add_div, div_self hS.ne']
  have e1 : y / (x + y) = 1 - x / (x + y) := by linarith
  have a := (trunc_limit h1 h2 hxS (by linarith)).comp (F04.Scaling.cutoff_scale hS)
  have b := (trunc_limit h1 h2 hyS (by linarith)).comp (F04.Scaling.cutoff_scale hS)
  have h := ((a.add b).const_mul ((x + y) ^ (p - 2 - 1))).const_mul ((x + y) ^ 2 / 2)
  have hlim : (x + y) ^ 2 / 2 * ((x + y) ^ (p - 2 - 1) *
      (side (p - 2) (x / (x + y)) + side (p - 2) (y / (x + y)))) =
      -cd (p - 2) * Real.rpow (x + y) (p - 1) := by
    rw [e1, side_add (by linarith) (by linarith) hxS (by linarith)]
    have : Real.rpow (x + y) (p - 1) = (x + y) ^ 2 * (x + y) ^ (p - 2 - 1) := by
      change (x + y) ^ (p - 1) = _
      rw [← Real.rpow_two, ← Real.rpow_add hS]; congr 1; ring
    rw [this]; ring
  rw [hlim] at h
  refine h.congr' ?_
  filter_upwards [prod_mem_prod (Ioo_mem_nhdsGT (lt_min hx hy)) (Ioi_mem_atTop (0 : ℝ))] with e he
  have hex := he.1.2.trans_le (min_le_left _ _)
  have hey := he.1.2.trans_le (min_le_right _ _)
  change _ = (x + y) ^ 2 / 2 * (genSide (p - 2) (x + y) x e.1 e.2 +
    genSide (p - 2) (x + y) y e.1 e.2)
  rw [genSide_eq hS hx (by linarith) he.1.1 hex he.2, genSide_eq hS hy (by linarith) he.1.1 hey he.2]
  simp only [Function.comp, trunc_eq]
  ring

/-- L5.8a, without any hypothesis. -/
theorem L5_8a_of : L5_8a := by
  refine ⟨?_, 39 / 20 + 1 / 40, by norm_num, by norm_num, fun p hp hp2 => ⟨?_, ?_, ?_⟩⟩
  · rw [contractionDrift_eq (by norm_num) le_rfl, sub_self, cd_zero]
  · rw [contractionDrift_eq (by linarith) hp2]
    exact cd_pos (by linarith) (by linarith)
  · intro x hx hx1
    rw [contractionDrift_eq (by linarith) hp2]
    exact split_limit (by linarith) hp2 hx hx1
  · intro x y hx hy
    rw [contractionDrift_eq (by linarith) hp2]
    exact general_limit (by linarith) hp2 hx hy

#print axioms L5_8a_of

end CriticalFK.P156
