import CriticalFK.P511PlanDefs
import CriticalFK.P398Scales
import CriticalFK.P162Adapters

/-! P1263: the increments which a stopped annular window reads, and their disjointness. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1263
open P511 S20

/-- Number of steps read by the window stopped at `U`. -/
def steps (r : ℝ) (U : ℝ≥0) : ℕ := ⌊U / Real.toNNReal (1 / r)⌋₊

def indices (p : ℕ) (t : ℤ) (r : ℝ) (j : ℕ) (b : Bool) (U : ℝ≥0) :
    Finset (Fin (F14.segmentBudget p)) :=
  Finset.univ.filter fun i =>
    (b = true → t + ⌊windowInner j * r⌋ ≤ (i.val : ℤ) ∧
      (i.val : ℤ) < t + ⌊windowInner j * r⌋ + steps r U) ∧
    (b = false → t - ⌊windowInner j * r⌋ - steps r U ≤ (i.val : ℤ) ∧
      (i.val : ℤ) < t - ⌊windowInner j * r⌋)

lemma prefixPath_sub {p : ℕ} (v w : Prefix p) {lo hi s s' : ℤ}
    (h : ∀ i : Fin (F14.segmentBudget p), lo ≤ (i.val : ℤ) → (i.val : ℤ) < hi → v i = w i)
    (hs : lo ≤ s ∧ s ≤ hi) (hs' : lo ≤ s' ∧ s' ≤ hi) (a : Fin 2) :
    prefixPath v s a - prefixPath v s' a = prefixPath w s a - prefixPath w s' a := by
  simp only [prefixPath, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi' : lo ≤ (i.val : ℤ) ∧ (i.val : ℤ) < hi
  · rw [h i hi'.1 hi'.2]
  · have : i.val < s.toNat ↔ i.val < s'.toNat := by omega
    simp only [this, sub_self]

lemma prefixWindow_congr (c : ScaleParameters) (E : Experiment) (n : ℕ) (t l : ℤ) (j : ℕ)
    (b : Bool) (U : ℝ≥0) {v w : Prefix (E.parameters n).p}
    (h : ∀ i ∈ indices (E.parameters n).p t
      (tangentTime (E.parameters n) (Real.log c.shellRatio * l)) j b U, v i = w i) :
    prefixWindow c E n t l j b U v = prefixWindow c E n t l j b U w := by
  unfold prefixWindow
  set r := tangentTime (E.parameters n) (Real.log c.shellRatio * l)
  set P := tangentPerimeter (E.parameters n) (Real.log c.shellRatio * l)
  refine GMCTilings.CadlagPath.ext (funext fun u => ?_)
  simp only [P162.stopVector_eval, observeTangent, GMCTilings.stepPath]
  split_ifs with hr
  · change GMCTilings.stepFun (Real.toNNReal (1 / r)) (fun k => WithLp.toLp 2 _) (min u U) =
      GMCTilings.stepFun (Real.toNNReal (1 / r)) (fun k => WithLp.toLp 2 _) (min u U)
    simp only [GMCTilings.stepFun]
    have hk : ⌊min u U / Real.toNNReal (1 / r)⌋₊ ≤ steps r U :=
      Nat.floor_le_floor (by gcongr; exact min_le_right _ _)
    set k := ⌊min u U / Real.toNNReal (1 / r)⌋₊
    congr 1
    funext a
    congr 2
    cases b with
    | true =>
      refine prefixPath_sub v w (lo := t + ⌊windowInner j * r⌋)
        (hi := t + ⌊windowInner j * r⌋ + steps r U) (fun i h1 h2 => h i ?_) ?_ ?_ a
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ i, fun _ => ⟨h1, h2⟩, by simp⟩
      · simp only [directionSign, ite_true]; omega
      · simp only [directionSign, ite_true]; omega
    | false =>
      refine prefixPath_sub v w (lo := t - ⌊windowInner j * r⌋ - steps r U)
        (hi := t - ⌊windowInner j * r⌋) (fun i h1 h2 => h i ?_) ?_ ?_ a
      · exact Finset.mem_filter.2 ⟨Finset.mem_univ i, by simp, fun _ => ⟨h1, h2⟩⟩
      · simp only [directionSign, Bool.false_eq_true, ite_false]; omega
      · simp only [directionSign, Bool.false_eq_true, ite_false]; omega
  · simp

lemma indices_disjoint (p : ℕ) (t : ℤ) {r r' : ℝ} (hr' : 0 < r') (j : ℕ) (b : Bool) (U : ℝ≥0)
    (h : (windowInner j + U) * r' ≤ windowInner j * r - 1) :
    Disjoint (indices p t r j b U) (indices p t r' j b U) := by
  have h1 : (steps r' U : ℝ) ≤ U * r' := by
    have h0 : ((steps r' U : ℕ) : ℝ≥0) ≤ U / Real.toNNReal (1 / r') := Nat.floor_le zero_le
    have h2 := NNReal.coe_le_coe.2 h0
    rw [NNReal.coe_div, Real.coe_toNNReal _ (by positivity), div_div_eq_mul_div, div_one] at h2
    exact_mod_cast h2
  have h2 : ⌊windowInner j * r'⌋ + (steps r' U : ℤ) ≤ ⌊windowInner j * r⌋ := by
    have h3 := Int.floor_le (windowInner j * r')
    have h4 := Int.lt_floor_add_one (windowInner j * r)
    have : ((⌊windowInner j * r'⌋ + (steps r' U : ℤ) : ℤ) : ℝ) < (⌊windowInner j * r⌋ : ℤ) := by
      push_cast; nlinarith
    exact_mod_cast this.le
  rw [Finset.disjoint_left]
  intro i hi hi'
  simp only [indices, Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
  cases b <;> simp at hi hi' <;> omega

/-- One stride which separates the annuli of every residue class. -/
lemma exists_stride {c : ScaleParameters} {s : ℕ → LargeParameters}
    (hs : AdmissibleSequence c s) (h : ℤ) (j : ℕ) (U : ℝ≥0) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ n in atTop, ∀ l ∈ logLevels c (s n), ∀ l' ∈ logLevels c (s n),
      l + m ≤ l' → ∀ (p : ℕ) (t : ℤ) (b : Bool),
        Disjoint
          (indices p t (tangentTime (s n) (Real.log c.shellRatio * ((l + h : ℤ) : ℝ))) j b U)
          (indices p t (tangentTime (s n) (Real.log c.shellRatio * ((l' + h : ℤ) : ℝ))) j b U) := by
  obtain ⟨-, -, -, -, -, ha, hb, hR⟩ := P398.valid_facts hs.1
  have hg : 0 < Real.log (c.shellRatio : ℝ) := Real.log_pos (by exact_mod_cast hR)
  set g := Real.log (c.shellRatio : ℝ)
  have hin : 0 < windowInner j := by unfold windowInner; positivity
  have hlim : Tendsto (fun m : ℕ => (windowInner j + U) * Real.exp (-(g * m))) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop hg)).const_mul (windowInner j + U)
  obtain ⟨m, hm, hm0⟩ := ((hlim.eventually (gt_mem_nhds (half_pos hin))).and
    (eventually_gt_atTop 0)).exists
  have hN : Tendsto (fun n => ((s n).N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs.2.2.2.1
  refine ⟨m, hm0, ?_⟩
  filter_upwards [P398.logs_large hs |g * h| (2 / windowInner j),
    hN.eventually_ge_atTop |g * h|] with n hn hNn l hl l' hl' hll p t b
  have hmem : ∀ l ∈ logLevels c (s n), g * ((l + h : ℤ) : ℝ) ∈
      Icc (0 : ℝ) (c.exponents.b * (s n).N + |g * h|) := by
    intro l hl
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hl
    have h3 := Int.ceil_le.1 h1
    have h4 := Int.le_floor.1 h2
    rw [div_le_iff₀ hg] at h3
    rw [le_div_iff₀ hg] at h4
    have h5 := neg_abs_le (g * h)
    have h6 := le_abs_self (g * h)
    have h0 : (0 : ℝ) ≤ (s n).N := Nat.cast_nonneg _
    push_cast
    constructor <;> nlinarith
  obtain ⟨hr, hrM⟩ := hn _ (hmem l hl)
  obtain ⟨hr', -⟩ := hn _ (hmem l' hl')
  set r := tangentTime (s n) (g * ((l + h : ℤ) : ℝ)) with hrdef
  set r' := tangentTime (s n) (g * ((l' + h : ℤ) : ℝ)) with hrdef'
  refine indices_disjoint p t hr' j b U ?_
  have hT : 0 < (s n).T := (mul_pos_iff_of_pos_right (Real.exp_pos _)).1 hr
  have hle : r' ≤ r * Real.exp (-(g * m)) := by
    rw [hrdef, hrdef', tangentTime, tangentTime, mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hT.le
    have : (l : ℝ) + m ≤ l' := by exact_mod_cast hll
    push_cast; nlinarith
  have hlarge : 1 ≤ windowInner j / 2 * r := by
    have h1 := hrM.trans (Real.log_le_sub_one_of_pos hr)
    rw [div_le_iff₀ hin] at h1
    nlinarith
  calc (windowInner j + U) * r' ≤ (windowInner j + U) * (r * Real.exp (-(g * m))) := by gcongr
    _ = (windowInner j + U) * Real.exp (-(g * m)) * r := by ring
    _ ≤ windowInner j / 2 * r := by gcongr
    _ ≤ _ := by linarith

end CriticalFK.P1263
