import CriticalFK.P32JumpRegular
import MoT.S32L1BE

/-! A countable event detecting a jump whose right side is a minimum. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P32.RecordCodes
open MoT.Lev MoT.S32L1B

def jumpMinimum (C : Set ℝ≥0) (t c : ℝ≥0) (ε : ℝ) (n : ℕ) : Set (ℝ≥0 → ℝ) :=
  {z | ∃ a ∈ C, ∃ b ∈ C, (a < b ∧ b < a + dl n ∧ b + c ≤ t) ∧
    ε < |z b - z a| ∧ ∀ w ∈ C, b ≤ w → z b ≤ z w + dl n}

lemma measurableSet_jumpMinimum {C : Set ℝ≥0} (hC : C.Countable)
    (t c : ℝ≥0) (ε : ℝ) (n : ℕ) : MeasurableSet (jumpMinimum C t c ε n) := by
  have he : jumpMinimum C t c ε n =
      ⋃ a ∈ C, ⋃ b ∈ C, {_z : ℝ≥0 → ℝ | a < b ∧ b < a + dl n ∧ b + c ≤ t} ∩
        ({z | ε < |z b - z a|} ∩ ⋂ w ∈ C, ⋂ (_ : b ≤ w), {z | z b ≤ z w + dl n}) := by
    ext z
    simp only [jumpMinimum, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, exists_prop]
  rw [he]
  refine .biUnion hC fun a _ => .biUnion hC fun b _ => (MeasurableSet.const _).inter
    ((measurableSet_lt measurable_const ?_).inter
      (.biInter hC fun w _ => .iInter fun _ => measurableSet_le ?_ ?_)) <;> fun_prop

lemma abs_diff_lt {a b l η : ℝ} (ha : |a - l| < η) (hb : |b - l| < η) :
    |a - b| < 2 * η := by
  have hh := abs_sub_le a l b
  rw [abs_sub_comm l b] at hh
  linarith

lemma not_jumpMinimum {C : Set ℝ≥0} {t c : ℝ≥0} (hC : Refl t C) (hc : 0 < c)
    {ε : ℝ} (hε : 0 < ε) {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
    (hfall : ∀ r, jump x r ≠ 0 → ∀ e : ℝ≥0, 0 < e → ∃ v ≤ e, x (r + v) < x r) :
    ∃ n, (fun r => x (min r t)) ∉ jumpMinimum C t c ε n := by
  by_contra hno
  push Not at hno
  choose a ha b hb h1 h2 h3 using hno
  simp only [min_eq_left (hC.le _ (ha _)), min_eq_left (hC.le _ (hb _))] at h2 h3
  obtain ⟨r, hr, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq fun n =>
    (⟨zero_le, hC.le _ (hb n)⟩ : b n ∈ Icc 0 t)
  have hrc : r + c ≤ t := le_of_tendsto (hlim.add_const c) (.of_forall fun n => (h1 (φ n)).2.2)
  have hd : Tendsto (fun n => (dl (φ n) : ℝ)) atTop (𝓝 0) := tendsto_dl.comp hφ.tendsto_atTop
  have hbr : Tendsto (fun n => (b (φ n) : ℝ)) atTop (𝓝 r) := NNReal.tendsto_coe.2 hlim
  obtain ⟨δ, hδ, hnear⟩ := MoT.Pf.S27_F1.near hx r (η := ε / 4) (by linarith)
  have hev : ∀ᶠ n in atTop, |(b (φ n) : ℝ) - r| < δ / 2 ∧ (dl (φ n) : ℝ) < δ / 2 :=
    ((by simpa using (hbr.sub_const (r : ℝ)).abs :
      Tendsto (fun n => |(b (φ n) : ℝ) - r|) atTop (𝓝 0)).eventually
        (gt_mem_nhds (half_pos hδ))).and (hd.eventually (gt_mem_nhds (half_pos hδ)))
  have hpos : ∀ᶠ n in atTop, a (φ n) < r ∧ r ≤ b (φ n) ∧
      ε < |x (b (φ n)) - x (a (φ n))| ∧
      |x (a (φ n)) - Function.leftLim x r| < ε / 4 ∧ |x (b (φ n)) - x r| < ε / 4 := by
    filter_upwards [hev] with n ⟨h4, h5⟩
    have hab : (a (φ n) : ℝ) < b (φ n) := NNReal.coe_lt_coe.2 (h1 (φ n)).1
    have hba : (b (φ n) : ℝ) < a (φ n) + dl (φ n) := by exact_mod_cast (h1 (φ n)).2.1
    have h6 := abs_lt.1 h4
    have hA := hnear (a (φ n)) (abs_lt.2 ⟨by linarith, by linarith⟩)
    have hB := hnear (b (φ n)) (by linarith)
    have h7 := h2 (φ n)
    rcases lt_or_ge (a (φ n)) r with h8 | h8
    · rcases lt_or_ge (b (φ n)) r with h9 | h9
      · have := abs_diff_lt (hB.1 h9) (hA.1 h8); linarith
      · exact ⟨h8, h9, h7, hA.1 h8, hB.2 h9⟩
    · have := abs_diff_lt (hB.2 (h8.trans (h1 (φ n)).1.le)) (hA.2 h8)
      linarith
  have hj : jump x r ≠ 0 := by
    intro he
    have he' : x r = Function.leftLim x r := sub_eq_zero.1 he
    obtain ⟨n, -, -, h4, h5, h6⟩ := hpos.exists
    rw [he'] at h6
    have := abs_diff_lt h6 h5
    linarith
  have hright : ∀ u, ContinuousWithinAt x (Ici u) u :=
    fun u => continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous u)
  have hxb : Tendsto (fun n => x (b (φ n))) atTop (𝓝 (x r)) :=
    (hright r).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, hpos.mono fun n h => h.2.1⟩)
  have hCge : ∀ w ∈ C, r < w → x r ≤ x w := fun w hw hrw => by
    refine le_of_tendsto_of_tendsto hxb (by simpa using hd.const_add (x w)) ?_
    filter_upwards [hlim.eventually (gt_mem_nhds hrw)] with n hn
    have := h3 (φ n) w hw (le_of_lt hn)
    rwa [min_eq_left (hC.le w hw)] at this
  obtain ⟨v, hv, hneg⟩ := hfall r hj c hc
  have hv0 : 0 < v := by
    by_contra hh
    have he : v = 0 := le_antisymm (not_lt.1 hh) zero_le
    simp only [he, add_zero, lt_self_iff_false] at hneg
  have hrv : r + v ≤ t := (show r + v ≤ r + c by gcongr).trans hrc
  obtain ⟨q, hq, h4, -, h5⟩ := hC.right hC.top hrv
    ((hright (r + v)).tendsto.eventually (gt_mem_nhds hneg))
  exact (not_lt_of_ge (hCge q hq ((lt_add_of_pos_right r hv0).trans_le h4))) h5

lemma reversed_jumpMinimum {C : Set ℝ≥0} {t c : ℝ≥0} (hC : Refl t C)
    {ε : ℝ} {y : ℝ≥0 → ℝ} (hy : IsCadlag y) {r : ℝ≥0} (hrt : r ≤ t) (hcr : c < r)
    {L : ℝ} (hl : Tendsto y (𝓝[<] r) (𝓝 L)) (hj : ε < |y r - L|)
    (hinf : ∀ w < r, L ≤ y w) (n : ℕ) :
    (fun v => y (t - v) - y t) ∈ jumpMinimum C t c ε n := by
  let δ := (|y r - L| - ε) / 4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hhalf : 0 < dl n / 2 := half_pos (dl_pos n)
  have hla : ∀ᶠ q in 𝓝[<] r, |y q - L| < min δ (dl n) := by
    have hh : Tendsto (fun q => |y q - L|) (𝓝[<] r) (𝓝 0) := by
      simpa using (hl.sub_const L).abs
    exact hh.eventually (gt_mem_nhds (lt_min hδ (NNReal.coe_pos.2 (dl_pos n))))
  obtain ⟨a, ha, h1, h2, h3⟩ := hC.left (a := max c (r - dl n / 2))
    (max_lt hcr (tsub_lt_self (zero_le.trans_lt hcr) hhalf)) hrt hla
  have hlt : ∀ᶠ q in 𝓝[≥] r, q < r + dl n / 2 :=
    nhdsWithin_le_nhds (gt_mem_nhds (lt_add_of_pos_right r hhalf))
  have hrb : ∀ᶠ q in 𝓝[≥] r, |y q - y r| < δ := by
    have hh : Tendsto (fun q => |y q - y r|) (𝓝[≥] r) (𝓝 0) := by
      simpa using ((continuousWithinAt_Ioi_iff_Ici.1 (hy.isRightContinuous r)).tendsto.sub_const (y r)).abs
    exact hh.eventually (gt_mem_nhds hδ)
  obtain ⟨b, hb, h4, -, h5, h6⟩ := hC.right hC.top hrt (hrb.and hlt)
  have hab : a < b := h2.trans_le h4
  have hta := tsub_tsub_cancel_of_le (hC.le a ha)
  have htb := tsub_tsub_cancel_of_le (hC.le b hb)
  have hra : r < a + dl n / 2 := lt_add_of_tsub_lt_right ((le_max_right _ _).trans_lt h1)
  refine ⟨t - b, hC.symm b hb, t - a, hC.symm a ha, ⟨?_, ?_, ?_⟩, ?_, fun w hw hbw => ?_⟩
  · exact tsub_lt_tsub_left_of_le (hC.le b hb) hab
  · have h7 : b < a + dl n := by
      calc b < r + dl n / 2 := h6
        _ < a + dl n / 2 + dl n / 2 := add_lt_add_left hra _
        _ = a + dl n := by rw [add_assoc, add_halves]
    rw [← NNReal.coe_lt_coe] at h7 ⊢
    push_cast [NNReal.coe_sub (hC.le a ha), NNReal.coe_sub (hC.le b hb)] at h7 ⊢
    linarith
  · have h7 : c ≤ a := ((le_max_left _ _).trans_lt h1).le
    calc t - a + c ≤ t - a + a := by gcongr
      _ = t := tsub_add_cancel_of_le (hC.le a ha)
  · simp only [hta, htb, sub_sub_sub_cancel_right]
    have hh := abs_sub_le (y r) (y b) L
    have hh' := abs_sub_le (y b) (y a) L
    rw [abs_sub_comm (y r) (y b)] at hh
    rw [abs_sub_comm (y b) (y a)] at hh'
    have haδ := h3.trans_le (min_le_left _ _)
    dsimp [δ] at h5 haδ
    linarith
  · simp only [hta]
    have h7 : t - w ≤ a := by rw [tsub_le_iff_left] at hbw ⊢; rwa [add_comm]
    have haδ := (abs_lt.1 (h3.trans_le (min_le_right _ _))).2
    linarith [hinf (t - w) (h7.trans_lt h2)]

#print axioms not_jumpMinimum
#print axioms reversed_jumpMinimum
end CriticalFK.P32.RecordCodes
