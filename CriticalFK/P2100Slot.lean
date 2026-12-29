import CriticalFK.P2098Near
import CriticalFK.P1503Ring
import CriticalFK.P491RingRanks

/-! P2100: the slot of a label on the rim of a detached disk, for the four types of steps, and the positions of an aperture by their height. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P2100
open I01 S07 S09 P2012

/-! ### One step -/
section Step
variable {T : SegmentTrace} {u j : ℕ} {H d : ℤ} {runs : List ℕ}

theorem bridge_left (hx : T.steps[u]?.map Prod.fst = some (.bridge .left j)) (hd : d = H - T.height u) (h1 : -(j:ℤ) < d) (h2 : d ≤ 0) :
    ∃ x, T.apertureSlot u H = some x ∧ (x : ℤ) = -d := by
  refine ⟨(T.height u - H).toNat, ?_, by omega⟩
  unfold SegmentTrace.apertureSlot
  rw [hx]
  have h5 : T.height u - j < H := by omega
  have h6 : H ≤ T.height u := by omega
  simp only [h5, h6, and_self, ite_true]

theorem bridge_right (hx : T.steps[u]?.map Prod.fst = some (.bridge .right j)) (hd : d = T.floor u - H) (h1 : -(j:ℤ) < d) (h2 : d < 0) :
    ∃ x, T.apertureSlot u H = some x ∧ (x : ℤ) = d + j := by
  refine ⟨(T.floor u + j - H).toNat, ?_, by omega⟩
  unfold SegmentTrace.apertureSlot
  rw [hx]
  have h5 : T.floor u < H := by omega
  have h6 : H ≤ T.floor u + j := by omega
  simp only [h5, h6, and_self, ite_true]

/-- The slot at the corner `m` of a ring is close to the number of the outer bases behind the corner. -/
theorem inner_close {l : List ℕ} {L m : ℕ} {κ : ℝ} (hL : l.length = L) (h0 : 0 < L)
    (h : ∀ i ≤ L, |((l.take i).sum : ℝ) / L - (i : ℝ) / L| ≤ κ) (hm : m ≤ L) (hκ : κ * L < m) :
    0 < l.sum ∧ |(innerSlot l m : ℝ) - ((L : ℝ) - m)| ≤ 2 * κ * L := by
  have hn : (0:ℝ) < L := by exact_mod_cast h0
  have key : ∀ i ≤ L, |((l.take i).sum : ℝ) - i| ≤ κ * L := fun i hi => by
    have := h i hi
    rwa [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn] at this
  have h1 := abs_le.1 (key m hm)
  have h2 := key L le_rfl
  rw [List.take_of_length_le hL.le] at h2
  have h2 := abs_le.1 h2
  have h3 : (0:ℝ) < ((l.take m).sum : ℕ) := by linarith
  have h3 : 0 < (l.take m).sum := by exact_mod_cast h3
  have h4 : (l.take m).sum ≤ l.sum := (List.take_sublist m l).sum_le_sum fun _ _ => Nat.zero_le _
  refine ⟨h3.trans_le h4, ?_⟩
  rw [P1503.innerSlot_eq h3, Nat.cast_sub h4, abs_le]
  constructor <;> linarith

theorem face_left (hx : T.steps[u]?.map Prod.fst = some (.face .left runs)) (hd : d = H - T.height u) (h1 : 0 ≤ d) {ε : ℝ}
    (hR : ¬ S08.RingDiscrepancy runs ε) (h2 : 2 * ε * runs.length + 1 < runs.length - 1 - (d:ℝ)) (h0 : 0 ≤ ε) :
    ∃ x, T.apertureSlot u H = some x ∧ |(x : ℝ) - d| ≤ 4 * ε * runs.length + 1 := by
  have h4 : 0 ≤ 2 * ε * runs.length := by positivity
  have h3 : (1:ℝ) < runs.length - 1 - (d:ℝ) := by linarith
  have h3 : (1:ℤ) < runs.length - 1 - d := by exact_mod_cast h3
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (runs.length:ℤ) - 1 - d by omega)
  have hm' : (runs.length:ℝ) - 1 - d = m := by exact_mod_cast hm
  obtain ⟨g1, g2⟩ := inner_close (l := runs) (m := m) rfl (by omega) (κ := 2 * ε)
    (fun i hi => by have := P491.Rank.ord_sums hR .left hi; simpa [P491.Rank.ord] using this) (by omega) (by linarith)
  refine ⟨innerSlot runs m, ?_, ?_⟩
  · unfold SegmentTrace.apertureSlot
    rw [hx]
    have e : T.height u + runs.length - 1 - H = m := by omega
    simp only [e, g1, true_and, Int.toNat_natCast]
    rw [ite_eq_left (by omega)]
  · rw [abs_le] at g2 ⊢
    constructor <;> linarith [g2.1, g2.2]

theorem face_right (hx : T.steps[u]?.map Prod.fst = some (.face .right runs)) (hd : d = T.floor u - H) (h1 : d + 1 < runs.length) {ε : ℝ}
    (hR : ¬ S08.RingDiscrepancy runs ε) (h2 : 2 * ε * runs.length < (d:ℝ)) (h0 : 0 ≤ ε) :
    ∃ x, T.apertureSlot u H = some x ∧ |(x : ℝ) - (runs.length - d)| ≤ 4 * ε * runs.length := by
  have h3 : (0:ℝ) < d := lt_of_le_of_lt (by positivity) h2
  have h3 : (0:ℤ) < d := by exact_mod_cast h3
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h3.le
  have hm' : (d:ℝ) = m := by exact_mod_cast hm
  obtain ⟨g1, g2⟩ := inner_close (l := runs.reverse) (L := runs.length) (m := m) List.length_reverse (by omega) (κ := 2 * ε)
    (fun i hi => by have := P491.Rank.ord_sums hR .right hi; simpa [P491.Rank.ord] using this) (by omega) (by rw [← hm']; exact h2)
  rw [List.sum_reverse] at g1
  refine ⟨innerSlot runs.reverse m, ?_, ?_⟩
  · unfold SegmentTrace.apertureSlot
    rw [hx]
    have e : T.floor u - H = m := by omega
    simp only [e, g1, true_and, Int.toNat_natCast]
    rw [ite_eq_left (by omega)]
  · rw [hm']; refine g2.trans (le_of_eq ?_); ring

/-- **The slot of the label.** All numbers in the unit `k`: `z` the height of the label, `L` the height before the step, `v` its jump, `[lo,lo+P]` the aperture. -/
theorem slot_near {b : ℕ} {a : Fin 2} {st : F14.Step} (hst : T.steps[u]?.map Prod.fst = some st) (hs : st.side = if a = 0 then .left else .right)
    {k z L v P lo g δ : ℝ} (hk : 0 < k) (hk' : 1 / k < δ) (hD : |((T.path b a - T.path u a : ℤ) : ℝ) / k - (z - L)| < 2 * δ)
    (hi : |(st.increment : ℝ) / k - v| < δ) (hc : |(st.child : ℝ) / k - abs v| < δ)
    (hr : match (generalizing := false) st with | .bridge _ _ => True | .face _ runs => ¬ S08.RingDiscrepancy runs δ)
    (hv : (0 < v ∧ L = lo ∧ v = P) ∨ (v < 0 ∧ L = lo + P ∧ v = -P)) (h1 : lo + g ≤ z) (h2 : z + g ≤ lo + P) (hg : 0 < g) (hδ : 20 * (P + 2) * δ ≤ g) :
    ∃ x, T.apertureSlot u (T.label b a) = some x ∧ |(x : ℝ) / k - if (0 < v ↔ a = 0) then z - lo else lo + P - z| < 20 * (P + 2) * δ := by
  have δ0 : 0 < δ := (one_div_pos.2 hk).trans hk'
  have k0 : 0 < 1 / k := one_div_pos.2 hk
  have P0 : 0 < P := by linarith
  have Pδ : 0 < P * δ := mul_pos P0 δ0
  have Pδ' : 0 < δ * δ := mul_pos δ0 δ0
  have d1 : 20 * (P * δ) + 40 * δ ≤ g := by linarith
  have d2 : δ < 1 := by
    by_contra hcon
    have := mul_le_mul_of_nonneg_left (not_lt.1 hcon) P0.le
    linarith
  have d3 : δ * δ < δ := by nlinarith
  have lt_of : ∀ {x y : ℝ}, x / k < y / k → x < y := fun h => (div_lt_div_iff_of_pos_right hk).1 h
  set d : ℤ := T.path b a - T.path u a with hd
  have hd0 : a = 0 → d = T.label b a - T.height u := fun h => by
    rw [hd]; unfold SegmentTrace.label SegmentTrace.height; rw [h]; simp
  have hd1 : a ≠ 0 → d = T.floor u - T.label b a := fun h => by
    have h' : a = 1 := by omega
    rw [hd]; unfold SegmentTrace.label SegmentTrace.floor; rw [h']; simp only [one_ne_zero, ite_false]; ring
  obtain ⟨D1, D2⟩ := abs_lt.1 hD
  obtain ⟨i1, i2⟩ := abs_lt.1 hi
  obtain ⟨c1, c2⟩ := abs_lt.1 hc
  rcases st with ⟨side, j⟩ | ⟨side, runs⟩
  · simp only [F14.Step.increment, F14.Step.child, F14.Step.side] at hs i1 i2 c1 c2
    have j0 : 0 ≤ (j:ℝ) / k := by positivity
    have e1 : ((-(j:ℤ) - 2 : ℤ) : ℝ) / k = -((j:ℝ) / k) - 2 * (1/k) := by push_cast; ring
    rw [e1] at i1 i2
    obtain ⟨v0, hL, hv⟩ : v < 0 ∧ L = lo + P ∧ v = -P := by
      rcases hv with ⟨-, -, h⟩ | h
      · linarith
      · exact h
    rw [abs_of_neg v0] at c1 c2
    have b1 : -(j:ℤ) < d := by
      have : (-(j:ℝ)) < d := lt_of (by rw [neg_div]; linarith)
      exact_mod_cast this
    have b2 : d < 0 := by
      have : (d:ℝ) < 0 := lt_of (by rw [zero_div]; linarith)
      exact_mod_cast this
    by_cases ha : a = 0
    · rw [ite_eq_left ha] at hs; subst hs
      obtain ⟨x, hx, e⟩ := bridge_left hst (hd0 ha) b1 b2.le
      refine ⟨x, hx, ?_⟩
      have e' : (x:ℝ) / k = -((d:ℝ) / k) := by rw [← neg_div]; congr 1; exact_mod_cast e
      rw [ite_eq_right (by simp [ha, v0.le]), e', abs_lt]
      constructor <;> linarith
    · rw [ite_eq_right ha] at hs; subst hs
      obtain ⟨x, hx, e⟩ := bridge_right hst (hd1 ha) b1 b2
      refine ⟨x, hx, ?_⟩
      have e' : (x:ℝ) / k = (d:ℝ) / k + (j:ℝ) / k := by rw [← add_div]; congr 1; exact_mod_cast e
      rw [ite_eq_left (by simp [ha, v0.le]), e', abs_lt]
      constructor <;> linarith
  · simp only [F14.Step.increment, F14.Step.child, F14.Step.side] at hs i1 i2 c1 c2 hr
    have j0 : 0 ≤ (runs.length:ℝ) / k := by positivity
    have e1 : (((runs.length:ℤ) - 2 : ℤ) : ℝ) / k = (runs.length:ℝ) / k - 2 * (1/k) := by push_cast; ring
    rw [e1] at i1 i2
    obtain ⟨v0, hL, hv⟩ : 0 < v ∧ L = lo ∧ v = P := by
      rcases hv with h | ⟨-, -, h⟩
      · exact h
      · linarith
    have r1 : δ * ((runs.length:ℝ) / k) ≤ P * δ + 3 * δ := by nlinarith
    have r0 : 0 ≤ δ * ((runs.length:ℝ) / k) := by positivity
    by_cases ha : a = 0
    · rw [ite_eq_left ha] at hs; subst hs
      have b1 : 0 < d := by
        have : (0:ℝ) < d := lt_of (by rw [zero_div]; linarith)
        exact_mod_cast this
      obtain ⟨x, hx, e⟩ := face_left hst (hd0 ha) b1.le hr (lt_of (by
        rw [show (2 * δ * (runs.length:ℝ) + 1) / k = 2 * (δ * ((runs.length:ℝ) / k)) + 1/k by ring,
          show ((runs.length:ℝ) - 1 - d) / k = (runs.length:ℝ) / k - 1/k - d/k by ring]
        linarith)) δ0.le
      refine ⟨x, hx, ?_⟩
      have e' : |(x:ℝ) / k - d / k| ≤ 4 * (δ * ((runs.length:ℝ) / k)) + 1/k := by
        rw [← sub_div, abs_div, abs_of_pos hk, show 4 * (δ * ((runs.length:ℝ) / k)) + 1/k = (4 * δ * runs.length + 1) / k by ring]
        exact div_le_div_of_nonneg_right e hk.le
      have e' := abs_le.1 e'
      rw [ite_eq_left (by simp [ha, v0]), abs_lt]
      constructor <;> linarith [e'.1, e'.2]
    · rw [ite_eq_right ha] at hs; subst hs
      have b1 : d + 1 < runs.length := by
        have : (d:ℝ) + 1 < runs.length := lt_of (by rw [add_div]; linarith)
        exact_mod_cast this
      obtain ⟨x, hx, e⟩ := face_right hst (hd1 ha) b1 hr (lt_of (by
        rw [show (2 * δ * (runs.length:ℝ)) / k = 2 * (δ * ((runs.length:ℝ) / k)) by ring]
        linarith)) δ0.le
      refine ⟨x, hx, ?_⟩
      have e' : |(x:ℝ) / k - ((runs.length:ℝ) / k - d / k)| ≤ 4 * (δ * ((runs.length:ℝ) / k)) := by
        rw [← sub_div, ← sub_div, abs_div, abs_of_pos hk, show 4 * (δ * ((runs.length:ℝ) / k)) = (4 * δ * runs.length) / k by ring]
        exact div_le_div_of_nonneg_right e hk.le
      have e' := abs_le.1 e'
      rw [ite_eq_right (by simp [ha, v0]), abs_lt]
      constructor <;> linarith [e'.1, e'.2]
end Step

/-! ### The aperture of a jump -/

/-- The low end of the heights of a jump. -/
def lowEnd (β : CriticalBranch) (a : Side) (t : ℝ≥0) : ℝ := min (sideLeft (branchPath β) a t) (sidePath (branchPath β) a t)

theorem low_pos {β : CriticalBranch} {c : S05.PinchDisk S05.D} {a : Side} (h : P489.IsJ β c a) (hc : c.positive = true) :
    lowEnd β a c.time = sideLeft (branchPath β) a c.time ∧ sidePath (branchPath β) a c.time = sideLeft (branchPath β) a c.time + c.perimeter := by
  have := h.posi hc
  have hp := h.jordan.1
  exact ⟨min_eq_left (by linarith), by linarith⟩

theorem low_neg {β : CriticalBranch} {c : S05.PinchDisk S05.D} {a : Side} (h : P489.IsJ β c a) (hc : c.positive = false) :
    lowEnd β a c.time = sidePath (branchPath β) a c.time ∧ sideLeft (branchPath β) a c.time = sidePath (branchPath β) a c.time + c.perimeter := by
  have := h.neg hc
  have hp := h.jordan.1
  exact ⟨min_eq_right (by linarith), by linarith⟩

/-- **The point `q` of the image of an aperture is the position with the height `q` over the low end.** -/
theorem place {β : CriticalBranch} (hb : LabelInput β) {c : S05.PinchDisk S05.D} {a : Side} (h : P489.IsJ β c a) {q : ℝ} (hq : q ∈ Icc 0 c.perimeter) :
    ∃ r ∈ Icc (bef β a c.time) (aft β a c.time), branchPoint β a r = c.image q ∧ ht β a r = lowEnd β a c.time + q := by
  have hp := h.jordan.1
  obtain ⟨b1, b2, b3⟩ := P228.aperture_bounds hb.1 h.jump
  have hx : q / c.perimeter ∈ Icc (0:ℝ) 1 := ⟨div_nonneg hq.1 hp.le, (div_le_one hp).2 hq.2⟩
  have e : q / c.perimeter * c.perimeter = q := div_mul_cancel₀ _ hp.ne'
  have hs : (if c.positive then q / c.perimeter else 1 - q / c.perimeter) ∈ Icc (0:ℝ) 1 := by
    split_ifs
    exacts [hx, ⟨by linarith [hx.2], by linarith [hx.1]⟩]
  refine ⟨P489.crd β a c.time (if c.positive then q / c.perimeter else 1 - q / c.perimeter), ?_, ?_, ?_⟩
  · unfold P489.crd
    constructor <;> nlinarith [hs.1, hs.2]
  · rw [P489.aperture_point hb h hs]
    congr 1
    split_ifs <;> linear_combination e
  · refine (P489.crd_height hb h hs).trans ?_
    rcases hc : c.positive with _ | _
    · obtain ⟨h1, h2⟩ := low_neg h hc
      rw [h1, h2]; simp only [Bool.false_eq_true, ite_false]; linear_combination e
    · obtain ⟨h1, h2⟩ := low_pos h hc
      rw [h1, h2]; simp only [ite_true]; linear_combination e

end CriticalFK.P2100
