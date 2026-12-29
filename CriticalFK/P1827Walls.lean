import CriticalFK.P1827Limit
import CriticalFK.P705Parity

/-! P1827: two walls with nothing between them face each other with data which are equal modulo 4 height gaps. So the sides
with datum 0 modulo 4 are a colouring with the alternation rule. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1827
open S10 P705

/-- One of the two sides of a wall has datum 0 modulo 4, the other has datum 2. -/
theorem zero4_opp {W : S10.Wall} (hW : WallParity false W) (s : Side) : Zero4 (W.datum s) ↔ ¬ Zero4 (W.datum s.opp) := by
  obtain ⟨a, ha⟩ := datum_even hW s.opp
  rcases P357.datum_opp W s with h | h
  · rw [h, ha, show ((2 * a : ℤ):ℝ) * heightGap + P357.g2 = ((2 * a + 2 : ℤ):ℝ) * heightGap by
      unfold P357.g2; push_cast; ring, zero4_int, zero4_int]
    omega
  · rw [h, ha, show ((2 * a : ℤ):ℝ) * heightGap - P357.g2 = ((2 * a - 2 : ℤ):ℝ) * heightGap by
      unfold P357.g2; push_cast; ring, zero4_int, zero4_int]
    omega

/-- **Facing sides agree modulo 4.** -/
theorem facing_datum {J : AuxiliaryField} (hJ : P209.Nice J) {V X : S10.Wall} {t s : Side} (hV : Occurs (walls false J) V)
    (hX : Occurs (walls false J) X) (hne : V.loop ≠ X.loop) (hXV : X.loop.trace ⊆ V.side t) (hVX : V.loop.trace ⊆ X.side s)
    (hb : ∀ Y, Occurs (walls false J) Y → Y.loop ≠ V.loop → Y.loop ≠ X.loop → ¬ Cuts Y.loop V.loop X.loop) :
    Zero4 (V.datum t) ↔ Zero4 (X.datum s) := by
  have hS := hJ.valid false
  have val {Y : S10.Wall} (h : Occurs (walls false J) Y) := (hS.1 Y h).1
  have TV := P209.sides (val hV) t
  have TX := P209.sides (val hX) s
  have dXs : Disjoint (X.side s.opp) V.loop.trace := (TX.disj.mono_left hVX).symm
  -- the far side of X lies in the side of V
  have hsub : X.side s.opp ⊆ V.side t := by
    refine (TV.side_of TX.connB.isPreconnected dXs).resolve_right fun h => ?_
    obtain ⟨x, hx⟩ := (P209.simple_trace_nontrivial (val hX).1).nonempty
    have h1 : x ∈ closure (V.side t.opp) := closure_mono h (TX.clB hx)
    exact (disjoint_left.1 (TV.disj.symm.closure_left TV.openA) h1) (hXV hx)
  obtain ⟨Y, v, hY, hYs⟩ := P209.exists_edge hS hV (t := t) (V := X) (u := s.opp) ⟨hX, hne.symm, hsub⟩
  have hYV : Y.loop ≠ V.loop := hY.1.2.1
  have TY := P209.sides (val hY.1.1) v
  -- it is X itself
  have hYX : Y.loop = X.loop := by
    by_contra hc
    refine hb Y hY.1.1 hYV hc fun p hp q hq hj => ?_
    have h1 : X.loop.trace ⊆ Y.side v := by
      intro x hx
      have h2 : x ∈ closure (Y.side v) := closure_mono hYs (TX.clB hx)
      by_contra h3
      have h4 : x ∈ Y.side v.opp := by
        have : x ∈ Y.loop.traceᶜ := fun h => (hS.2.2.2 Y X hY.1.1 hX hc).le_bot ⟨h, hx⟩
        exact ((TY.union ▸ this : x ∈ Y.side v ∪ Y.side v.opp)).resolve_left h3
      exact (disjoint_left.1 (TY.disj.closure_left TY.openB) h2) h4
    have h5 : V.loop.trace ⊆ Y.side v.opp := by
      intro x hx
      have : x ∈ Y.loop.traceᶜ := fun h => (hS.2.2.2 Y V hY.1.1 hV hYV).le_bot ⟨h, hx⟩
      refine ((TY.union ▸ this : x ∈ Y.side v ∪ Y.side v.opp)).resolve_left fun h => ?_
      exact P209.side_sub V t (hY.1.2.2 h) hx
    have h6 : q ∈ connectedComponentIn Y.loop.traceᶜ p := hj
    rw [side_component (val hY.1.1) (h5 hp)] at h6
    exact TY.disj.le_bot ⟨h1 hq, h6⟩
  obtain rfl := P357.occ_eq hS hY.1.1 hX hYX
  have hv : v = s.opp := by
    rcases P209.side_cases s.opp v with h | h
    · exact h
    · subst h
      obtain ⟨x, hx⟩ := TX.connB.nonempty
      have := hYs hx
      rw [P209.opp_opp] at this
      exact (TX.disj.le_bot ⟨this, hx⟩).elim
  subst hv
  obtain ⟨z, hz⟩ : ∃ z : ℂ, pt z ∈ Y.side s.opp := by
    obtain ⟨n, hn⟩ := P209.exists_rp (P209.side_open (val hX) s.opp) TX.connB.nonempty
    exact ⟨_, hn⟩
  have h1 := P209.label_edge hJ hV t hY hz
  have h2 := P209.label_values hJ hV t (z := z) ⟨Y, _, hY.1, hz⟩
  obtain ⟨j, hj⟩ := (P209.gap_spec hJ hV hX).1
  rw [h1, hj] at h2
  obtain ⟨a, ha⟩ := datum_even (hS.1 V hV).2.1 t
  obtain ⟨b, hb'⟩ := datum_even (hS.1 Y hX).2.1 s.opp
  rw [zero4_opp (hS.1 Y hX).2.1 s, ha, hb', zero4_int, zero4_int]
  have h0 := P705.heightGap_pos
  rw [ha, hb'] at h2
  unfold commonPeriod at h2
  have key : 2 * b + j * 4 = 2 * a - 2 ∨ 2 * b + j * 4 = 2 * a + 2 := by
    rcases h2 with h2 | h2
    · left
      have : ((2 * b + j * 4 : ℤ):ℝ) = ((2 * a - 2 : ℤ):ℝ) := mul_right_cancel₀ h0.ne' (by push_cast at h2 ⊢; linarith)
      exact_mod_cast this
    · right
      have : ((2 * b + j * 4 : ℤ):ℝ) = ((2 * a + 2 : ℤ):ℝ) := mul_right_cancel₀ h0.ne' (by push_cast at h2 ⊢; linarith)
      exact_mod_cast this
  omega

end CriticalFK.P1827
#print axioms CriticalFK.P1827.facing_datum
