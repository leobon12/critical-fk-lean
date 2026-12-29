import CriticalFK.P2263Chain
import CriticalFK.P2257Jump

/-! P2269, part 3: the exact lists which a requested jump consumes (`jump_lists`): the active slot with the number 0 in both lists (a bridge, or the slice of a ring at its root), and for a bridge the paired slot, with the number 0, in the list of its side. From the proof of `P1647Jump.use_all_jump`. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2269
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647
open P2254 (lw)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}

/-- The side whose list has the number k. -/
def sd (k : ℕ) : F14.Side := if k = 0 then .left else .right

theorem jump_lists (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true) :
    ∃ (g b : Prop) (s : F14.Side), ∀ᶠ j in atTop, ∃ c z e, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
      jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧ (∀ s', lw p ω h m n s' (.afterJump i) (.afterJump i) j = (e.after.frame.sideList s').length) ∧
      ∀ k < 2, ∀ v b', (v, b') ∈ chartInterface (p.finite j ω) (p.scale j) h m (i, false, k) ↔ b' = 0 ∧
        ((g ∧ v = z.frame.active) ∨ (b ∧ sd k = s ∧ (z.frame.sideList s)[(e.after.frame.sideList s).length + 1]? = some v)) := by
  have F : ∀ᶠ j in atTop, ∃ c z e, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧
      jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧ (pc p ω h m i r j).before = some z ∧ (pc p ω h m i r j).events = [e] ∧
      (pc p ω h m i r j).first = stp p ω h m n (.beforeJump i) j ∧ (∀ s', lw p ω h m n s' (.afterJump i) (.afterJump i) j = (e.after.frame.sideList s').length) := by
    filter_upwards [jump_facts E hi ha hj] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩
    obtain ⟨-, -, -, -, -, h10⟩ := step_data h1 h4.2
    refine ⟨c, z, e, h1, h2, h4, h5, h6, h7, fun s' => ?_⟩
    rw [P2263.lw_len, stp, after_eq h3, sideLen_eq h10]
  have hs : ∀ k < 2, ∀ {y : PalmSample} (z : PeelState (ST1.representative y.2.1.1.1)) L, ((z.freshSides L)[k]?).getD [] = (sideLabels z.frame (sd k)).filter fun a => a.1 ∉ L := by
    intro k hk y z L
    interval_cases k <;> rfl
  by_cases hr : isRing r = true
  · obtain ⟨g, hg⟩ := holds_fixed E hi ha hj hr
    obtain ⟨s1, hs1⟩ := ring_side E hi ha hj hr
    refine ⟨g, False, s1, ?_⟩
    filter_upwards [F, hg, hs1, ring_big E hi ha hj 2] with j ⟨c, z, e, h1, h2, h4, h5, h6, h7, h7'⟩ h8 h9 h10
    refine ⟨c, z, e, h1, h2, h4, h7', fun k hk v b => ?_⟩
    have : (pc p ω h m i r j).inputs = if (pc p ω h m i r j).holdsRoot then z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
      cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> (unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl)
    obtain ⟨runs, hst⟩ := h9 z e h4
    obtain ⟨k1, -, -, k2⟩ := face_eats h1 h2 h4.1 h4.2 hst (h10 z e _ _ h4 hst)
    rw [interface_eq _ _ hi]
    change (v, b) ∈ ((pc p ω h m i r j).inputs[k]?).getD [] ↔ _
    rw [this]
    simp only [false_and, or_false]
    by_cases h11 : g
    · rw [ite_eq_left (h8.2 h11), hs k hk, List.mem_filter, mem_sideLabels, decide_eq_true_iff]
      simp only [h11, true_and]
      constructor
      · rintro ⟨⟨rfl, h12⟩ | ⟨q, -, h12⟩, h13⟩
        · exact ⟨rfl, h12⟩
        · exact (h13 (List.mem_append_left _ (k2 _ _ _ h12))).elim
      · rintro ⟨rfl, rfl⟩; exact ⟨.inl ⟨rfl, rfl⟩, k1⟩
    · rw [ite_eq_right (fun h => h11 (h8.1 h))]; simp [h11]
  · obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
      cases r with
      | bridge a ε => exact ⟨a, ε, rfl⟩
      | face => exact (hr rfl).elim
      | chunk => exact (hr rfl).elim
      | _ => cases hj
    have hstep : ∀ᶠ j in atTop, ∃ c z e s k, mosaicCaller (p.finite j ω) n = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧ e.step = .bridge s k := by
      filter_upwards [F, E.set.legal.at hi] with j ⟨c, z, e, h1, h2, h4, h5, h6, h7, _⟩ hv
      obtain ⟨e1, -, -, k1, -, k2, -⟩ := bridge_dart hv
      have k3 : (mosaicTrace (p.finite j ω) a)[(pc p ω h m i (.bridge a ε) j).first]? = some e := by
        have ha' : a = n := ha
        rw [h7, ha']; exact h4.2
      cases k3.symm.trans k1
      cases hs : e.step with
      | bridge s k => exact ⟨c, z, e, s, k, h1, h4, hs⟩
      | face s runs => exact (k2 s runs hs).elim
    obtain ⟨s1, hs1⟩ := bridge_side E.set hi ha hj hstep ((jump_facts E hi ha hj).mono fun j ⟨_, _, _, _, _, h3, _⟩ => h3)
    refine ⟨True, True, s1, ?_⟩
    filter_upwards [F, hs1] with j ⟨c, z, e, h1, h2, h4, h5, h6, h7, h7'⟩ h9
    refine ⟨c, z, e, h1, h2, h4, h7', fun k hk v b => ?_⟩
    obtain ⟨q, hst⟩ := h9 z e h4
    obtain ⟨k1, -, -, k2⟩ := bridge_eats h1 h2 h4.1 h4.2 hst
    have : (pc p ω h m i (.bridge a ε) j).inputs = (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
      unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl
    rw [interface_eq _ _ hi]
    change (v, b) ∈ ((pc p ω h m i (.bridge a ε) j).inputs[k]?).getD [] ↔ _
    have hm : ∀ (L : List (List (ℕ × ℕ))) (f : List (ℕ × ℕ) → List (ℕ × ℕ)), f [] = [] → ((L.map f)[k]?).getD [] = f ((L[k]?).getD []) := by
      intro L f hf
      rw [List.getElem?_map]; cases L[k]? <;> simp [hf]
    rw [this, hm _ _ rfl, hs k hk, List.mem_map]
    simp only [true_and]
    constructor
    · rintro ⟨⟨v', d⟩, h11, h12⟩
      cases h12
      refine ⟨rfl, ?_⟩
      obtain ⟨h13, h14⟩ := List.mem_filter.1 h11
      have h14 : v' ∉ e.after.disk.boundary ++ e.child.boundary := by simpa using h14
      rcases mem_sideLabels.1 h13 with ⟨-, h15⟩ | ⟨q', -, h15⟩
      · exact .inl h15
      · obtain ⟨h16, rfl⟩ := (k2 _ _ _ h15).1 h14
        exact .inr ⟨h16, h16 ▸ h15⟩
    · rintro ⟨rfl, rfl | ⟨h12, h13⟩⟩
      · exact ⟨(z.frame.active, 0), List.mem_filter.2 ⟨mem_sideLabels.2 (.inl ⟨rfl, rfl⟩), by simpa using k1⟩, rfl⟩
      · have h14 := (List.getElem?_eq_some_iff.1 h13).1
        exact ⟨(v, (z.frame.sideList (sd k)).length - ((e.after.frame.sideList s1).length + 1)), List.mem_filter.2 ⟨mem_sideLabels.2 (.inr ⟨_, by rw [h12]; omega, h12 ▸ h13⟩),
          decide_eq_true ((k2 s1 _ _ h13).2 ⟨rfl, rfl⟩)⟩, rfl⟩

end CriticalFK.P2269
#print axioms CriticalFK.P2269.jump_lists
