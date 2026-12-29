import CriticalFK.P2259Far
import CriticalFK.P2180Plan

/-! P2259, part 2 (one sample): a jump consumes a slot of a passage at the place 0 exactly if the passage ends at the jump, in the same caller, and the jump is a bridge or a slice which holds the root of its ring (`meets_iff`). The condition on the root is made explicit (`holds_form`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2259
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1647 P2254
open P873 (IsCentral)
open P2261 (New fresh_top jump_pos)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}

/-- The slice of a ring on the side s holds the root: it starts at the start of the ring, or it stops at the stop. -/
def Rooted (m : MosaicMarks) (s : F14.Side) : MosaicRequest → Prop
  | .chunk _ _ t u => if s = .left then mosaicTime m t = 0 else mosaicTime m u = 1
  | _ => True

/-- `P1647.holds_fixed` with the condition written out. -/
theorem holds_form (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true) (hr : isRing r = true) {s : F14.Side}
    (hs : ∀ᶠ j in atTop, ∀ z e, jumpAt (p.finite j ω) (p.scale j) h m n i z e → ∃ runs, e.step = .face s runs) :
    ∀ᶠ j in atTop, ((pc p ω h m i r j).holdsRoot ↔ Rooted m s r) := by
  cases r with
  | face a ε => exact .of_forall fun j => by unfold MosaicPiece.holdsRoot; rw [request_eq]; rfl
  | chunk a ε t u =>
    have hv := E.set.legal.at hi
    have hθ : 0 ≤ mosaicTime m t ∧ mosaicTime m u ≤ 1 := by
      obtain ⟨j, hj⟩ := hv.exists
      have := hj.2.2.2
      rw [request_eq] at this
      exact ⟨this.2.2.2.2.2.1, this.2.2.2.2.2.2.1⟩
    have key : ∀ᶠ j in atTop, ∃ N : ℕ, ⌈1 / mosaicTime m t⌉₊ + 1 ≤ N ∧ ⌊(N : ℝ) * mosaicTime m t⌋₊ < ⌊(N : ℝ) * mosaicTime m u⌋₊ ∧ ⌊(N : ℝ) * mosaicTime m u⌋₊ ≤ N ∧
        ((pc p ω h m i (.chunk a ε t u) j).holdsRoot ↔
          ⌊(N : ℝ) * mosaicTime m t⌋₊ ≤ (if s = .left then 0 else N - 1) ∧ (if s = .left then 0 else N - 1) < ⌊(N : ℝ) * mosaicTime m u⌋₊) := by
      filter_upwards [jump_facts E hi ha hj, ring_big E hi ha hj (⌈1 / mosaicTime m t⌉₊ + 1), hv, hs] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ hb hv hs
      obtain ⟨runs, hst⟩ := hs z e h4
      have hN := hb z e s runs h4 hst
      have k0 : (mosaicTrace (p.finite j ω) a)[(pc p ω h m i (.chunk a ε t u) j).first]? = some e := by
        have ha' : a = n := ha
        rw [h7, ha']; exact h4.2
      obtain ⟨k1, k2⟩ := ring_outer hr hv k0 hst
      obtain ⟨-, e1, -, s1, runs1, -, -, -, k3, -, hs1, k4, k5, -⟩ := ring_read hr hv
      obtain rfl : e = e1 := by have := h6.symm.trans k3; simpa using this
      cases hst.symm.trans hs1
      simp only [cuts] at k1 k2
      refine ⟨runs.length, hN, by rw [← k1, ← k2]; exact k4, by rw [← k2]; exact k5, ?_⟩
      obtain ⟨-, k6⟩ := step_lengths h4.1 h4.2
      rw [← root_index hst (k6 s runs hst).2.2 (by omega), ← k1, ← k2]
      have k7 : (pc p ω h m i (.chunk a ε t u) j).panel = facePanel (p.finite j ω).2.1 z e := by
        unfold MosaicPiece.panel
        rw [request_eq, h5, h6]; rfl
      rw [← k7]
      unfold MosaicPiece.holdsRoot
      rw [request_eq]
    have pos : ∀ N : ℕ, ⌈1 / mosaicTime m t⌉₊ + 1 ≤ N → (⌊(N : ℝ) * mosaicTime m t⌋₊ = 0 ↔ mosaicTime m t = 0) := by
      intro N hN
      constructor
      · intro h1
        by_contra h2
        have h3 := lt_of_le_of_ne hθ.1 (Ne.symm h2)
        rw [Nat.floor_eq_zero] at h1
        have h4 : 1 / mosaicTime m t ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hN)
        rw [div_le_iff₀ h3] at h4
        linarith
      · intro h1; simp [h1]
    have stop : ∀ N : ℕ, 0 < N → (N ≤ ⌊(N : ℝ) * mosaicTime m u⌋₊ ↔ mosaicTime m u = 1) := by
      intro N hN
      have hN' : (0 : ℝ) < N := by exact_mod_cast hN
      constructor
      · intro h1
        refine le_antisymm hθ.2 (not_lt.1 fun h2 => ?_)
        rw [Nat.le_floor_iff' hN.ne'] at h1
        nlinarith
      · intro h1; simp [h1]
    refine key.mono fun j ⟨N, k1, k2, k3, k4⟩ => ?_
    rw [k4]
    by_cases h0 : s = .left
    · simp only [Rooted, h0, ite_true]
      rw [← pos N k1]
      omega
    · simp only [Rooted, h0, ite_false]
      rw [← stop N (by omega)]
      omega
  | _ => cases hr

/-- **What a jump consumes**: with the number 0 the active slot (under the condition g), and perhaps the paired one. -/
theorem jump_form (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (hj : r.isJump = true) {l : ℕ} (hl : l < 2) {G : Prop}
    (hG : isRing r = true → ∀ᶠ j in atTop, ((pc p ω h m i r j).holdsRoot ↔ G)) : ∃ (s : F14.Side) (g' : Prop), ∀ᶠ j in atTop, ∀ z,
      mosaicState (p.finite j ω) r.address (stp p ω h m r.address (.beforeJump i) j) = some z → ∀ v b, (v, b) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i, false, l) ↔
        b = 0 ∧ (((isRing r = true → G) ∧ v = z.frame.active) ∨ (g' ∧ (z.frame.sideList s)[sideLen (p.finite j ω) r.address (stp p ω h m r.address (.afterJump i) j) s + 1]? = some v)) := by
  have F := jump_facts E hi rfl hj
  have rd : ∀ j, chartInterface (p.finite j ω) (p.scale j) h m (i, false, l) = ((pc p ω h m i r j).inputs[l]?).getD [] := fun j => by rw [interface_eq _ _ hi]; rfl
  simp only [rd]
  by_cases hr : isRing r = true
  · have hg := hG hr
    obtain ⟨s, hs⟩ : ∃ s : F14.Side, ∀ {y : PalmSample} (z : PeelState (ST1.representative y.2.1.1.1)) L,
        ((z.freshSides L)[l]?).getD [] = (sideLabels z.frame s).filter fun a => a.1 ∉ L := by
      interval_cases l
      · exact ⟨.left, fun z L => rfl⟩
      · exact ⟨.right, fun z L => rfl⟩
    obtain ⟨s1, hs1⟩ := P1647.ring_side E hi rfl hj hr
    refine ⟨s, False, ?_⟩
    filter_upwards [F, hg, hs1, ring_big E hi rfl hj 2] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h8 h9 h10 z' hz' v b
    cases h4.1.symm.trans hz'
    obtain ⟨runs, hst⟩ := h9 z e h4
    obtain ⟨k1, -, -, k2⟩ := face_eats h1 h2 h4.1 h4.2 hst (h10 z e _ _ h4 hst)
    have : (pc p ω h m i r j).inputs = if (pc p ω h m i r j).holdsRoot then z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
      cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> (unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl)
    rw [this]
    simp only [hr, true_imp_iff, false_and, or_false]
    by_cases h11 : G
    · rw [ite_eq_left (h8.2 h11), hs, List.mem_filter, mem_sideLabels, decide_eq_true_iff]
      simp only [h11, true_and]
      constructor
      · rintro ⟨⟨rfl, h12⟩ | ⟨q, -, h12⟩, h13⟩
        · exact ⟨rfl, h12⟩
        · exact (h13 (List.mem_append_left _ (k2 _ _ _ h12))).elim
      · rintro ⟨rfl, rfl⟩; exact ⟨.inl ⟨rfl, rfl⟩, k1⟩
    · rw [ite_eq_right (fun h => h11 (h8.1 h))]
      simp [h11]
  · obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
      cases r with
      | bridge a ε => exact ⟨a, ε, rfl⟩
      | face => exact (hr rfl).elim
      | chunk => exact (hr rfl).elim
      | _ => cases hj
    have hstep : ∀ᶠ j in atTop, ∃ c z e s k, mosaicCaller (p.finite j ω) a = some c ∧ jumpAt (p.finite j ω) (p.scale j) h m a i z e ∧ e.step = .bridge s k := by
      filter_upwards [F, E.set.legal.at hi] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ hv
      obtain ⟨e1, -, -, k1, -, k2, -⟩ := bridge_dart hv
      have k3 : (mosaicTrace (p.finite j ω) a)[(pc p ω h m i (.bridge a ε) j).first]? = some e := by
        rw [h7]; exact h4.2
      cases k3.symm.trans k1
      cases hs : e.step with
      | bridge s k => exact ⟨c, z, e, s, k, h1, h4, hs⟩
      | face s runs => exact (k2 s runs hs).elim
    obtain ⟨s1, hs1⟩ := bridge_side E.set hi rfl hj hstep (F.mono fun j ⟨_, _, _, _, _, h3, _⟩ => h3)
    obtain ⟨s, hs⟩ : ∃ s : F14.Side, ∀ {y : PalmSample} (z : PeelState (ST1.representative y.2.1.1.1)) L,
        (((z.freshSides L).map fun l => l.map fun a => (a.1, 0))[l]?).getD [] = ((sideLabels z.frame s).filter fun a => a.1 ∉ L).map fun a => (a.1, 0) := by
      interval_cases l
      · exact ⟨.left, fun z L => rfl⟩
      · exact ⟨.right, fun z L => rfl⟩
    refine ⟨s, s = s1, ?_⟩
    filter_upwards [F, hs1] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ h9 z' hz' v b
    cases h4.1.symm.trans hz'
    obtain ⟨q, hst⟩ := h9 z e h4
    obtain ⟨k1, -, -, k2⟩ := bridge_eats h1 h2 h4.1 h4.2 hst
    obtain ⟨-, -, -, -, -, h10⟩ := step_data h1 h4.2
    have h8 : (pc p ω h m i (.bridge a ε) j).inputs = (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
      unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl
    rw [h8, hs, stp, after_eq h3, sideLen_eq h10, List.mem_map]
    constructor
    · rintro ⟨⟨v', d⟩, h11, h12⟩
      cases h12
      refine ⟨rfl, ?_⟩
      rw [List.mem_filter, mem_sideLabels, decide_eq_true_iff] at h11
      rcases h11 with ⟨⟨-, h11⟩ | ⟨q', -, h11⟩, h13⟩
      · exact .inl ⟨fun h => (hr h).elim, h11⟩
      · obtain ⟨rfl, rfl⟩ := (k2 _ _ _ h11).1 h13
        exact .inr ⟨rfl, h11⟩
    · rintro ⟨rfl, ⟨-, rfl⟩ | ⟨rfl, h11⟩⟩
      · refine ⟨(z.frame.active, 0), ?_, rfl⟩
        rw [List.mem_filter, mem_sideLabels, decide_eq_true_iff]
        exact ⟨.inl ⟨rfl, rfl⟩, k1⟩
      · have h12 := (List.getElem?_eq_some_iff.1 h11).1
        refine ⟨(v, (z.frame.sideList s).length - ((e.after.frame.sideList s).length + 1)), ?_, rfl⟩
        rw [List.mem_filter, mem_sideLabels, decide_eq_true_iff]
        exact ⟨.inr ⟨_, by omega, h11⟩, (k2 _ _ _ h11).2 ⟨rfl, rfl⟩⟩

/-- **The place 0.** -/
theorem meets_iff (E : Gen p ω h m) (N : New p ω h m) {i i' : ℕ} {t u : MosaicTime} (hi : (mosaicRequests h)[i]? = some (.sweep n t u)) {r' : MosaicRequest}
    (hi' : (mosaicRequests h)[i']? = some r') (hj' : r'.isJump = true) {k l : ℕ} (hk : k < 2) (hl : l < 2) {G : Prop}
    (hG : isRing r' = true → ∀ᶠ j in atTop, ((pc p ω h m i' r' j).holdsRoot ↔ G)) :
    P2180.Meets p.scale (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i, true, k)) (fun j => chartInterface (p.finite j ω) (p.scale j) h m (i', false, l)) 0 ↔
      (r'.address = n ∧ ∀ᶠ j in atTop, stp p ω h m n u j = stp p ω h m n (.beforeJump i') j) ∧ (isRing r' = true → G) := by
  obtain ⟨s0, hs0⟩ : ∃ s0, ∀ x P, chartInterface x P h m (i, true, k) = newLabels x P h m n t u s0 := by
    rcases source_eq (m := m) hi k with h1 | h1
    · exact h1
    · have e : ∀ x P, chartInterface x P h m (i,true,k) = ((match mosaicState x n (requestStep x P (mosaicRequests h) m n t), mosaicState x n (requestStep x P (mosaicRequests h) m n u) with
          | some z, some w => w.freshSides z.disk.boundary
          | _, _ => [])[k]?).getD [] := fun x P => by rw [interface_eq x P hi]; rfl
      refine ⟨if k = 0 then .left else .right, fun x P => ?_⟩
      rw [e, newLabels]
      interval_cases k <;> cases mosaicState x n (requestStep x P (mosaicRequests h) m n t) <;> cases mosaicState x n (requestStep x P (mosaicRequests h) m n u) <;> rfl
  simp only [hs0]
  obtain ⟨s, g', hT⟩ := jump_form E.env hi' hj' hl hG
  have F := jump_facts E.env hi' rfl hj'
  constructor
  · rintro ⟨d, hd, hc⟩
    have A := paired_far E hi s0 hi' hj' s hd
    have K : ∃ᶠ j in atTop, ∃ z, mosaicState (p.finite j ω) r'.address (stp p ω h m r'.address (.beforeJump i') j) = some z ∧ z.frame.active ∈ Lb (made p ω h m n t u s0 j) ∧ (isRing r' = true → G) := by
      refine Eventually.frequently ?_
      filter_upwards [hc, hT, A, F] with j ⟨v, k1, k2⟩ k3 k4 ⟨c, z, e, _, _, _, h4, _⟩
      rcases ((k3 z h4.1 v 0).1 k2).2 with ⟨k5, k6⟩ | ⟨-, k5⟩
      · exact ⟨z, h4.1, k6 ▸ List.mem_map.2 ⟨_, k1, rfl⟩, k5⟩
      · exact (k4 z v h4.1 k5 k1).elim
    refine ⟨?_, ?_⟩
    · rcases active_off E hi s0 hi' hj' N with h1 | h1
      · exact h1
      · obtain ⟨j, ⟨z, k1, k2, -⟩, k3⟩ := (K.and_eventually h1).exists
        exact (k3 z k1 k2).elim
    · obtain ⟨j, z, -, -, k3⟩ := K.exists
      exact k3
  · rintro ⟨⟨rfl, h1⟩, g⟩
    refine ⟨fun _ => 0, by simp, ?_⟩
    have ct : IsCut h r'.address t := .sweep_first (List.mem_of_getElem? hi)
    filter_upwards [hT, F, h1, fresh_top E.env hi' rfl hj' N ct, sweep_states E.env hi] with j k3 ⟨c, z, e, _, _, _, h4, _⟩ h5 h6 ⟨c', y, w, q1, q2, q3, q4, q5⟩
    refine ⟨z.frame.active, ?_, (k3 z h4.1 _ 0).2 ⟨rfl, .inl ⟨g, rfl⟩⟩⟩
    have e1 : w = z := by
      rw [h5] at q4
      exact Option.some.inj (q4.symm.trans h4.1)
    subst e1
    rw [newLabels_eq q3 q4, List.mem_filter, mem_sideLabels]
    exact ⟨.inl ⟨rfl, rfl⟩, by simpa using h6 (h5 ▸ q5) y w q3 h4.1⟩

end CriticalFK.P2259
