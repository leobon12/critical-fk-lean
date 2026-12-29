import CriticalFK.P2180All

/-! P2257, part 2: what a jump consumes of the labels of a passage. All has the number 0 (`jump_reads`): the active slot before the jump, and for a bridge the paired slot. The active slot is a new one unless the passage ends at the jump (`fresh_active`, `active_off`),
and then the paired slot has the size of the jump as its number, which goes to infinity (`bridge_large`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2257
open I01 S08 P799 P961 P965 P1645 P872 P865 P1514 P1153 P1374 P1647
open P873 (IsCentral)
open P1644 (Set3 Cut cut_all low_mn num len)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n' : S12.Address} {h : ℕ}

/-- The length of a bridge at a jump goes to infinity. -/
theorem bridge_size (g : Base p ω) {a v} (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a)
    {τ : ℝ≥0} (h0 : G (path v) τ ≠ 0) {I : ℕ → ℕ} (hI : At p ω a v I τ) (N : ℕ) :
    ∀ᶠ j in atTop, ∀ (e : PeelEvent (ST1.representative (p.finite j ω).2.1.1.1)) s q, (mosaicTrace (p.finite j ω) n)[I j]? = some e → e.step = .bridge s q → N ≤ q := by
  have hp := abs_pos.2 h0
  have hq : 0 < |G (path v) τ| / 2 := by positivity
  filter_upwards [hI.size g hv hq, hf, g.scale.eventually_gt_atTop 0, (g.scale.const_mul_atTop hq).eventually_ge_atTop (N : ℝ)] with j h1 h3 h4 h5 e s q he hs
  rw [P1374.trace_same h3] at he
  have h6 := (abs_le.1 (h1 e he)).1
  have h8 : |G (path v) τ| / 2 ≤ (stepSize e.step : ℝ) / p.scale j := by linarith
  rw [le_div_iff₀ h4] at h8
  simp only [hs, stepSize] at h8
  exact_mod_cast h5.trans h8

section jump
variable (E : Env p ω h m) {i : ℕ} {r : MosaicRequest} (hi : (mosaicRequests h)[i]? = some r) (ha : r.address = n) (hj : r.isJump = true)
include E hi ha hj

/-- The jump step is the image of a jump time of the limit path. -/
theorem jump_time : ∃ a v I τ, (p.limit ω).tree a = .inr v ∧ P873.Follows p ω n a ∧ G (path v) τ ≠ 0 ∧ At p ω a v I τ ∧ P1374.End p ω a v I τ ∧ ∀ᶠ j in atTop, stp p ω h m n (.beforeJump i) j = I j := by
  have T := typ_of E.set
  have hnc : ¬ IsCentral r := by rintro ⟨_, _, rfl⟩; cases hj
  obtain ⟨a, v, hv, hf⟩ := node_of T (ha ▸ named_of_occurs (occurs_of hi hnc))
  obtain ⟨f, s, F⟩ := lab_ends T hv hf (u := .first i) ⟨r, hi, ha, .inr (.inl hj)⟩
  obtain ⟨h0, hI⟩ := F.jump (.inl ⟨i, r, rfl, hi, hj⟩)
  refine ⟨a, v, f, s, hv, hf, h0, hI, F.isEnd, ?_⟩
  filter_upwards [F.eq, jump_facts E hi ha hj] with j k2 ⟨_, _, _, _, _, _, _, _, _, k3⟩
  rw [← k2, P1514.val, firstAt_eq hi]; exact k3.symm

theorem bridge_large (N : ℕ) : ∀ᶠ j in atTop, ∀ z e s q, jumpAt (p.finite j ω) (p.scale j) h m n i z e → e.step = .bridge s q → N ≤ q := by
  obtain ⟨a, v, I, τ, hv, hf, h0, hI, -, e1⟩ := jump_time E hi ha hj
  filter_upwards [bridge_size E.set.ready.base hv hf h0 hI N, e1] with j k1 k2 z e s q k3 k4
  exact k1 e s q (by rw [← k2]; exact k3.2) k4

/-- **What a jump consumes.** -/
theorem jump_reads (k : ℕ) : ∀ᶠ j in atTop, ∃ c z e, mosaicCaller (p.finite j ω) n = some c ∧ 0 < (mosaicTrace (p.finite j ω) n).length ∧ jumpAt (p.finite j ω) (p.scale j) h m n i z e ∧
    ∀ v b, (v,b) ∈ chartInterface (p.finite j ω) (p.scale j) h m (i,false,k) → b = 0 ∧ (v = z.frame.active ∨ ∃ s q, e.step = .bridge s q ∧ (z.frame.sideList s)[(e.after.frame.sideList s).length + 1]? = some v) := by
  filter_upwards [jump_facts E hi ha hj, ring_big E hi ha hj 2, E.set.legal.at hi] with j ⟨c, z, e, h1, h2, h3, h4, h5, h6, h7⟩ hb hV
  refine ⟨c, z, e, h1, h2, h4, fun v b hv => ?_⟩
  obtain ⟨z', h8, hpe, -⟩ := step_data h1 h4.2
  cases h4.1.symm.trans h8
  -- a slot of a side which the jump removes
  have side : ∀ {s d}, (v,d) ∈ sideLabels z.frame s → v ∉ e.after.disk.boundary ++ e.child.boundary → (d = 0 ∧ v = z.frame.active) ∨ ∃ s q, e.step = .bridge s q ∧ (z.frame.sideList s)[(e.after.frame.sideList s).length + 1]? = some v := by
    intro s d k1 k2
    rcases mem_sideLabels.1 k1 with k3 | ⟨q, -, k3⟩
    · exact .inl k3
    · refine .inr ?_
      cases hs : e.step with
      | bridge s1 q1 =>
        obtain ⟨rfl, rfl⟩ := ((bridge_eats h1 h2 h4.1 h4.2 hs).2.2.2 _ _ _ k3).1 k2
        exact ⟨_, _, rfl, k3⟩
      | face s1 runs => exact (k2 (List.mem_append_left _ ((face_eats h1 h2 h4.1 h4.2 hs (hb z e _ _ h4 hs)).2.2.2 _ _ _ k3))).elim
  have mem : ∀ {L : List ℕ} {d}, (v,d) ∈ ((z.freshSides L)[k]?).getD [] → ∃ s, (v,d) ∈ sideLabels z.frame s ∧ v ∉ L := by
    intro L d hd
    cases hk : (z.freshSides L)[k]? with
    | none => rw [hk] at hd; cases hd
    | some l =>
      rw [hk] at hd
      obtain ⟨s, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hk)
      obtain ⟨k1, k2⟩ := List.mem_filter.1 hd
      exact ⟨_, k1, by simpa using k2⟩
  rw [interface_eq _ _ hi] at hv
  by_cases hr : isRing r = true
  · have : (pc p ω h m i r j).inputs = if (pc p ω h m i r j).holdsRoot then z.freshSides (e.after.disk.boundary ++ e.child.boundary) else [] := by
      cases r <;> simp only [isRing, Bool.false_eq_true] at hr <;> (unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl)
    change (v,b) ∈ ((pc p ω h m i r j).inputs[k]?).getD [] at hv
    rw [this] at hv
    split_ifs at hv
    · obtain ⟨s, k1, k2⟩ := mem hv
      rcases side k1 k2 with k3 | ⟨s1, q, k3, -⟩
      · exact ⟨k3.1, .inl k3.2⟩
      · obtain ⟨s2, runs, k4⟩ : ∃ s runs, e.step = .face s runs := by
          obtain ⟨-, e1, -, s, runs, -, -, -, k1, -, hs, -⟩ := ring_read hr hV
          obtain rfl : e = e1 := by have := h6.symm.trans k1; simpa using this
          exact ⟨s, runs, hs⟩
        rw [k3] at k4; cases k4
    · cases hv
  · obtain ⟨a, ε, rfl⟩ : ∃ a ε, r = .bridge a ε := by
      cases r with
      | bridge a ε => exact ⟨a, ε, rfl⟩
      | face => exact (hr rfl).elim
      | chunk => exact (hr rfl).elim
      | _ => cases hj
    have : (pc p ω h m i (.bridge a ε) j).inputs = (z.freshSides (e.after.disk.boundary ++ e.child.boundary)).map fun l => l.map fun a => (a.1, 0) := by
      unfold MosaicPiece.inputs; rw [request_eq, h5, h6]; rfl
    change (v,b) ∈ ((pc p ω h m i (.bridge a ε) j).inputs[k]?).getD [] at hv
    rw [this, List.getElem?_map] at hv
    cases hk : (z.freshSides (e.after.disk.boundary ++ e.child.boundary))[k]? with
    | none => rw [hk] at hv; cases hv
    | some l =>
      rw [hk] at hv
      obtain ⟨⟨v', d⟩, k1, k2⟩ := List.mem_map.1 hv
      cases k2
      obtain ⟨s, k3, k4⟩ := mem (d := d) (by rw [hk]; exact k1)
      exact ⟨rfl, (side k3 k4).imp And.right id⟩

/-- **The active slot before a jump is new** compared with any earlier cut. -/
theorem fresh_active (S : Set3 p ω m) {t : MosaicTime} (ht : IsCut h n t) (hlt : ∀ᶠ j in atTop, stp p ω h m n t j < stp p ω h m n (.beforeJump i) j) :
    ∀ᶠ j in atTop, ∀ z y, mosaicState (p.finite j ω) n (stp p ω h m n t j) = some z → mosaicState (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) = some y → y.frame.active ∉ z.disk.boundary := by
  have g := S.ready.base
  obtain ⟨a, v, I, τ, hv, hf, h0, hI, hE, e0⟩ := jump_time E hi ha hj
  have hc' : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c := (jump_facts E hi ha hj).mono fun j ⟨c, _, _, h1, _⟩ => ⟨c, h1⟩
  have hV := E.adm.mono fun j hj => hj.2.1
  obtain ⟨f, x, C, e⟩ := cut_all S hv hf hc' hV ht
  obtain ⟨f', y, C', e'⟩ := cut_all S hv hf hc' hV (.before hi ha hj)
  have ho : ∀ᶠ j in atTop, f j < f' j := by
    filter_upwards [hlt, e, e'] with j r1 r2 r3
    rw [stp, stp, r2.1, r3.1] at r1; exact r1
  have key : ∀ s, ¬ ∃ᶠ j in atTop, P1647.Rec p ω a f f' s j := by
    intro s hr
    obtain ⟨I', h0', hI', k1, -⟩ := rec_jump g hv (S.fine a v hv) C C' ho s hr
    have k2 : ∀ᶠ j in atTop, f' j = I j := by filter_upwards [e', e0] with j r1 r2; rw [← r1.1]; exact r2
    obtain rfl := same_time g hv C'.fin hE k2
    obtain ⟨j, q1, q2, q3⟩ := (k1.and (k2.and (hI'.same g hv hI))).exists
    omega
  filter_upwards [ho, hc', hf, e, e', not_frequently.1 (key 0), not_frequently.1 (key 1)] with j r1 ⟨c, r0⟩ rf r2 r3 q0 q1 z1 w1 h1 h2 hm
  rw [stp, r2.1] at h1; rw [stp, r3.1] at h2
  obtain ⟨k, hk⟩ : ∃ k, f' j = k + 1 := ⟨f' j - 1, by omega⟩
  have hpos : 0 < (mosaicTrace (p.finite j ω) n).length := by omega
  obtain ⟨s, h3⟩ := top_old r0 hpos r1 h1 h2 hm
  have hrec : P1647.Rec p ω a f f' (num s) j := by
    intro i i1 i2
    have q := top_low r0 hpos (l := f j) (k := k) (by omega) h1 (hk ▸ h2) h3
    have q' := q.trans_le (low_le (x := p.finite j ω) (n := n) i1 (show i ≤ k by omega) s)
    rw [← sideLen_eq h2, P1644.sideLen_eq r0 rf (by omega), P1644.sideLen_eq r0 rf (by omega)] at q'
    exact q'
  cases s with
  | left => exact q0 hrec
  | right => exact q1 hrec

/-- A designated jump comes after the start. -/
theorem jump_pos : ∀ᶠ j in atTop, stp p ω h m n .start j < stp p ω h m n (.beforeJump i) j := by
  obtain ⟨a, v, I, τ, hv, hf, h0, hI, hE, e0⟩ := jump_time E hi ha hj
  have hτ : 0 < τ := pos_iff_ne_zero.2 (by rintro rfl; exact h0 (G_zero _))
  have hs : P1374.End p ω a v (fun _ => 0) 0 := .inl ⟨G_zero _, fun j => by simp⟩
  filter_upwards [lt_end E.set.ready.base hv hs hE hτ, e0] with j h1 h2
  rw [h2]; exact h1
end jump
end CriticalFK.P2257
