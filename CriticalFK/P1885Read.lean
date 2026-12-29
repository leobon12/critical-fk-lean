import CriticalFK.P1885Defs
import CriticalFK.P1884Start

/-! P1885: where the ends of the consumer interfaces of a caller stand (`Pl`, `place_of`): active slot, lowest slot which a sweep takes, paired slot of a bridge, target, lowest slot of the
right side; for a fresh disk retained at its birth the first and the last slot of the rim. One sample. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1885
open I01 S08 P866 P1649 P872 P873 P1514 P1801 P1884
open P965 (allEnds endOf sideLen low)
open P1800 (labels labels_mem port_mem)
open P1793 (sd)
open P865 (firstAt firstAt_eq request_eq adm_of isRing ring_jump)

variable {c : FiniteChartCode}

/-- The place of an end of a consumer interface on its caller. -/
inductive Pl (A : Smp c) (n : S12.Address) (e : ℕ) : Prop
  | act {i r} (h : Work c A.x i r n) (hA : IsA A.x n (A.T i) e)
  | low {i r k} (h : Op c n i r) (hr : r.isSweep = true ∨ isRing r = true) (hk : k = 0 ∨ k = 1) (h1 : On A.x n (A.T i) (sd k) (low A.x n (A.T i) (A.U i) (sd k)) e)
      (h2 : ¬ Bd A.x n (A.U i) e)
  | tip {i r k u} (h : Op c n i r) (hr : r.isSweep = true ∨ isRing r = true) (hk : k = 0 ∨ k = 1) (h1 : On A.x n (A.T i) (sd k) (sideLen A.x n (A.U i) (sd k) + 1) e)
      (h2 : On A.x n (A.T i) (sd k) (sideLen A.x n (A.U i) (sd k)) u) (h3 : IsA A.x n (A.U i) u)
  | paired {i ε k} (h : Op c n i (.bridge n ε)) (hk : k = 0 ∨ k = 1) (h1 : On A.x n (A.T i) (sd k) (sideLen A.x n (A.U i) (sd k) + 1) e)
      (h2 : endOf (A.L (i, false, k)) true = some e) (h3 : endOf (A.L (i, false, k)) false ≠ some e)
  | target {i t} (h : Work c A.x i (.terminal n t) n) (h1 : IsT A.x n (A.T i) e) (h2 : endOf (A.L (i, false, 0)) true = some e)
  | bottom {i t} (h : Work c A.x i (.terminal n t) n) (h1 : On A.x n (A.T i) .right 0 e)
  | first {i} (hi : (P865.reqs c)[i]? = some (.terminal n .start)) (hf : P866.freshAt A.x n = some true) (h1 : endOf (A.L (i, false, 0)) false = some e) (h2 : Rim A.x n 0 e)
  | last {i p} (hi : (P865.reqs c)[i]? = some (.terminal n .start)) (hf : P866.freshAt A.x n = some true) (h1 : endOf (A.L (i, false, 0)) true = some e)
      (h2 : Rim A.x n p e) (h3 : p + 1 = (rim A.x n).length)

variable {A B : Smp c} {v v' w w' e e' δ k : ℕ} {n a : S12.Address} {i j : ℕ} {r r' : MosaicRequest} {s : BoundaryPort} {x : PalmSample}

/-- An old slot on a side which goes, while all slots below stay: its height is the least length. -/
theorem low_of (H : Alive x n) {T U : ℕ} (hTU : T < U) (hU : ∃ z, mosaicState x n U = some z) {σ : F14.Side} {h : ℕ} (h1 : On x n T σ h e)
    (h2 : ∀ g v, On x n T σ g v → (¬ Bd x n U v ↔ h ≤ g)) : low x n T U σ = h ∨ sideLen x n U σ + 1 = h ∧ ∃ u, On x n T σ (sideLen x n U σ) u ∧ IsA x n U u := by
  have a1 := (h1.later H hTU hU).1.not.1 ((h2 _ _ h1).2 le_rfl)
  push Not at a1
  rcases a1.1.eq_or_lt with h3 | h3
  · exact .inl h3
  · right
    obtain ⟨u, hu⟩ := on_exists (x := x) (n := n) (l := T) (s := σ) (g := low x n T U σ) (h3.trans h1.len)
    have h4 : Bd x n U u := by by_contra h5; have := (h2 _ _ hu).1 h5; omega
    obtain ⟨a2, a3⟩ := hu.later H hTU hU
    rcases a2.1 h4 with h5 | h5
    · omega
    · have h6 := (a3 h5).2
      refine ⟨?_, u, h6 ▸ hu, h5⟩
      by_contra hne
      obtain ⟨u', hu'⟩ := on_exists (x := x) (n := n) (l := T) (s := σ) (g := low x n T U σ + 1) (by have := h1.len; omega)
      have h7 : Bd x n U u' := by by_contra h8; have := (h2 _ _ hu').1 h8; omega
      obtain ⟨b2, b3⟩ := hu'.later H hTU hU
      rcases b2.1 h7 with h8 | h8
      · omega
      · have := (b3 h8).2; have := (b3 h8).1; omega

theorem place_of (A : Smp c) (h : CEnd c A.x A.P A.m n e) : Pl A n e := by
  obtain ⟨i, r, k, l, hi, ha, hq, he⟩ := h
  obtain ⟨-, hk⟩ := port_shape hq
  have hk : k = 0 ∨ k = 1 := hk
  have hne : A.I (i, false, k) ≠ [] := by
    intro h; unfold labels at he; rw [show chartInterface A.x A.P c.key.requests A.m (i, false, k) = [] from h] at he; cases l <;> cases he
  by_cases hop : r.isSweep = true ∨ r.isJump = true
  · have h : Op c n i r := ⟨hi, ha, hop⟩
    obtain ⟨H, hlt, hT, hU⟩ := h.states A
    cases l with
    | false => exact .act h.work (head_act A h.work hk he)
    | true =>
      obtain ⟨ℓ, h1, h2⟩ := cut_at A h hk hne
      obtain rfl : ℓ = e := Option.some.inj (h1.symm.trans he)
      rcases h2 with ⟨h2, -⟩ | ⟨g, h2, h3⟩
      · exact .act h.work h2
      have hna : endOf (A.L (i, false, k)) false ≠ some ℓ := fun h4 => h2.not_a H (head_act A h.work hk h4)
      by_cases hb : ∃ ε, r = .bridge n ε
      · obtain ⟨ε, rfl⟩ := hb
        have hUi : A.U i = A.T i + 1 := jump_U A h rfl
        obtain ⟨z, e', σ, m, k2, k3, hs, g1, e3⟩ := bridge_read A hi hk
        obtain ⟨d, hd⟩ := H.1
        obtain ⟨z', hz', hpe, -, -, hn⟩ := step_data hd k3
        cases k2.symm.trans hz'
        obtain ⟨g5, g6, g7, g8⟩ := bridge_frame hpe hs
        have eU : ∀ τ, sideLen A.x n (A.U i) τ = (e'.after.frame.sideList τ).length := fun τ => by rw [hUi]; exact sideLen_eq hn τ
        have eT : ∀ τ, sideLen A.x n (A.T i) τ = (z.frame.sideList τ).length := fun τ => sideLen_eq k2 τ
        have lw : ∀ τ, low A.x n (A.T i) (A.U i) τ = min (sideLen A.x n (A.T i) τ) (sideLen A.x n (A.U i) τ) := fun τ => by
          rw [hUi, P965.low_succ le_rfl, P965.low_self]
        refine .paired h hk ?_ he hna
        rcases low_of H hlt hU h2 h3 with h4 | ⟨h4, -⟩
        · rw [lw] at h4
          by_cases hσ : sd k = σ
          · -- the next active slot stays
            subst hσ
            have h5 : On A.x n (A.T i) (sd k) ((z.frame.sideList (sd k)).length - m - 2) e'.after.frame.active := ⟨z, k2, g8⟩
            have h6 := (h3 _ _ h5).not.1 (not_not_intro (by rw [hUi]; exact IsA.bd H ⟨_, hn, rfl⟩))
            have := eU (sd k); have := eT (sd k); have := h2.len
            rw [show sideLen A.x n (A.U i) (sd k) + 1 = g by omega]; exact h2
          · have a1 := eU (sd k)
            rw [g7 _ hσ] at a1
            have := eT (sd k); have := h2.len
            omega
        · rw [h4]; exact h2
      · have hr : r.isSweep = true ∨ isRing r = true := hop.imp_right fun hj => by
          by_contra hr; obtain ⟨a, ε, rfl⟩ := P1803.bridge_of hj hr; exact hb ⟨ε, by rw [← ha]; rfl⟩
        rcases low_of H hlt hU h2 h3 with h4 | ⟨h4, u, h5, h6⟩
        · exact .low h hr hk (h4 ▸ h2) ((h3 _ _ h2).2 le_rfl)
        · exact .tip h hr hk (h4 ▸ h2) h5 h6
  -- the terminal
  obtain ⟨t, rfl⟩ : ∃ t, r = .terminal n t := by
    have hin := hne
    unfold Smp.I at hin
    rw [P1647.interface_eq A.x A.P hi] at hin
    simp only [Bool.false_eq_true, ite_false] at hin
    unfold MosaicPiece.inputs at hin; rw [request_eq] at hin
    cases r with
    | terminal a t => exact ⟨t, by rw [← ha]; rfl⟩
    | sweep => exact (hop (.inl rfl)).elim
    | central => simp at hin
    | fresh => simp at hin
    | _ => exact (hop (.inr rfl)).elim
  by_cases hf : t = .start ∧ P866.freshAt A.x n = some true
  · obtain ⟨rfl, hf⟩ := hf
    obtain ⟨d, hd, hd2⟩ := Option.map_eq_some_iff.1 hf
    have e := stop_ports (x := A.x) (P := A.P) (m := A.m) hi k (P874.requestState_zero hd)
    rw [ite_eq_left ⟨rfl, by rw [hd]; exact hd2⟩] at e
    rcases hk with rfl | rfl
    swap
    · exact (hne (by unfold Smp.I; rw [e]; rfl)).elim
    have eL : A.L (i, false, 0) = d.disk.boundary := by
      unfold Smp.L labels; rw [e]; exact List.zipIdx_map_fst ..
    have hR : rim A.x n = d.disk.boundary := by unfold P866.rim; rw [hd]; rfl
    cases l with
    | false =>
      refine .first hi hf he ⟨d, hd, ?_⟩
      rw [show labels A.x A.P c.key.requests A.m (i, false, 0) = _ from eL] at he
      change List.head? _ = _ at he
      rwa [List.head?_eq_getElem?] at he
    | true =>
      refine .last hi hf he (p := d.disk.boundary.length - 1) ⟨d, hd, ?_⟩ ?_
      · rw [show labels A.x A.P c.key.requests A.m (i, false, 0) = _ from eL] at he
        change List.getLast? _ = _ at he
        rwa [List.getLast?_eq_getElem?] at he
      · rw [show labels A.x A.P c.key.requests A.m (i, false, 0) = _ from eL] at he
        have := List.length_pos_of_mem (List.mem_of_getLast? he)
        rw [hR]; omega
  · have hw : Work c A.x i (.terminal n t) n := ⟨hi, rfl, rfl, fun h => hf ⟨by simpa using h.1, h.2⟩⟩
    cases l with
    | false => exact .act hw (head_act A hw hk he)
    | true =>
      obtain ⟨z, hz, h2⟩ := stop_last A hw
      rcases hk with rfl | rfl
      · refine .target hw ⟨z, hz, ?_⟩ he
        rw [show labels A.x A.P c.key.requests A.m (i, false, 0) = _ from h2] at he
        have he : List.getLast? (z.frame.active :: z.frame.left.reverse ++ [z.frame.target]) = some e := he
        rw [List.getLast?_concat] at he
        exact Option.some.inj he
      · have hz' : mosaicState A.x n (requestStep A.x A.P (P865.reqs c) A.m n t) = some z := by rw [← hz, show A.T i = _ from firstAt_eq hi]; rfl
        have e0 := stop_ports (x := A.x) (P := A.P) (m := A.m) hi 1 hz'
        rw [ite_eq_right] at e0
        swap
        · rintro ⟨h3, h4⟩
          refine hf ⟨?_, ?_⟩
          · by_contra h5
            have h6 := (A.valid hi).2.2.2
            rw [request_eq] at h6
            have h7 : 0 < requestStep A.x A.P (P865.reqs c) A.m n t := h6.2 h5
            have h3 : requestStep A.x A.P (P865.reqs c) A.m n t = 0 := h3
            omega
          · unfold P866.freshAt
            cases hc : mosaicCaller A.x n with
            | none => rw [hc] at h4; simp at h4
            | some d => rw [hc] at h4; simpa using h4
        have e1 : A.L (i, false, 1) = z.frame.active :: z.frame.right.reverse := by
          unfold Smp.L labels; rw [e0]; simp [sideLabels, SlotFrame.sideList]
        rw [show labels A.x A.P c.key.requests A.m (i, false, 1) = _ from e1] at he
        have he : List.getLast? (z.frame.active :: z.frame.right.reverse) = some e := he
        rw [List.getLast?_cons] at he
        cases hR : z.frame.right with
        | nil => rw [hR] at he; exact .act hw ⟨z, hz, by simpa using he⟩
        | cons a l =>
          rw [hR] at he
          refine .bottom hw ⟨z, hz, ?_⟩
          change z.frame.right[0]? = _
          rw [hR]; simpa using he

end CriticalFK.P1885
#print axioms CriticalFK.P1885.place_of
