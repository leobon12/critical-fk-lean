import CriticalFK.P2247Defs
import CriticalFK.P2247Two
import CriticalFK.P2247Mate
import CriticalFK.P2243Slot

/-! P2247: the slice of the central ring which begins at the marked link is the same in two scenes (`front_same`). That its text begins with `.start` is seen in the reference recipe, so in the number of the local type (`P2243.marks_heq`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2247
open I01 I01.Wiring S03 P1856 P2051 P2052 P2129
open P865 (request_eq isRing)
variable {S S' : Scene}

theorem kinds (h : S.data = S'.data) {k i r i' r'} (H : Num S k i r) (H' : Num S' k i' r') : (isRing r = true ↔ isRing r' = true) ∧ ((∃ x y, r = .central x y) ↔ ∃ x y, r' = .central x y) ∧
    (Fan r ↔ Fan r') ∧ ((∃ x y, r = .bridge x y) ↔ ∃ x y, r' = .bridge x y) ∧ addressBlue r.address = addressBlue r'.address := by
  have hk := P2128.kc_same h k
  unfold P2128.kc at hk
  rw [H.req, H'.req, Option.map_some, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hk
  obtain ⟨h1, h2⟩ := hk
  refine ⟨?_, ?_, ?_, ?_, h2⟩ <;> cases r <;> cases r' <;> first | (exfalso; simp only [requestKind] at h1; omega) | simp [isRing, Fan]

theorem rank_inj {q : MosaicRequests} {i j : ℕ} {r s} (hi : q[i]? = some r) (hj : q[j]? = some s) (cr : r.isChunk = true) (cs : s.isChunk = true) (h : chunkRank q i = chunkRank q j) : i = j := by
  rcases lt_trichotomy i j with k | k | k
  · exact absurd h (P2153.rank_lt _ _ hi cr k).ne
  · exact k
  · exact absurd h (P2153.rank_lt _ _ hj cs k).ne'

/-- **The text `.start` of the central ring is seen in the data.** -/
theorem start_same (hF : S.Fit) (hF' : S'.Fit) (h : S.data = S'.data) {k i u i' t' u'} (H : Num S k i (.central .start u)) (H' : Num S' k i' (.central t' u')) : t' = .start := by
  obtain ⟨n, c, c', n1, n2, n3, n4⟩ := P2128.chunk_index hF hF' h H.1 H'.1 H.2 rfl
  obtain ⟨-, -, h3, h4, h5, h6, h7⟩ := same_type h
  have hd : S.code.dim S.block = S'.code.dim S'.block := by
    have := congrArg List.length h3
    rwa [List.length_map, List.length_map] at this
  obtain ⟨a1, a2⟩ := List.getElem?_eq_some_iff.1 n1
  obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 n2
  have key := (P2243.marks_iff (c := S.code) (b := S.block) (n := n)).2 ⟨a1, by
    rw [a2]; exact List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true ⟨i, u, H.2, n3.symm⟩⟩⟩
  obtain ⟨g1, g2⟩ := (P2243.marks_iff _ _ _).1 ((P2243.marks_heq h4 h5 hd h6 h7 n).1 key)
  rw [b2] at g2
  obtain ⟨j, v, g3, g4⟩ := of_decide_eq_true (List.mem_filter.1 g2).2
  obtain rfl := rank_inj g3 H'.2 rfl rfl (g4.trans n4)
  cases g3.symm.trans H'.2
  rfl

theorem isC_iff {k i r} (_ : Num S k i r) : IsC (pc S i r) ↔ ∃ x y, r = .central x y := by unfold IsC; rw [request_eq]

/-- **The first letter of a slice is the same.** -/
theorem front_same (hF : S.Fit) (hF' : S'.Fit) (h : S.data = S'.data) (hh : head S = head S') {Z : Set ℂ} (hC : Closed S Z) {k i r i' r'} (H : Num S k i r) (H' : Num S' k i' r') :
    front S (pc S i r) = front S' (pc S' i' r') := by
  have hc : IsC (pc S i r) ↔ IsC (pc S' i' r') := by rw [isC_iff H, isC_iff H']; exact (kinds h H H').2.1
  have hd (T : Scene) : head T = if ∃ k p, T.piece k = some p ∧ IsC p ∧ p.outerStart = 0 then inner T else 0 := rfl
  have zero {k i t u} (H : Num S' k i (.central t u)) (ht : t = .start) : (pc S' i (.central t u)).outerStart = 0 := by
    subst ht; simp [readMosaicPiece, mosaicTime]
  -- a slice of S which begins at the link is one of S'
  have push {k i r i' r'} (H : Num S k i r) (H' : Num S' k i' r') (c : IsC (pc S i r)) (c0 : (pc S i r).outerStart = 0) : (pc S' i' r').outerStart = 0 := by
    obtain ⟨x, y, rfl⟩ := (isC_iff H).1 c
    obtain rfl := hC.start _ _ _ _ H.piece (request_eq _ _) c0
    obtain ⟨x', y', rfl⟩ := (kinds h H H').2.1.1 ⟨_, _, rfl⟩
    exact zero H' (start_same hF hF' h H H')
  unfold front
  by_cases c : IsC (pc S i r)
  swap
  · rw [ite_eq_right fun h => c h.1, ite_eq_right fun h => c (hc.2 h.1)]
  have c' := hc.1 c
  by_cases s0 : (pc S i r).outerStart = 0
  · have s0' := push H H' c s0
    rw [ite_eq_left ⟨c, s0⟩, ite_eq_left ⟨c', s0'⟩]
    rwa [hd, hd, ite_eq_left ⟨k, _, H.piece, c, s0⟩, ite_eq_left ⟨k, _, H'.piece, c', s0'⟩] at hh
  · rw [ite_eq_right fun h => s0 h.2]
    by_cases s0' : (pc S' i' r').outerStart = 0
    swap
    · rw [ite_eq_right fun h => s0' h.2]
    rw [ite_eq_left ⟨c', s0'⟩]
    rw [hd S', ite_eq_left ⟨k, _, H'.piece, c', s0'⟩, hd, ite_eq_right] at hh
    · exact hh
    rintro ⟨k₀, p₀, g1, g2, g3⟩
    obtain ⟨j, r₀, G, rfl⟩ := num_of_piece g1
    -- the same place of S' begins at the link too
    have hk : k ≠ k₀ := by
      rintro rfl
      obtain rfl : i = j := Option.some.inj (H.1.symm.trans G.1)
      obtain rfl : r = r₀ := Option.some.inj (H.2.symm.trans G.2)
      exact s0 g3
    obtain ⟨j', r₀', G'⟩ : ∃ j' r', Num S' k₀ j' r' := by
      have h1 := P2128.kc_same h k₀
      unfold P2128.kc at h1
      rw [G.req, Option.map_some] at h1
      obtain ⟨r', h2, -⟩ := Option.map_eq_some_iff.1 h1.symm
      obtain ⟨j', h3⟩ := num_of_request h2
      exact ⟨j', r', h3⟩
    have g3' := push G G' g2 g3
    have g2' : IsC (pc S' j' r₀') := (isC_iff G').2 ((kinds h G G').2.1.1 ((isC_iff G).1 g2))
    have lt {k p} (hp : S'.piece k = some p) (c : IsC p) : p.outerStart < p.outerStop := by
      obtain ⟨t, u, hq⟩ := c
      have hV := P2128.piece_valid hF' hp
      unfold MosaicPiece.Valid at hV
      rw [hq] at hV
      exact hV.2.2.2.2.2.2.2.2.2.1
    have l1 := lt H'.piece c'
    have l2 := lt G'.piece g2'
    have ch {k i r} (G : Num S' k i r) (c : IsC (pc S' i r)) : (pc S' i r).request.isChunk = true ∧ (pc S' i r).request.address = [] ∧ (pc S' i r).first = 0 := by
      obtain ⟨x, y, rfl⟩ := (isC_iff G).1 c; exact ⟨rfl, rfl, rfl⟩
    obtain ⟨m1, m2, m3⟩ := ch H' c'
    obtain ⟨m1', m2', m3'⟩ := ch G' g2'
    have := slices_apart hF' H'.piece G'.piece hk m1 m1' ⟨fun _ => g2', fun _ => c'⟩ (m2.trans m2'.symm) (m3.trans m3'.symm) fun h => absurd c' h
    omega
end CriticalFK.P2247
