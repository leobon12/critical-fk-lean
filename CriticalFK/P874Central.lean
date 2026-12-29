import CriticalFK.P874Keys

/-! P874: the central ring belongs to neither root; disjoint ownership gives
`PiecesDisjoint`; every physical caller of the schedule has one name. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P874
open I01 S03

theorem ring_split {n : ℕ+} {m : MarkedLoop n} {k l : ℕ} {w : RingWord k l}
    {D : Disk k} {E : Disk l} {e} (h : RingInOriginal m w D E e)
    {t u : ST1.Flag n} {i : Fin (k+l)} (hu : e.symm (.inr (i, w.val i)) = .inl u)
    (htu : triangleOf (ST1.representative m.map) t = triangleOf (ST1.representative m.map) u) :
    ∃ b, e.symm (.inr (i,b)) = .inl t := by
  obtain ⟨-, hn, hc, -⟩ := h
  rcases triangle_flags htu.symm with rfl | h
  · exact ⟨_, hu⟩
  · refine ⟨!(w.val i), ?_⟩
    have h1 : ringNext w D E (.inr (i, w.val i)) = .inr (i, !(w.val i)) := if_pos rfl
    have h2 : tutteNext (ST1.representative m.map) (.inl u) = e.symm (.inr (i, !(w.val i))) := by
      rw [← h1, ← hu, Equiv.eq_symm_apply, hn, Equiv.apply_symm_apply]
    refine seam_flag h2 ?_ h
    obtain ⟨v, hv⟩ := (hc (e.symm (.inr (i, !(w.val i))))).2 (by
      rw [Equiv.apply_symm_apply]; trivial)
    exact ⟨v, hv⟩

theorem central_split (x : PalmSample) {pair}
    (h : embeddedCut (markedLoop x) = some pair) :
    Disjoint (range pair.1.dart) (range pair.2.dart) ∧
      pair.1.filling.1 = palmBlue x ∧ pair.2.filling.1 = palmRed x ∧
      ∀ lo hi, ∀ t, ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t centre ∈
        (centralPanel x).slice lo hi →
        (.inl t : TutteSide (ST1.representative x.2.1.1.1)) ∉
          range pair.1.dart ∪ range pair.2.dart := by
  unfold embeddedCut at h
  dsimp only at h
  cases hq : selectedCut (markedLoop x)
      (bluePerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop)
      (redPerimeter (ST1.representative (markedLoop x).map) (markedLoop x).loop) with
  | none => rw [hq] at h; simp only [bind, Option.bind] at h; contradiction
  | some q =>
    rw [hq] at h
    simp only [bind, Option.bind] at h
    split at h
    · rename_i hex
      cases Option.some.inj h
      refine ⟨?_, rfl, rfl, ?_⟩
      · rw [Set.disjoint_left]
        rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
        simpa using hex.choose.symm.injective hb
      · intro lo hi t ht
        have hp : centralPanel x = ⟨palmBlue x + palmRed x, palmBlue x,
            (fun i => ((List.ofFn q.1.val).take (i.val+1)).count true - 1),
            (fun i => crossedFlag (hex.choose.symm (.inr (i,q.1.val i)))),
            (fun i => (ringBase q.1 q.2.1 q.2.2 i).map
              (fun a => sideNumber (hex.choose.symm a))), q.1.val⟩ := by
          unfold centralPanel
          dsimp only
          split
          · rename_i hq'
            exact absurd (hq.symm.trans hq') (by simp)
          · rename_i q' hq'
            obtain rfl : q = q' := Option.some.inj (hq.symm.trans hq')
            exact dif_pos hex
        rw [hp] at ht
        obtain ⟨i, u, hu, htu⟩ := slice_flag ht
        obtain ⟨b, hb⟩ := ring_split hex.choose_spec (crossed_some hu) htu
        rintro (⟨a, ha⟩ | ⟨a, ha⟩)
        · simpa using hex.choose.symm.injective (ha.trans hb.symm)
        · simpa using hex.choose.symm.injective (ha.trans hb.symm)
    · contradiction

variable {x : PalmSample} {P : ℝ}

theorem disjoint_of_own {h : ℕ} {m : MosaicMarks}
    (h1 : (finiteMosaicPieces x P h m).Pairwise (fun p r => Disjoint (own p) (own r)))
    (h2 : ∀ p ∈ finiteMosaicPieces x P h m, PosTerm p) : PiecesDisjoint x P h m := by
  refine ⟨h1.imp fun h => h.mono subset_union_left subset_union_left, h2, h1.imp ?_⟩
  rintro p r h t ⟨hp, hr⟩
  exact Set.disjoint_left.mp h (Or.inr ⟨t, rfl, hp⟩) (Or.inr ⟨t, rfl, hr⟩)

theorem route_address : ∀ (L : List Lvl) (o : ℕ) (b : S12.Address), ∀ a ∈ routeReq o b L,
    ∃ k ≤ L.length, a.address = b ++ (L.map (·.1)).take k
  | [], _, b, a, h => by
    simp only [routeReq, List.mem_singleton] at h
    subst h
    exact ⟨0, le_rfl, by simp [MosaicRequest.address]⟩
  | (i,f,ε,r) :: L, o, b, a, h => by
    simp only [routeReq, List.mem_cons] at h
    rcases h with rfl | rfl | rfl | h
    · exact ⟨0, Nat.zero_le _, by simp [MosaicRequest.address]⟩
    · exact ⟨0, Nat.zero_le _, by simp [jumpReq_address]⟩
    · exact ⟨0, Nat.zero_le _, by simp [MosaicRequest.address]⟩
    · obtain ⟨k, hk, h⟩ := route_address L (o+3) (b ++ [i]) a h
      exact ⟨k+1, by simpa using hk, by simpa using h⟩

theorem prefix_names {b₀ b₁ : S12.Address} {L : List Lvl}
    (hb : (b₀ = [] ∧ b₁ = [0]) ∨ (b₀ = [0] ∧ b₁ = [])) {r : MosaicRequest}
    (hr : r ∈ MosaicRequest.central .start .stop :: (routeReq 1 b₀ L ++ [.terminal b₁ .start]))
    (i : ℕ) : (∃ n ≤ L.length, r.address.take i = b₀ ++ (L.map (·.1)).take n) ∨
      r.address.take i = b₁ := by
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | hr | rfl
  · rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨0, Nat.zero_le _, by simp [MosaicRequest.address]⟩
    · exact Or.inr (by simp [MosaicRequest.address])
  · obtain ⟨k, hk, h⟩ := route_address L 1 b₀ r hr
    rw [h]
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨min i k, (min_le_right _ _).trans hk, by simp [List.take_take]⟩
    · cases i with
      | zero => exact Or.inr (by simp)
      | succ i => exact Or.inl ⟨min i k, (min_le_right _ _).trans hk, by simp [List.take_take]⟩
  · rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases i with
      | zero => exact Or.inl ⟨0, Nat.zero_le _, by simp⟩
      | succ i => exact Or.inr (by simp [MosaicRequest.address])
    · exact Or.inr (by simp [MosaicRequest.address])

theorem unique_names {b₀ b₁ : S12.Address} {L : List Lvl}
    (hb : (b₀ = [] ∧ b₁ = [0]) ∨ (b₀ = [0] ∧ b₁ = [])) (hR : Route x P b₀ L)
    (hg : ∀ c, mosaicCaller x b₀ = some c → Good c.disk)
    (hd : ∀ c d, mosaicCaller x b₀ = some c → mosaicCaller x b₁ = some d →
      0 < d.disk.filling.1 ∧ Disjoint (range d.disk.dart) (range c.disk.dart))
    {q : MosaicRequests}
    (hq : q = .central .start .stop :: (routeReq 1 b₀ L ++ [.terminal b₁ .start])) :
    ∀ r ∈ q, ∀ s ∈ q, ∀ i ≤ r.address.length, ∀ j ≤ s.address.length, ∀ c d,
      mosaicCaller x (r.address.take i) = some c → mosaicCaller x (s.address.take j) = some d →
      c.disk.key = d.disk.key → r.address.take i = s.address.take j := by
  subst hq
  obtain ⟨c₀, hc₀⟩ : ∃ c, mosaicCaller x b₀ = some c := by
    cases L with
    | nil => exact ⟨hR.choose, hR.choose_spec.1⟩
    | cons a L => obtain ⟨-, ⟨s, e, c, -, -, hc, -⟩, -⟩ := hR; exact ⟨c, hc⟩
  have hother : ∀ n ≤ L.length, ∀ c d, mosaicCaller x (b₀ ++ (L.map (·.1)).take n) = some c →
      mosaicCaller x b₁ = some d → d.disk.key ≠ c.disk.key := by
    intro n hn c d hc h1
    obtain ⟨h2, h3⟩ := hd c₀ d hc₀ h1
    exact key_ne_of_disjoint h2
      (h3.mono_right ((route_ranges L b₀ hR c₀ hc₀ (hg _ hc₀)).2 n hn c hc).1)
  intro r hr s hs i _ j _ c d hc hd' hkey
  rcases prefix_names hb hr i with ⟨n, hn, e1⟩ | e1 <;>
    rcases prefix_names hb hs j with ⟨k, hk, e2⟩ | e2 <;> rw [e1] at hc ⊢ <;>
    rw [e2] at hd' ⊢
  · rw [(route_keys L b₀ hR hg n hn k hk c d hc hd').2 hkey]
  · exact (hother n hn c d hc hd' hkey.symm).elim
  · exact (hother k hk d c hd' hc hkey).elim

end CriticalFK.P874
