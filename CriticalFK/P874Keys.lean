import CriticalFK.P874Own
import CriticalFK.P874Route

/-! P874: along a route the pieces are disjoint, terminals have a boundary, and
no two callers have the same physical key. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P874
open I01 S03

theorem boundary_side {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} {v : ℕ}
    (h : v ∈ D.boundary) : ∃ d ∈ range D.dart, sideNumber d = v := by
  obtain ⟨i, -, d, -, hd⟩ := (P656.boundary_mem D).mp h
  exact ⟨_, ⟨d, rfl⟩, hd⟩

/-- The key sees every boundary occurrence. -/
theorem key_ne {n : ℕ+} {M : ST1.Decorated n} {D E : EmbeddedDisk M} {v : ℕ}
    (hv : v ∈ D.boundary) (h : ∀ d ∈ range E.dart, sideNumber d ≠ v) : D.key ≠ E.key := by
  intro hk
  simp only [EmbeddedDisk.key, List.cons.injEq] at hk
  have h1 : v ∈ E.boundary := by
    have h2 := (List.mergeSort_perm D.boundary (· ≤ ·)).mem_iff.mpr hv
    rw [hk.2.2] at h2
    exact (List.mergeSort_perm E.boundary (· ≤ ·)).mem_iff.mp h2
  obtain ⟨d, hd, hd'⟩ := boundary_side h1
  exact h d hd hd'

/-- Disks without a common dart have different keys. -/
theorem key_ne_of_disjoint {n : ℕ+} {M : ST1.Decorated n} {D E : EmbeddedDisk M}
    (hD : 0 < D.filling.1) (h : Disjoint (range D.dart) (range E.dart)) : D.key ≠ E.key := by
  rw [← P656.boundary_length] at hD
  obtain ⟨v, hv⟩ := List.exists_mem_of_length_pos hD
  obtain ⟨d, hd, rfl⟩ := boundary_side hv
  refine key_ne hv fun e he h' => ?_
  rw [P656.sideNumber_injective h'] at he
  exact Set.disjoint_left.mp h hd he

variable {x : PalmSample} {P : ℝ} {q : MosaicRequests} {m : MosaicMarks}

/-- A terminal of a mosaic is a disk with a boundary. -/
def PosTerm (p : MosaicPiece x) : Prop :=
  ∀ a t, p.request = .terminal a t → ∃ z, p.after = some z ∧ 0 < z.disk.filling.1

theorem Route.child_good {b : S12.Address} {c} (hc : mosaicCaller x b = some c)
    (hg : Good c.disk) {ε : ℚ} {f : Bool} {r s : ℕ} {e}
    (h : mosaicJump x b P ε f r = some (s, e)) : Good (detachedCaller x.2.1 c e).disk := by
  rw [P505.detachedCaller_disk]
  exact (level_cover hc hg .start .start h).1

theorem route_own : ∀ (L : List Lvl) (o : ℕ) (b : S12.Address), Route x P b L →
    (∀ n a, (routeReq o b L)[n]? = some a → q[o+n]? = some a) →
    (∀ n r, (routeMarks L)[n]? = some r → m.2[o+n]? = some r) →
    ∀ c, mosaicCaller x b = some c → Good c.disk →
    let l := seg x P q m o (routeReq o b L)
    (∀ p ∈ l, own p ⊆ range c.disk.dart ∧ PosTerm p) ∧
      l.Pairwise (fun p r => Disjoint (own p) (own r))
  | [], o, b, ⟨c, hc, hpos⟩, _, _ => by
    intro c' hc' hg
    obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
    have hl : seg x P q m o (routeReq o b []) = [stopPiece x b .start 0] := by
      rw [routeReq, seg_cons, read_start]; rfl
    dsimp only
    rw [hl]
    have h0 := requestState_zero hc
    refine ⟨?_, List.pairwise_singleton _ _⟩
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact ⟨own_stop h0 hg, fun _ _ _ => ⟨_, h0, hpos⟩⟩
  | (i,f,ε,r) :: L, o, b, ⟨hε, ⟨s, e, c, hj, hs, hc, hd⟩, hR⟩, hq, hm => by
    intro c' hc' hg
    obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
    have hq1 : q[o+1]? = some (jumpReq f b ε) := hq 1 _ rfl
    have hm1 : m.2[o+1]? = some r := hm 1 r rfl
    have hj' : mosaicJump x b P ε f (m.2[o+1]?.getD 0) = some (s,e) := by rw [hm1]; exact hj
    obtain ⟨hs1, he, -⟩ := requestJump_spec hj'
    have hdes := designated hq1 hs1
    have hy1 := requestState_succ hc he
    obtain ⟨i1, i2⟩ := route_own L (o+3) (b ++ [i]) hR
      (fun n a h => by have := hq (n+3) a h; rwa [show o + (n+3) = o+3+n by omega] at this)
      (fun n a h => by have := hm (n+3) a h; rwa [show o + (n+3) = o+3+n by omega] at this)
      _ hd (Route.child_good hc hg hj)
    rw [P505.detachedCaller_disk] at i1
    have hl : seg x P q m o (routeReq o b ((i,f,ε,r) :: L)) =
        sweepPiece x b (.beforeJump (o+1)) s :: jumpPiece x b f ε s e ::
          stopPiece x b (.afterJump (o+1)) (s+1) ::
          seg x P q m (o+3) (routeReq (o+3) (b ++ [i]) L) := by
      rw [routeReq, seg_cons, seg_cons, seg_cons, read_sweep hdes, read_jump hj', read_stop hdes]
    dsimp only
    rw [hl]
    obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨b4, b5⟩, b6, hpos, -, -⟩ :=
      level_own hc hg (.beforeJump (o+1)) (.afterJump (o+1)) hj'
    constructor
    · intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | rfl | rfl | hp
      · exact ⟨a1, fun _ _ h => by cases h⟩
      · exact ⟨a2, fun _ _ h => by cases f <;> cases h⟩
      · exact ⟨a3, fun _ _ _ => ⟨_, hy1, hpos⟩⟩
      · exact ⟨(i1 p hp).1.trans a4, (i1 p hp).2⟩
    · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, i2⟩⟩⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact b1
        · exact b2
        · exact b3.mono_right (i1 p hp).1
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact b4
        · exact b5.mono_right (i1 p hp).1
      · exact fun p hp => b6.mono_right (i1 p hp).1

/-- Every caller of a route lies in the first disk and has a boundary; the later
ones miss one boundary slot of the first. -/
theorem route_ranges : ∀ (L : List Lvl) (b : S12.Address), Route x P b L →
    ∀ c, mosaicCaller x b = some c → Good c.disk → 0 < c.disk.filling.1 ∧
    ∀ n ≤ L.length, ∀ d, mosaicCaller x (b ++ (L.map (·.1)).take n) = some d →
      range d.disk.dart ⊆ range c.disk.dart ∧
      (0 < n → ∃ v ∈ c.disk.boundary, ∀ w ∈ range d.disk.dart, sideNumber w ≠ v)
  | [], b, ⟨c, hc, hpos⟩, c', hc', _ => by
    obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
    refine ⟨hpos, fun n hn d hd => ?_⟩
    obtain rfl : n = 0 := by simpa using hn
    simp only [List.map_nil, List.take_nil, List.append_nil] at hd
    obtain rfl : c = d := Option.some.inj (hc.symm.trans hd)
    exact ⟨Subset.rfl, fun h => absurd h (lt_irrefl _)⟩
  | (i,f,ε,r) :: L, b, ⟨hε, ⟨s, e, c, hj, hs, hc, hd⟩, hR⟩, c', hc', hg => by
    obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
    obtain ⟨⟨-, -, -, a4⟩, -, -, -, -, hpos, v, hv, hv'⟩ := level_own hc hg .start .start hj
    obtain ⟨-, ih⟩ := route_ranges L (b ++ [i]) hR _ hd (Route.child_good hc hg hj)
    rw [P505.detachedCaller_disk] at ih
    refine ⟨hpos, fun n hn d hd' => ?_⟩
    cases n with
    | zero =>
      simp only [List.take_zero, List.append_nil] at hd'
      obtain rfl : c = d := Option.some.inj (hc.symm.trans hd')
      exact ⟨Subset.rfl, fun h => absurd h (lt_irrefl _)⟩
    | succ n =>
      obtain ⟨h1, -⟩ := ih n (by simpa using hn) d (by simpa using hd')
      exact ⟨h1.trans a4, fun _ => ⟨v, hv, fun w hw => hv' w (h1 hw)⟩⟩

theorem route_keys : ∀ (L : List Lvl) (b : S12.Address), Route x P b L →
    (∀ c, mosaicCaller x b = some c → Good c.disk) →
    ∀ n ≤ L.length, ∀ k ≤ L.length, ∀ c d,
      mosaicCaller x (b ++ (L.map (·.1)).take n) = some c →
      mosaicCaller x (b ++ (L.map (·.1)).take k) = some d →
      0 < c.disk.filling.1 ∧ (c.disk.key = d.disk.key → n = k)
  | [], b, hR, hg, n, hn, k, hk, c, d, hc, hd => by
    obtain rfl : n = 0 := by simpa using hn
    obtain rfl : k = 0 := by simpa using hk
    simp only [List.map_nil, List.take_nil, List.append_nil] at hc
    exact ⟨(route_ranges [] b hR c hc (hg c hc)).1, fun _ => rfl⟩
  | (i,f,ε,r) :: L, b, hR, hg, n, hn, k, hk, c, d, hc, hd => by
    obtain ⟨hε, ⟨s, e, c₀, hj, hs, hc₀, hd₀⟩, hR'⟩ := id hR
    have h0 := route_ranges _ b hR c₀ hc₀ (hg _ hc₀)
    have hg' : ∀ c, mosaicCaller x (b ++ [i]) = some c → Good c.disk := by
      intro c' hc'
      obtain rfl := Option.some.inj (hd₀.symm.trans hc')
      exact Route.child_good hc₀ (hg _ hc₀) hj
    cases n with
    | zero =>
      have hc' := hc
      simp only [List.take_zero, List.append_nil] at hc'
      obtain rfl : c₀ = c := Option.some.inj (hc₀.symm.trans hc')
      refine ⟨h0.1, fun hkey => ?_⟩
      by_contra hne
      obtain ⟨v, hv, hv'⟩ := (h0.2 k hk d hd).2 (by omega)
      exact key_ne hv hv' hkey
    | succ n =>
      have hc1 : mosaicCaller x ((b ++ [i]) ++ (L.map (·.1)).take n) = some c := by simpa using hc
      have hn1 : n ≤ L.length := by simpa using hn
      cases k with
      | zero =>
        simp only [List.take_zero, List.append_nil] at hd
        obtain rfl : c₀ = d := Option.some.inj (hc₀.symm.trans hd)
        refine ⟨(route_keys L (b ++ [i]) hR' hg' n hn1 n hn1 c c hc1 hc1).1, fun hkey => ?_⟩
        obtain ⟨v, hv, hv'⟩ := (h0.2 (n+1) hn c hc).2 (by omega)
        exact (key_ne hv hv' hkey.symm).elim
      | succ k =>
        have h := route_keys L (b ++ [i]) hR' hg' n hn1 k (by simpa using hk) c d hc1
          (by simpa using hd)
        exact ⟨h.1, fun hkey => congrArg (· + 1) (h.2 hkey)⟩

end CriticalFK.P874
