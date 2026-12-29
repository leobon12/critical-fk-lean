import CriticalFK.P2161Nest
import CriticalFK.P2206
import CriticalFK.P2072

/-! P2211, part 1: **the loops of one exploration are callers** (nothing random). A positive jump of any route enters a visited caller of kind 0; its region is the loop, its interior side is the side of
the jump (`born`). Conversely the region of a caller of kind 0 strictly inside the region of m which a route of m touches is a loop of m (`loop_of`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2211
open CriticalFK.I01
open S07 P1862 P1552 K13
open P2037 (Split Splits)
open P2206 (Nice)

/-- The exploration as a tour. -/
abbrev tr (w : Full) : P1832.Tour := (w.1.1, w.2)

/-- What is used of one exploration. -/
structure Ok (w : Full) : Prop where
  room : P2072.Room (tr w)
  nice : ∀ n, Met w.2.1 n → Nice (tr w) n
  split : ∃ τ, Splits (tr w) τ
  births : ∀ V, Tour w V → Births w V
  cover : ∀ V, Tour w V → Coverings w V

variable {w : Full} {V : Visits}

theorem met (hV : Tour w V) {n : ℕ} (hn : Visited V n) : Met w.2.1 n := by
  obtain ⟨a, rfl⟩ := hn; exact (begun (r := tr w) hV.1 a).1

/-- A caller of kind 0 is visited. -/
theorem visited (H : Ok w) (hV : Tour w V) {p : ℕ} (hp : Met w.2.1 p) (hk : (caller w.2.1 p).kind = 0) : Visited V p :=
  (P2072.visited_iff H.room hV.1 (fun a => (hV.2 a).2) p).2 ⟨hp, (P2072.live_zero H.room.facts hp hk).2⟩

/-- Only one side jumps at a time. -/
theorem jump_one {n : ℕ} {f : ℕ → ℕ → ℝ≥0} (S : Split (marks (tr w) n) (height (tr w) n) (filling (tr w) n) f) {j : ℕ} {σ σ' : S07.Side} {u : ℝ≥0}
    (h : jump w.2 n j σ u ≠ 0) (h' : jump w.2 n j σ' u ≠ 0) : σ = σ' := by
  have hc := (S.corner j).2.2.2.2.2.2 u
  change jump w.2 n j .left u = 0 ∨ jump w.2 n j .right u = 0 at hc
  cases σ <;> cases σ' <;> simp_all

/-- **A loop is a caller of kind 0**, and its interior side is the side of the jump. -/
theorem born (H : Ok w) (hV : Tour w V) {n : ℕ} (hn : Visited V n) {j : ℕ} {σ : S07.Side} {u : ℝ≥0} (h0 : 0 < u) (hu : (u : ℝ≥0∞) < life w.2 n j)
    (hj : 0 < jump w.2 n j σ u) : ∃ p, Met w.2.1 p ∧ (caller w.2.1 p).kind = 0 ∧ region (tr w) p = piece w.2 n j σ u ∧ (caller w.2.1 p).interiorSide = S07.toBool σ := by
  obtain ⟨b, hb⟩ := (H.cover V hV).covered n hn j u hu
  obtain ⟨τ, S⟩ := H.split
  have hS := S n (met hV hn)
  obtain ⟨rfl, hs, r, hr, hrb, -, hA⟩ := hb
  obtain ⟨-, hA⟩ := hA u hr.le
  obtain ⟨e1, e2⟩ := (hA σ).2 h0
  have hu' : (u : ℝ≥0∞) < life w.2 (V b).caller (V b).goal := lt_trans (by exact_mod_cast hr) hrb
  have hj' : 0 < jump w.2 (V b).caller (V b).goal σ u := by rw [e1]; exact hj
  -- the address began before
  have hlt : (V b).start < u := by
    refine lt_of_le_of_ne hs fun e => ?_
    have key : ∀ b, (V b).start ≠ 0 → ∃ a i, b = kid a i := fun b => by
      refine address_cases (fun b => (V b).start ≠ 0 → ∃ a i, b = kid a i) (fun h => absurd hV.1.blue.start h) (fun h => absurd hV.1.red.start h) (fun a i _ _ => ⟨a, i, rfl⟩) b
    obtain ⟨a, i, rfl⟩ := key b (by rw [e]; exact h0.ne')
    cases hf : (V (kid a i)).fresh
    · obtain ⟨c, k0, k1, k2, k3⟩ := P2037.kid_run (r := tr w) hV.1 hf
      rw [k1] at hS hj'
      obtain ⟨g1, g2⟩ := hS.of_stay _ _ _ k0.1.1 k3
      obtain ⟨σ', s1, s2, -⟩ := hS.stay _ _ (Ne.symm g1)
      rw [hS.symm, g2, ← k2, e] at s2
      have h2 : jump w.2 (V a).caller (V (kid a i)).goal σ' u < 0 := s2
      have := jump_one hS hj'.ne' h2.ne
      subst this
      exact lt_asymm hj' h2
    · exact absurd ((P2037.fresh_of (r := tr w) hV.1 hf).1.symm.trans e) h0.ne
  have hl : (V b).Later w.2.1 (u, σ) := ⟨⟨h0, hu', hj'.ne'⟩, hlt⟩
  obtain ⟨i, hi⟩ := (H.births V hV).all b u σ hl
  have hsg := (H.births V hV).sign b i u σ hi
  rw [ite_eq_left hj'] at hsg
  obtain ⟨⟨q, q1, q2⟩, -⟩ := hV.2 (kid b i)
  have q1' : P598.nodeAt w.1.1 (P598.kid b i) = some q := q1
  rw [q1', Option.map_some, Option.some.injEq] at hsg
  have hsg' := q2.sign.symm.trans hsg
  obtain ⟨c', c1, c2⟩ := hV.1.children b i
  have hc : c' = (u, σ) := cut_unique c1 hi
  subst hc
  obtain ⟨k, hk⟩ := step (r := tr w) (begun (r := tr w) hV.1 b) c1 c2
  rcases hk.kind with ⟨-, l1⟩ | ⟨-, -, -, l1, -⟩
  · obtain ⟨p, z, p1, p2, p3⟩ := l1 hj'
    refine ⟨p, p1, p2, ?_, ?_⟩
    · rw [← reg_enters p3, hk.place, ← e2]
      exact (P2005.piece_eq (r := tr w) hk.piece).symm
    · rw [← p3.up]; exact (Prod.mk.inj hsg').2
  · exact absurd hj' l1

/-- Two callers of kind 0 whose rims have a common point, and whose regions meet, have one region. -/
theorem same_region (G : Good (tr w)) {p q : ℕ} (hp : Met w.2.1 p) (hq : Met w.2.1 q) (kp : (caller w.2.1 p).kind = 0) (kq : (caller w.2.1 q).kind = 0) {x : Sph}
    (h1 : x ∈ frontier (region (tr w) p)) (h2 : x ∈ frontier (region (tr w) q)) (h3 : (region (tr w) p ∩ region (tr w) q).Nonempty) :
    region (tr w) p = region (tr w) q := by
  obtain ⟨W, a1, a2, -, a4, a5⟩ := caller_two G hp kp
  obtain ⟨X, b1, b2, -, b4, b5⟩ := caller_two G hq kq
  rw [a5.frontierA] at h1
  rw [b5.frontierA] at h2
  have e : (S11.callerIndex p).1 = (S11.callerIndex q).1 := by
    by_contra hne
    exact disjoint_left.1 (G.walls.apart _ _ _ _ a1 a2 b1 b2 hne) h1 h2
  rw [e, b1] at a1
  obtain rfl := Option.some.inj a1
  by_cases hs : (caller w.2.1 p).interiorSide = (caller w.2.1 q).interiorSide
  · rw [a4, b4]; exact congrArg (fun s => X.side (sideName s)) hs
  · have hs' : (caller w.2.1 q).interiorSide = !(caller w.2.1 p).interiorSide := by
      revert hs; cases (caller w.2.1 p).interiorSide <;> cases (caller w.2.1 q).interiorSide <;> simp
    obtain ⟨z, z1, z2⟩ := h3
    have z2' : z ∈ X.side (sideName (caller w.2.1 q).interiorSide) := b4 ▸ z2
    rw [hs'] at z2'
    exact absurd z2' (disjoint_left.1 a5.disj z1)

/-- The region of a visited caller lies in the region of a root. -/
theorem in_root (G : Good (tr w)) (hV : Tour w V) {m : ℕ} (hm : Visited V m) : ∃ b, region (tr w) m ⊆ region (tr w) (rootCaller w.2.1 b) := by
  obtain ⟨a₀, rfl⟩ := hm
  obtain ⟨a, a1, a2⟩ := P2037.entrance (r := tr w) hV.1 a₀
  rw [P2037.run_caller (r := tr w) hV.1 a2, ← (P2037.fresh_of (r := tr w) hV.1 a1).2.2]
  rcases P2037.below_root a with h | h
  · exact ⟨true, (P2037.below_reg G hV.1 h).trans (reg_enters hV.1.blue).subset⟩
  · exact ⟨false, (P2037.below_reg G hV.1 h).trans (reg_enters hV.1.red).subset⟩

/-- **A caller of kind 0 strictly inside m which a route of m touches is a loop of m.** -/
theorem loop_of (H : Ok w) (hV : Tour w V) {m p : ℕ} (hm : Visited V m) (hp : Met w.2.1 p) (hk : (caller w.2.1 p).kind = 0)
    (hs : region (tr w) p ⊆ region (tr w) m) (hne : region (tr w) p ≠ region (tr w) m) {k : ℕ} {v : ℝ≥0} (hv : (v : ℝ≥0∞) < life w.2 m k)
    (hx : track w.2 m k v ∈ closure (region (tr w) p)) (hx' : track w.2 m k v ∉ region (tr w) p) : region (tr w) p ∈ P2040.loops w.2 m := by
  have G := H.room.good
  have mm := met hV hm
  have N := H.nice m mm
  -- it is no root
  have hoff : Off (tr w) p := by
    refine ⟨hp, hk, fun hi => ?_⟩
    obtain ⟨b', hb', -⟩ := central_caller G (roots G) hp hk hi
    obtain ⟨b, hb⟩ := in_root G hV hm
    have hT := root_two G (roots G)
    have h4 : b' = b := by
      by_contra hbb
      have h5 := hs.trans hb
      rw [hb'] at h5
      cases b <;> cases b' <;> simp only [not_true_eq_false, reduceCtorEq, not_false_eq_true] at hbb
      · obtain ⟨z, hz⟩ := hT.connA.nonempty; exact disjoint_left.1 hT.disj hz (h5 hz)
      · obtain ⟨z, hz⟩ := hT.connB.nonempty; exact disjoint_left.1 hT.disj (h5 hz) hz
    subst h4
    exact hne (hs.antisymm (by rw [hb']; exact hb))
  -- it lies in a cell of the full layer, which the route touches
  obtain ⟨i, hi, hI⟩ := G.layer m mm _ (off_inner G hoff) hs hne
  change P2206.Nice.Ind (tr w) m i at hi
  change region (tr w) p ⊆ P2206.Nice.ring (tr w) m i at hI
  have ht := (P2206.mem_closure_image P2206.Nice.cont N.inj (N.sub_ball hi) (N.ball hv)).1 (closure_mono hI hx)
  obtain ⟨⟨t, σ⟩, κ, h1, h2, h3⟩ := N.loopy.born i hi k v ht
  have e : piece w.2 m k σ t = P2206.Nice.ring (tr w) m i := by rw [P2005.piece_eq (r := tr w) (e := (t, σ)) h1, h3]
  have hB : P2206.Nice.ring (tr w) m i ∈ P2040.loops w.2 m := ⟨k, σ, t, h1.1.1, h1.1.2.1, h2, e.symm⟩
  obtain ⟨q, q1, q2, q3, -⟩ := born H hV hm h1.1.1 h1.1.2.1 h2
  rw [e] at q3
  have hq : track w.2 m k v ∉ region (tr w) q := q3 ▸ N.off hB hv
  have fr : ∀ {l}, Met w.2.1 l → track w.2 m k v ∈ closure (region (tr w) l) → track w.2 m k v ∉ region (tr w) l → track w.2 m k v ∈ frontier (region (tr w) l) :=
    fun {l} hl a b => ⟨a, fun c => b (interior_subset c)⟩
  have := same_region G hp q1 hk q2 (fr hp hx hx') (fr q1 (q3 ▸ closure_mono hI hx) hq) (by
    rw [q3, inter_eq_left.2 hI]; exact (P2072.region_conn (tr w) p).nonempty)
  rw [this, q3]; exact hB

end CriticalFK.P2211
#print axioms CriticalFK.P2211.born
#print axioms CriticalFK.P2211.loop_of
