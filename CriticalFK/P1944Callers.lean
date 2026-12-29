import CriticalFK.P1944Walk
import CriticalFK.K13Roots

/-! P1944: **the births are the callers** (`callers_of`), deterministic, from `World`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1944
open P1854
open S10 (heightGap HalfNode AuxiliaryField sweepNode)
open P231 (swp)
open P214 (Live)

variable {S : Scene} {τ : Tapes} {w : ℕ} {s : Side} {a : List ℕ} {W : S10.Wall} {n : ℕ}

/-! ### The two roots -/

theorem side_disjoint (R : S10.Wall) {s t : Side} (h : s ≠ t) : Disjoint (points (swp S.field R s []).domain) (points (swp S.field R t []).domain) := by
  change Disjoint (points (S10.sideWindow R s)) (points (S10.sideWindow R t))
  rw [P223.points_sideWindow, P223.points_sideWindow]
  refine Disjoint.preimage _ ?_
  cases s <;> cases t
  · exact absurd rfl h
  · exact disjoint_left.2 fun x hx hy => hy.2 hx
  · exact disjoint_left.2 fun x hx hy => hx.2 hy
  · exact absurd rfl h

/-- Both sides of the central wall are read, by the two roots. -/
theorem root_sides (H : World S τ) : ∃ (σ : Bool → Side) (R : S10.Wall), S11.comparisonWalls S.field S.wall = some R ∧ S10.WallParity false R ∧
    (∀ b, ReadN S τ (b,[]) (swp S.field R (σ b) []) ∧ K13.caller S.bare (rootOf S b) = S11.callerFrom K13.depth S.field S.wall S.wall (σ b) []) ∧
    σ false ≠ σ true := by
  obtain ⟨s₀, R, h1, h2, h3, h4⟩ := H.root false
  obtain ⟨s₁, R', g1, g2, g3, g4⟩ := H.root true
  obtain rfl : R = R' := Option.some.inj (h1.symm.trans g1)
  refine ⟨fun b => if b then s₁ else s₀, R, h1, h2, ?_, ?_⟩
  · rintro (- | -)
    · exact ⟨h3, h4⟩
    · exact ⟨g3, g4⟩
  · intro e
    have e : s₀ = s₁ := e
    have h5 := K13.roots_opposite (H.shape.roots false) (H.shape.roots true)
    rw [canon_side h4, canon_side g4, e] at h5
    cases h6 : decide (s₁ = Side.left) <;> rw [h6] at h5 <;> cases h5

theorem root_region (H : World S τ) {A B : Adr} (h : A.1 ≠ B.1) : region S τ A ≠ region S τ B := by
  obtain ⟨σ, R, -, -, h3, h4⟩ := root_sides H
  have hd : ∀ {b b' : Bool}, b ≠ b' → Disjoint (region S τ (b,[])) (region S τ (b',[])) := fun {b b'} hb => by
    rw [← (h3 b).1.region, ← (h3 b').1.region]
    refine side_disjoint R ?_
    cases b <;> cases b'
    · exact absurd rfl hb
    · exact h4
    · exact h4.symm
    · exact absurd rfl hb
  obtain ⟨b, a⟩ := A
  obtain ⟨b', a'⟩ := B
  intro e
  obtain ⟨D, m, T, hR⟩ := read_all H.step H.good (h3 b).1 a
  obtain ⟨x, hx⟩ := region_nonempty hR
  have h5 := region_sub H.good b [] a hx
  rw [e] at hx
  exact disjoint_left.1 (hd h) h5 (region_sub H.good b' [] a' hx)

/-! ### The clauses -/

theorem once_of (H : World S τ) {A B : Adr} (h : Named S τ A n) (h' : Named S τ B n) : A = B := by
  have e : region S τ A = region S τ B := (cell_region h.toCell).symm.trans (cell_region h'.toCell)
  have hb : A.1 = B.1 := by by_contra hb; exact root_region H hb e
  obtain ⟨b, a⟩ := A
  obtain ⟨b', a'⟩ := B
  obtain rfl : b = b' := hb
  obtain ⟨σ, R, -, -, h3, -⟩ := root_sides H
  rw [region_inj H.step H.good (h3 b).1 e]

/-- A birth reads the node (w,s,a). -/
def Found (S : Scene) (τ : Tapes) (w : ℕ) (s : Side) (a : List ℕ) : Prop :=
  ∃ A W, BornAt S τ A ∧ Canon S.field S.wall w s a W ∧ ReadN S τ A (swp S.field W s a)

/-- **Every node of the walls is found.** -/
theorem all_found (H : World S τ) (h : Canon S.field S.wall w s a W) : Found S τ w s a := by
  obtain ⟨σ, R, h1, h2, h3, h4⟩ := root_sides H
  refine H.tree.ind (Found S τ) ?_ ?_ ?_ w s a W h
  · intro s
    have hs : ∃ b, σ b = s := by
      by_contra hn
      push Not at hn
      have g1 := hn false
      have g2 := hn true
      revert g1 g2 h4
      cases σ false <;> cases σ true <;> cases s <;> simp
    obtain ⟨b, rfl⟩ := hs
    exact ⟨(b,[]), R, born_nil _ _, root_canon h1 h2 _, (h3 b).1⟩
  · rintro w s a W s' hC hl ⟨⟨b, B⟩, W', hB, hC', hR⟩ q1 q2
    obtain rfl : W = W' := Option.some.inj (hC.wall.symm.trans hC'.wall)
    obtain ⟨t, t1, t2, t3, t4⟩ := (twin_at H hC hR).up s' q1 (by rw [below H.tree hC hl]; exact q2)
    rw [below H.tree hC hl] at t3 t4
    obtain ⟨r, i, c, hf, hc, u1, u2⟩ := (H.kids _ hB).up t t1 t2
    have hm : (sweepNode dWin 0 (gift (S.germ b) (τ b) B).field t).mean = S44.cutConst 0 c / heightGap := (eq_div_iff S10.heightGap_pos.ne').2 u2
    exact ⟨(b,B ++ r ++ [i]), W, hf.2, canon_below hC q1 q2,
      kid_reads H hl hR hf hc (t3.trans (region_kid H hR u1)) (t4.trans (congrArg _ hm))⟩
  · rintro w s a W x t X hC ⟨A, W', hB, hC', hR⟩ hX e
    obtain rfl : W = W' := Option.some.inj (hC.wall.symm.trans hC'.wall)
    exact ⟨A, X, hB, hX, hR.same (H.tree.same _ _ _ _ _ _ _ _ hC hX e)⟩

theorem onto_of (H : World S τ) (h : K13.Met S.bare n) : ∃ A, BornAt S τ A ∧ Cell S τ A n := by
  obtain ⟨w, s, a, W, hC, e⟩ := canon_of_met h
  obtain ⟨A, W', hB, hC', hR⟩ := all_found H hC
  obtain rfl : W = W' := Option.some.inj (hC.wall.symm.trans hC'.wall)
  exact ⟨A, hB, cell_of_read h (by rw [canon_node hC e]; exact hR)⟩

theorem root_of (H : World S τ) (b : Bool) : Named S τ (b,[]) (rootOf S b) := by
  obtain ⟨σ, R, h1, h2, h3, -⟩ := root_sides H
  have hC := root_canon h1 h2 (σ b)
  have hk : (K13.caller S.bare (rootOf S b)).kind = 0 := (H.shape.roots b).2.1
  refine ⟨H.shape.cells τ b, ⟨fun _ => rfl, fun _ => hk⟩, fun m hm g1 g2 g3 => ?_⟩
  obtain ⟨w, s, a, W, hM, e⟩ := canon_of_met g1
  have hk' : (K13.caller S.bare m).kind = 0 := g2.2 rfl
  obtain rfl : a = [] := (canon_kind e).1 hk'
  have hn := canon_node hC (h3 b).2
  have hn' := canon_node hM e
  rw [hn, hn'] at g3
  have g3' : S10.sideWindow W s = S10.sideWindow R (σ b) := win_ext g3
  obtain ⟨rfl, rfl⟩ := H.tree.name _ _ _ _ _ _ hM.wall hM.parity h1 h2 g3'
  obtain rfl : R = W := Option.some.inj (h1.symm.trans hM.wall)
  have hr : K13.IsRoot S.bare (!b) m := by
    refine ⟨g1, hk', ?_, ?_⟩
    · obtain ⟨V, t, v1, v2, v3⟩ := index_wall h1 h2 e
      exact (H.tree.name _ _ _ _ _ _ v1 v2 h1 h2 v3).1
    · rw [hn', ← hn]; exact (H.shape.roots b).2.2.2
  exact absurd (Nat.sInf_le hr) (not_le.2 hm)

theorem up_of (H : World S τ) {b : Bool} {a : List ℕ} {i : ℕ} (hB : BornAt S τ (b,a ++ [i])) (hn : Named S τ (b,a ++ [i]) n)
    (hp : (giftAt S τ (b,a ++ [i])).plus = true) : (K13.caller S.bare n).interiorSide = upAt S τ (b,a ++ [i]) := by
  rcases born_split (z := S.germ b) (τ := τ b) hB with h | ⟨B, r, i', h, hB', hf⟩
  · simp at h
  obtain ⟨rfl, h7⟩ := List.append_inj' h rfl
  obtain rfl : i = i' := by simpa using h7
  obtain ⟨w, s, a, W, hN⟩ := birth_node H b B hB'
  obtain ⟨j, c, hj, hc, c1, -, c3, -, -⟩ := exists_piece (H.good (b,B ++ r)) i
  obtain ⟨x, t, e, X, hK, hs⟩ := kid_node H hB' hN hf hc
  have hcp : c.positive = true := (plus_iff (H.good (b,B ++ r)) hc).1 hp
  obtain rfl : e = [] := hK.plus.1 hp
  obtain ⟨x', t', e', X', hC, he⟩ := canon_of_met hn.toCell.bare
  obtain rfl : e' = [] := (canon_kind he).1 (hn.kind.2 hp)
  have hd : (swp S.field X t []).domain = (swp S.field X' t' []).domain := by
    refine win_ext (hK.reads.region.trans ?_)
    rw [← canon_node hC he]; exact (cell_region hn.toCell).symm
  obtain ⟨rfl, rfl⟩ := H.tree.name _ _ _ _ _ _ hK.canon.wall hK.canon.parity hC.wall hC.parity hd
  rw [canon_side he]
  have hu : upAt S τ (b,B ++ r ++ [i]) = decide (0 < S07.sideJump (P650.path (smpAt S τ (b,B ++ r))) j.2 j.1 ∧ j.2 = .right) := by
    unfold upAt
    simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]
    rw [hj]
  rw [hu, decide_eq_decide, hs hcp, c1]
  have h8 := c3.1 hcp
  constructor
  · intro h; refine ⟨h8, ?_⟩; revert h; cases j.2 <;> simp [S07.toBool]
  · rintro ⟨-, h⟩; rw [h]; rfl

/-- **The births are the callers.** -/
theorem callers_of (H : World S τ) : CallersAt S τ where
  named := fun ⟨b, B⟩ hB => by
    obtain ⟨w, s, a, W, hN⟩ := birth_node H b B hB
    exact named_of H.tree hN.canon hN.reads hN.plus
  once := fun _ _ _ _ _ h h' => once_of H h h'
  onto := fun _ h => onto_of H h
  root := root_of H
  up := fun _ _ _ _ hB hn hp => up_of H hB hn hp

end CriticalFK.P1944
