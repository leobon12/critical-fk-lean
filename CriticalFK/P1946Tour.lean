import CriticalFK.P1946Pass
import CriticalFK.P1946Fresh
import CriticalFK.P1854Plan

/-! P1946: **the tour of the data is the pair of fans** (`P1854.Gap7`), from the clause `Starts`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Side
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1946
open S07 P1854
open K13 (depth)
open S48 (Rim sideAddress)

variable {S : Scene} {τ : Tapes} {D : K13.Data} {A : Adr} {V : K13.Visit}

/-- **One child.** -/
theorem step_visit (hS : Shape S) (hN : NodesAt S τ) (hB : Starts S τ) (hC : CallersAt S τ) (hD : DataFits S τ D) (T : Track S τ D A V) (i : ℕ) :
    ∃ W, (∃ j, V.Cut D.1 i j ∧ K13.Child D.1 V j W) ∧ Track S τ D (sub A i) W := by
  have N := hN.step A
  obtain ⟨j, hj, h1, h2⟩ := N.sizes i
  have hJ : IsJump (pth S τ A) j := ((P142.isJumpEnumeration.2 _).1 j).2 ⟨_, hj⟩
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1
    (show (P650.pc (smpAt S τ A) (num S τ A i)).isSome from N.step.2.2.2.2.2.2.2.2.1 _ (by rw [P650.step_path, hj]; rfl))
  have hc0 : jumpComponent (P650.br (smpAt S τ A)) j.1 j.2 = some c := by
    have := hc
    unfold P650.pc at this
    rw [hj] at this; exact this
  have F := (N.fits _ c hc).1
  have M := T.main hN
  obtain ⟨c', p1, -, p3, p4⟩ := M.parts j.1 j.2 c hJ hc0
  have cut := visit_cut T hN hJ h1 h2
  have hs : sideJump (V.path D.1) j.2 (clk (lenAt S τ A) V.start j.1) = lenAt S τ A * sideJump (pth S τ A) j.2 j.1 := jump M T.len j.2 hJ.1
  have l' : 0 < lenAt S τ (sub A i) := by rw [kid_len hj]; exact mul_pos T.len (abs_pos.2 hJ.2.2)
  have eR : (K13.quantum D.1 V.caller).embed '' (c'.chart '' Metric.ball 0 1) = emb S τ (sub A i) '' Metric.ball 0 1 := by
    rw [p4, ← cht_ball hc, image_image]
    exact image_congr fun z hz => (kid_emb F (Metric.ball_subset_closedBall hz)).symm
  have dd : (giftAt S τ (sub A i)).disk = P650.dsk (smpAt S τ A) (num S τ A i) := by rw [gift_sub]; rfl
  have ez : (K13.quantum D.1 V.caller).embed ((V.branch D.1).exploration.geometry.trunk (clk (lenAt S τ A) V.start j.1)) =
      emb S τ (sub A i) (giftAt S τ (sub A i)).disk.2 := by
    refine (M.trunk j.1 j.2 hJ).trans ?_
    rw [kid_emb F (P1863.circle_closed (root_circle hN _)), dd, cht_root F, N.hang _ j c hj hc]
  -- a birth
  have birth : BornAt S τ (sub A i) → ∃ n z, K13.Names D.1 (emb S τ (sub A i) '' Metric.ball 0 1) (giftAt S τ (sub A i)).plus n ∧ Named S τ (sub A i) n ∧
      Track S τ D (sub A i) ⟨n,0,0,Metric.ball 0 1,true,(giftAt S τ (sub A i)).plus,upAt S τ (sub A i),z⟩ ∧
      z ∈ S04.boundaryCircle ∧ (K13.quantum D.1 n).embed z = emb S τ (sub A i) (giftAt S τ (sub A i)).disk.2 := fun hb => by
    obtain ⟨n, hn⟩ := hC.named _ hb
    obtain ⟨z, z1, z2⟩ := exists_touch hN hD hb hn
    exact ⟨n, z, names_of hD hn, hn, birth_track hS hN hB hD l' hb hn z1 z2, z1, z2⟩
  by_cases hp : 0 < sideJump (pth S τ A) j.2 j.1
  · have hb : BornAt S τ (sub A i) := by
      show (giftAt S τ (sub A i)).rim.birth = A.2 ++ [i]
      rw [kid_rim hj, ite_eq_left hp]; rfl
    have pl : (giftAt S τ (sub A i)).plus = true := by rw [kid_plus hj]; exact decide_eq_true hp
    obtain ⟨n, z, n1, n2, t, z1, z2⟩ := birth hb
    refine ⟨_, ⟨_, cut, c', p1, ?_⟩, t⟩
    dsimp only
    rw [ite_eq_left (by rw [hs]; exact mul_pos T.len hp), eR, ez]
    refine ⟨n, by rw [← pl]; exact n1, rfl, rfl, rfl, rfl, rfl, pl, ?_, z1, z2⟩
    rw [caller_eq hD]; exact (hC.up A.1 A.2 i n hb n2 pl).symm
  · have hn : sideJump (pth S τ A) j.2 j.1 < 0 := lt_of_le_of_ne (not_lt.1 hp) hJ.2.2
    have hs' : ¬0 < sideJump (V.path D.1) j.2 (clk (lenAt S τ A) V.start j.1) := by rw [hs]; exact (mul_neg_of_pos_of_neg T.len hn).le.not_gt
    have er : (giftAt S τ (sub A i)).rim = (giftAt S τ A).rim.pass (pth S τ A) j.1 j.2 (A.2 ++ [i]) := by rw [kid_rim hj, ite_eq_right hp]
    rcases pass_cases (giftAt S τ A).rim (pth S τ A) j (A.2 ++ [i]) with ⟨-, P⟩ | ⟨h, P⟩
    · rw [← er] at P
      refine ⟨_, ⟨_, cut, c', p1, ?_⟩, pass_track hN hB T hj hn hc hc0 P p3 eR⟩
      dsimp only
      have hx : ∃ k, V.Stays D.1 (clk (lenAt S τ A) V.start j.1,j.2) k := by
        obtain ⟨k, hk⟩ := exists_left hN (sub A i)
        refine ⟨k, (visit_stays T hN hJ.1 k).2 ?_⟩
        have h1 : (τ A.1).1 (giftAt S τ (sub A i)).rim.birth (k+1) ∈ Ioo (giftAt S τ (sub A i)).rim.lo (giftAt S τ (sub A i)).rim.hi := hk
        rw [P.birth, P.lo, P.hi] at h1; exact h1
      rw [ite_eq_right hs', ite_eq_left hx]
    · have hb : BornAt S τ (sub A i) := by
        show (giftAt S τ (sub A i)).rim.birth = A.2 ++ [i]
        rw [er, P]; rfl
      have pl : (giftAt S τ (sub A i)).plus = false := by rw [kid_plus hj]; exact decide_eq_false hp
      obtain ⟨n, z, n1, n2, t, z1, z2⟩ := birth hb
      refine ⟨_, ⟨_, cut, c', p1, ?_⟩, t⟩
      dsimp only
      have hx : ¬∃ k, V.Stays D.1 (clk (lenAt S τ A) V.start j.1,j.2) k := by
        rintro ⟨k, hk⟩
        have := (visit_stays T hN hJ.1 k).1 hk
        exact h (this.1.trans this.2)
      rw [ite_eq_right hs', ite_eq_right hx, eR, ez]
      refine ⟨n, by rw [← pl]; exact n1, rfl, rfl, rfl, rfl, rfl, pl, ?_, z1, z2⟩
      show upAt S τ (sub A i) = false
      rw [kid_up hj]; exact decide_eq_false fun h => hp h.1

/-! ### Roots -/

theorem root_iff (hD : DataFits S τ D) (b : Bool) (n : ℕ) : K13.IsRoot D.1 b n ↔ K13.IsRoot S.bare b n := by
  unfold K13.IsRoot
  rw [met_eq hD, caller_eq hD, hD.wall]; rfl

theorem root_eq (hD : DataFits S τ D) (b : Bool) : K13.rootCaller D.1 b = K13.rootCaller S.bare b := by
  unfold K13.rootCaller
  simp only [root_iff hD]

theorem exists_root (hS : Shape S) (hN : NodesAt S τ) (hB : Starts S τ) (hC : CallersAt S τ) (hD : DataFits S τ D) (b : Bool) :
    ∃ V, Track S τ D (b,[]) V ∧ V.Enters D.1 (K13.rootCaller D.1 (!b)) true (K13.caller D.1 (K13.rootCaller D.1 true)).interiorSide D.2 := by
  have hb : BornAt S τ (b,[]) := rfl
  have hn := hC.root b
  have l' : 0 < lenAt S τ (b,[]) := by
    show 0 < S.len * 1
    rw [mul_one]; exact hS.len
  obtain ⟨z, z1, z2⟩ := exists_touch hN hD hb hn
  refine ⟨_, birth_track hS hN hB hD l' hb hn z1 z2, (root_eq hD _).symm, rfl, rfl, rfl, rfl, rfl, ?_, z1, ?_⟩
  · rw [caller_eq hD, root_eq hD]; rfl
  · have e := root_eq hD (!b)
    rw [e, hD.root b]; exact z2

/-! ### All addresses -/

theorem kid_address (b : Bool) (a : List ℕ) (i : ℕ) : K13.kid (sideAddress b a) i = sideAddress b (a ++ [i]) := by
  cases b
  · cases a with
    | nil => rfl
    | cons k a => rfl
  · rfl

theorem address_onto (a : S12.Address) : ∃ b a', a = sideAddress b a' := by
  rcases a with _ | ⟨_ | k, a⟩
  · exact ⟨false, ([] : List ℕ), rfl⟩
  · exact ⟨true, a, rfl⟩
  · exact ⟨false, k :: a, rfl⟩

/-- **`P1854.Gap7` with the clause `Starts`**. -/
theorem gap7_starts : ∀ (S : Scene) (τ : Tapes) (D : K13.Data), Shape S → NodesAt S τ → Starts S τ → CallersAt S τ → DataFits S τ D →
    ∃ V, K13.IsTour D V ∧ ∀ A : Adr, State S τ D A (V (sideAddress A.1 A.2)) := by
  intro S τ D hS hN hB hC hD
  choose V₀ hV₀ hE using exists_root hS hN hB hC hD
  let next : Bool → List ℕ → ℕ → K13.Visit → K13.Visit := fun b a i V =>
    if h : Track S τ D (b,a) V then (step_visit hS hN hB hC hD h i).choose else V
  -- the visits of one side, by the reversed address
  let vis : Bool → List ℕ → K13.Visit := fun b => List.rec (V₀ b) fun i r V => next b r.reverse i V
  have v1 : ∀ b i r, vis b (i :: r) = next b r.reverse i (vis b r) := fun _ _ _ => rfl
  have T : ∀ b r, Track S τ D (b,r.reverse) (vis b r) := by
    intro b r
    induction r with
    | nil => exact hV₀ b
    | cons i r ih =>
      rw [v1, List.reverse_cons]
      show Track S τ D _ (dite _ _ _)
      rw [dite_eq_left ih]
      exact (step_visit hS hN hB hC hD ih i).choose_spec.2
  let W : S12.Address → K13.Visit := fun a => match a with
    | [] => vis false []
    | 0 :: a => vis true a.reverse
    | (k+1) :: a => vis false (k :: a).reverse
  have w1 : ∀ b a, W (sideAddress b a) = vis b a.reverse := by
    intro b a
    cases b
    · cases a <;> rfl
    · rfl
  refine ⟨W, ⟨fun b => ?_, hE false, hE true, fun a i => ?_⟩, fun A => ?_⟩
  · rw [root_iff hD, root_eq hD]
    have := hS.roots (!b)
    unfold rootOf at this
    rwa [Bool.not_not] at this
  · obtain ⟨b, a', rfl⟩ := address_onto a
    have ih := T b a'.reverse
    rw [kid_address, w1, w1, List.reverse_append, List.reverse_singleton, List.singleton_append, v1]
    show ∃ j, _ ∧ K13.Child _ _ _ (dite _ _ _)
    rw [dite_eq_left ih]
    exact (step_visit hS hN hB hC hD ih i).choose_spec.1
  · rw [w1]
    have := T A.1 A.2.reverse
    rw [List.reverse_reverse] at this
    exact this.state hN

end CriticalFK.P1946
#print axioms CriticalFK.P1946.gap7_starts
