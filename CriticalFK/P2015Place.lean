import CriticalFK.P1959
import CriticalFK.P1961
import CriticalFK.P1986Kin

/-! P2015. Two whole charts with one key, at any marks and with any sides of the jumps: all pieces stand at the same places, and the designated
jumps have the same sizes. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P2015
open I01 P1923
open P1752 (pieceOf reqs)

/-- Two whole charts with one key; the marks and the sides may be different. -/
structure Duo (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (m' : MosaicMarks) (y : PalmSample) : Prop where
  sep : c.Separable
  one : 1 < P
  left : H22.Whole c P m x
  right : H22.Whole c P m' y
  apart : Apart c P m x
  key : rawChartKey c x P m = rawChartKey c y P m'

variable {c : FiniteChartCode} {P : ℝ} {m m' : MosaicMarks} {x y : PalmSample}

namespace Duo
variable (D : Duo c P m x m' y)
include D

theorem width {i : ℕ} {r : MosaicRequest} (hi : (reqs c)[i]? = some r) (hr : r.isSweep = true ∨ r.isJump = true) :
    (pieceOf c x P m i r).first < (pieceOf c x P m i r).last ∧ (pieceOf c y P m' i r).first < (pieceOf c y P m' i r).last ∧
    (pieceOf c x P m i r).last - (pieceOf c x P m i r).first = (pieceOf c y P m' i r).last - (pieceOf c y P m' i r).first := by
  rcases hr with h | h
  · obtain ⟨h1, h2⟩ := P1752.durOf_eq D.left.1 hi h
    obtain ⟨h3, h4⟩ := P1752.durOf_eq D.right.1 hi h
    rw [D.key] at h2
    exact ⟨h1, h3, h2.symm.trans h4⟩
  · obtain ⟨_, -, h1, -⟩ := P1960.jump_get D.left.1 hi h
    obtain ⟨_, -, h2, -⟩ := P1960.jump_get D.right.1 hi h
    omega

/-- **Sweeps and jumps stand at the same places.** -/
theorem place : ∀ (n i : ℕ) (r : MosaicRequest), (reqs c)[i]? = some r → (r.isSweep = true ∨ r.isJump = true) →
    (pieceOf c x P m i r).first = n →
    (pieceOf c x P m i r).first = (pieceOf c y P m' i r).first ∧ (pieceOf c x P m i r).last = (pieceOf c y P m' i r).last := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i r hi hr hn
    obtain ⟨w1, w2, w3⟩ := D.width hi hr
    suffices h : (pieceOf c x P m i r).first = (pieceOf c y P m' i r).first from ⟨h, by omega⟩
    rcases P1959.previous D.left D.apart D.right hi hr with ⟨h1, h2⟩ | ⟨j, s, hj, hs, -, h1, h2⟩
    · rw [h1, h2]
    · have h3 := (D.width hj hs).1
      have := (ih _ (by omega) j s hj hs rfl).2
      omega

theorem first {i : ℕ} {r : MosaicRequest} (hi : (reqs c)[i]? = some r) (hr : r.isSweep = true ∨ r.isJump = true) :
    (pieceOf c x P m i r).first = (pieceOf c y P m' i r).first := (D.place _ i r hi hr rfl).1
theorem last {i : ℕ} {r : MosaicRequest} (hi : (reqs c)[i]? = some r) (hr : r.isSweep = true ∨ r.isJump = true) :
    (pieceOf c x P m i r).last = (pieceOf c y P m' i r).last := (D.place _ i r hi hr rfl).2

/-- The slices have the same two numbers of bases. -/
theorem slice {i : ℕ} {r : MosaicRequest} (hi : (reqs c)[i]? = some r) (hr : r.isChunk = true) :
    P865.outerAt x P m (reqs c) i = P865.outerAt y P m' (reqs c) i ∧ P865.innerAt x P m (reqs c) i = P865.innerAt y P m' (reqs c) i := by
  have hP : (P : ℝ) ≠ 0 := by have := D.one; positivity
  have hlt : chunkRank (reqs c) i < c.key.schema.chunks :=
    (List.getElem?_eq_some_iff.mp (P865.filter_get MosaicRequest.isChunk _ hi hr)).1
  have e : ∀ (z : PalmSample) (n : MosaicMarks), (chartCoordinates c.key z P n).e ⟨_, hlt⟩ =
      P865.innerAt z P n (reqs c) i - P865.outerAt z P n (reqs c) i := by
    intro z n
    change mosaicInner z P c.key.requests n ⟨_, hlt⟩ - mosaicOuter z P c.key.requests n ⟨_, hlt⟩ = _
    simp only [mosaicInner, mosaicOuter, P865.outer_value hi hr, P865.innerAt, P865.outerAt, P865.pieceAt, hi,
      Option.map_some, Option.getD_some]
  have h1 := P1961.lin_outer D.left.1 D.one hi hr
  have h2 := P1961.lin_outer D.right.1 D.one hi hr
  rw [D.key, h2] at h1
  have h3 : P865.outerAt x P m (reqs c) i = P865.outerAt y P m' (reqs c) i := by exact_mod_cast h1.symm
  have h4 := P1189.key_discrepancy D.sep D.left.1 ⟨_, hlt⟩
  have h5 := P1189.key_discrepancy D.sep D.right.1 ⟨_, hlt⟩
  rw [D.key, h5, e, e] at h4
  exact ⟨h3, by omega⟩

/-- The two central lengths. -/
theorem roots : palmBlue x = palmBlue y ∧ palmRed x = palmRed y := by
  obtain ⟨p, hp⟩ := P1960.root_cut D.left.1
  obtain ⟨p', hp'⟩ := P1960.root_cut D.right.1
  obtain ⟨h1, h2⟩ := P865.central_lengths (P865.adm_of D.left.1.1) hp
  obtain ⟨h1', h2'⟩ := P865.central_lengths (P865.adm_of D.right.1.1) hp'
  have hs : ∀ i ∈ P865.centrals (reqs c), P865.outerAt x P m (reqs c) i = P865.outerAt y P m' (reqs c) i ∧
      P865.innerAt x P m (reqs c) i = P865.innerAt y P m' (reqs c) i := fun i hi => by
    obtain ⟨r, h3, h4, -⟩ := P1961.central_chunk hi
    exact D.slice h3 h4
  rw [Finset.sum_congr rfl fun i hi => (hs i hi).1, h1'] at h1
  rw [Finset.sum_congr rfl fun i hi => (hs i hi).2, h2'] at h2
  constructor <;> [exact_mod_cast h1.symm; exact_mod_cast h2.symm]

/-- **The designated jumps have the same sizes.** -/
theorem size {i : ℕ} {r : MosaicRequest} (hi : (reqs c)[i]? = some r) (hr : r.isJump = true) {e e'}
    (he : (mosaicTrace x r.address)[(pieceOf c x P m i r).first]? = some e)
    (he' : (mosaicTrace y r.address)[(pieceOf c y P m' i r).first]? = some e') :
    (∃ s s' k, e.step = .bridge s k ∧ e'.step = .bridge s' k) ∨
    ∃ s s' R R', e.step = .face s R ∧ e'.step = .face s' R' ∧ R.length = R'.length ∧ R.sum = R'.sum := by
  have hP : (P : ℝ) ≠ 0 := by have := D.one; positivity
  obtain ⟨e₁, h1, -, h2, h3⟩ := P1960.jump_get D.left.1 hi hr
  obtain ⟨e₂, h1', -, h2', h3'⟩ := P1960.jump_get D.right.1 hi hr
  obtain rfl := Option.some.inj (he.symm.trans h2)
  obtain rfl := Option.some.inj (he'.symm.trans h2')
  have h4 := P1960.size_key D.left hi hr h1
  rw [D.key, P1960.size_key D.right hi hr h1', div_left_inj' hP] at h4
  have h4 : P1960.outerSize e'.step = P1960.outerSize e.step := by exact_mod_cast h4
  cases hu : isUp r with
  | false =>
    simp only [hu, Bool.false_eq_true, ite_false] at h3 h3'
    obtain ⟨s, k, h3⟩ := h3
    obtain ⟨s', k', h3'⟩ := h3'
    rw [h3, h3'] at h4
    exact .inl ⟨s, s', k, h3, by rw [h3', show k' = k from h4]⟩
  | true =>
    simp only [hu, ite_true] at h3 h3'
    obtain ⟨s, R, h3⟩ := h3
    obtain ⟨s', R', h3'⟩ := h3'
    rw [h3, h3'] at h4
    refine .inr ⟨s, s', R, R', h3, h3', h4.symm, ?_⟩
    have hg := P1986.ring_up hr hu
    have hm : i ∈ P865.rings (reqs c) r.address := P865.mem_rings.2 ⟨r, hi, hg, rfl⟩
    have g1 := (P865.ring_lengths (P865.adm_of D.left.1.1) hm (by rw [P865.firstAt_eq hi]; exact he) h3).2
    have g2 := (P865.ring_lengths (P865.adm_of D.right.1.1) hm (by rw [P865.firstAt_eq hi]; exact he') h3').2
    have hf : ∀ j ∈ P865.rings (reqs c) r.address, P865.firstAt x P m (reqs c) j = P865.firstAt y P m' (reqs c) j := fun j hj => by
      obtain ⟨q, k1, k2, -⟩ := P865.mem_rings.1 hj
      rw [P865.firstAt_eq k1, P865.firstAt_eq k1]
      exact D.first k1 (.inr (P1986.jump_of_ring k2))
    rw [Finset.filter_congr fun j hj => by rw [hf j hj, hf i hm], Finset.sum_congr rfl fun j hj => ?_, g2] at g1
    · exact_mod_cast g1.symm
    · obtain ⟨q, k1, k2, -⟩ := P865.mem_rings.1 (Finset.mem_filter.1 hj).1
      exact (D.slice k1 (P865.chunk_of_ring k2)).2

/-- The slices have the same places in rings of the same length. -/
theorem cut : ∀ (n i : ℕ) (a : MosaicRequest), (reqs c)[i]? = some a → P1752.isCut a = true → P1752.lo_ c x P m i a = n →
    P1752.lo_ c x P m i a = P1752.lo_ c y P m' i a ∧ P1752.hi_ c x P m i a = P1752.hi_ c y P m' i a := by
  have hL := D.left.2.1.2.1
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro i a ha hc hn
    have f1 := P1752.slice_facts D.left.1 ha hc
    have f2 := P1752.slice_facts D.right.1 ha hc
    have w := P1752.outerOf_eq (x := x) (P := P) (m := m) ha hc
    rw [D.key, P1752.outerOf_eq ha hc] at w
    suffices h : P1752.lo_ c x P m i a = P1752.lo_ c y P m' i a from ⟨h, by omega⟩
    by_cases h : ∀ lo hi k, P1752.timeAt a false ≠ some (.mark lo hi k)
    · rw [f1.2.2 h, f2.2.2 h]
    · push Not at h
      obtain ⟨lo, hi, k, h⟩ := h
      obtain ⟨b, hb, hb'⟩ := hL a (List.mem_of_getElem? ha) lo hi k (P1752.begins_time h)
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hb
      obtain ⟨g1, -, g3⟩ := P1752.mark_ring D.left.1 ha hj hc h (P1752.ends_time hb')
      obtain ⟨-, -, g3'⟩ := P1752.mark_ring D.right.1 ha hj hc h (P1752.ends_time hb')
      rw [P1752.spot_cut hc, P1752.spot_cut g1] at g3 g3'
      have g4 : P1752.lo_ c x P m i a = P1752.hi_ c x P m j b := congrArg Prod.fst g3
      have g5 : P1752.lo_ c y P m' i a = P1752.hi_ c y P m' j b := congrArg Prod.fst g3'
      have f3 := P1752.slice_facts D.left.1 hj g1
      rw [g4, g5]
      exact (ih _ (by omega) j b hj g1 rfl).2

/-- **The marks stand at the same spots.** -/
theorem spot {i : ℕ} {a : MosaicRequest} (ha : (reqs c)[i]? = some a) {b : Bool} {lo hi : ℚ} {k : ℕ}
    (hb : P1752.timeAt a b = some (.mark lo hi k)) : P1752.spotAt (pieceOf c x P m i a) b = P1752.spotAt (pieceOf c y P m' i a) b := by
  have sw : ∀ {i a} b, (reqs c)[i]? = some a → a.isSweep = true → P1752.spotAt (pieceOf c x P m i a) b = P1752.spotAt (pieceOf c y P m' i a) b := by
    intro i a b ha hs
    have h1 := D.first ha (.inl hs)
    have h2 := D.last ha (.inl hs)
    unfold P1752.spotAt
    rw [P562.readMosaicPiece_request, P562.readMosaicPiece_request]
    cases a <;> simp [MosaicRequest.isSweep] at hs
    simp only [h1, h2]
  by_cases hc : P1752.isCut a = true
  · obtain ⟨h1, h2⟩ := D.cut _ i a ha hc rfl
    have h3 := P1752.ring_length D.left.1 D.left.2.1.2.1 ha hc
    rw [D.key, ← P1752.ring_length D.right.1 D.left.2.1.2.1 ha hc] at h3
    rw [P1752.spot_cut hc, P1752.spot_cut hc, h1, h2, h3]
  by_cases hs : a.isSweep = true
  · exact sw b ha hs
  obtain ⟨n, t, rfl⟩ : ∃ n t, a = .terminal n t := by
    cases a <;> cases b <;> simp_all [P1752.timeAt, P1752.isCut, MosaicRequest.isSweep]
  obtain rfl : b = false := by cases b <;> simp_all [P1752.timeAt]
  obtain ⟨s, h1, h2⟩ := D.left.2.1.2.1 _ (List.mem_of_getElem? ha) lo hi k (P1752.begins_time hb)
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h1
  have h3 := P1752.ends_time h2
  have e1 := (P1752.spot_same D.left.1 ha hj hb h3).2.2
  have e2 := (P1752.spot_same D.right.1 ha hj hb h3).2.2
  obtain ⟨-, -, hax⟩ := D.left.1.1.1.2.2 i j _ s ha hj _ _ _ _ k (P1752.timeAt_mem hb) (P1752.timeAt_mem h3)
  have h4 : s.isSweep = true := by
    cases s <;> first | rfl | (exfalso; simp [markAxis] at hax; done) | (exfalso; simp [P1300.endsAt] at h2; done)
  exact e1.trans ((sw true hj h4).trans e2.symm)

end Duo
end CriticalFK.P2015
