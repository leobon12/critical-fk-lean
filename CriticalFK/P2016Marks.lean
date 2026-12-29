import CriticalFK.P2016Key

/-! P2016, copy for the `Scene` without `IsProper` of: P2095: the marks of the twin y stand behind the same slices of their rings, or behind the same sweeps and the same number of jumps. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P2016.T2095
open I01 P1402 P1893 P1987
open P1302 (callers childStep entered stopStep codeOf)
open P1752 (pieceOf durOf outerOf sweepSet isCut ringId ringOf lo_ hi_ len_ mem_ringOf same_ring slice_facts ring_apart)
open P1598 (rq pc sI sR sw s_spec cI cR sl c_spec stepAt codeItem sweepItems restOf termDisk InSweep ringRuns)

variable {c : FiniteChartCode} {P P' : ℝ} {m m' : MosaicMarks} {x y : PalmSample} {k' : RawChartKey c} {B : Blueprint} {W : Views}
  {a : S12.Address} {t u : MosaicTime} {j l : ℕ} {r : MosaicRequest}

/-- The slices of a ring which end up to the end of the slice j. -/
def upTo (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (j : ℕ) (r : MosaicRequest) : Finset ℕ :=
  (ringOf (rq c) j).filter fun i => ∃ b, (rq c)[i]? = some b ∧ hi_ c x P m i b ≤ hi_ c x P m j r

theorem midRing_eq (G : P1921.St c P m x) (hj : (rq c)[j]? = some (.central t u)) : midRing c = ringOf (rq c) j := by
  ext i
  rw [mem_ringOf G.real G.link hj rfl, midRing, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, t', u', h⟩
    exact ⟨_, h, rfl, rfl⟩
  · rintro ⟨b, hb, -, h⟩
    rcases same_ring rfl h with ⟨⟨_, _, _, _, _, _, _, h1, -⟩, -⟩ | ⟨_, _, t', u', -, rfl⟩
    · cases h1
    · exact ⟨(List.getElem?_eq_some_iff.1 hb).1, t', u', hb⟩

theorem ringAt_eq (G : P1921.St c P m x) {ε : ℚ} (hj : (rq c)[j]? = some (.chunk a ε t u)) (hl : designatedStep x P (rq c) m a j = some l) :
    ringAt c P m x a l = ringOf (rq c) j := by
  have h1 : some (pc c x P m j (.chunk a ε t u)).first = some l := (P1921.piece_desig G hj rfl).symm.trans hl
  ext i
  rw [mem_ringOf G.real G.link hj rfl, ringAt, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, b, hb, hR, hba, hd⟩
    have hbj : b.isJump = true := (P865.ring_jump hR).1
    have h2 : some (pc c x P m i b).first = some l := by rw [← P1921.piece_desig G hb hbj, hba]; exact hd
    have hf : (pc c x P m i b).first = (pc c x P m j (.chunk a ε t u)).first := Option.some.inj (h2.trans h1.symm)
    refine ⟨b, hb, ?_⟩
    cases b with
    | chunk n ε' t' u' =>
      change n = a at hba
      subst hba
      refine ⟨rfl, ?_⟩
      simp only [ringId, Prod.mk.injEq, true_and]
      exact hf.symm
    | face n ε' =>
      exfalso
      change n = a at hba
      subst hba
      have hij : i ≠ j := by rintro rfl; rw [hj] at hb; cases hb
      have g1 := (P865.compete G.adm.toFine hj rfl hb rfl hij).2.2 rfl hf
      obtain ⟨e, s, runs, -, q2, q3, -, -⟩ := P1598.chunk_face G.real.1 hj rfl rfl
      obtain ⟨e', s', runs', -, q2', q3', -, q5'⟩ := P1598.chunk_face G.real.1 hb rfl rfl
      obtain ⟨o1, o2⟩ := q5' ⟨_, _, rfl⟩
      rw [hf] at q3'
      cases q3.symm.trans q3'
      rw [q2] at q2'
      cases q2'
      obtain ⟨_, e2, _, _, runs2, -, w1, -, -, -, w2, w3, w4, -⟩ := P865.ring_read (r := .chunk n ε t u) rfl (G.adm.valid j _ hj)
      cases q3.symm.trans w1
      rw [q2] at w2
      cases w2
      change (pc c x P m j (.chunk n ε t u)).outerStart < (pc c x P m j (.chunk n ε t u)).outerStop at w3
      change (pc c x P m j (.chunk n ε t u)).outerStop ≤ runs.length at w4
      change (pc c x P m j (.chunk n ε t u)).outerStop ≤ (pc c x P m i (.face n ε')).outerStart ∨
        (pc c x P m i (.face n ε')).outerStop ≤ (pc c x P m j (.chunk n ε t u)).outerStart at g1
      omega
    | _ => simp [P865.isRing] at hR
  · rintro ⟨b, hb, hb', h⟩
    rcases same_ring rfl h with ⟨⟨_, _, _, _, ε', t', u', h2, rfl⟩, hf⟩ | ⟨_, _, _, _, h2, -⟩
    · cases h2
      refine ⟨(List.getElem?_eq_some_iff.1 hb).1, _, hb, rfl, rfl, ?_⟩
      have h3 := P1921.piece_desig G hb rfl
      rw [← h1]
      exact h3.trans (congrArg some hf.symm)
    · cases h2

/-- Disjoint intervals below N. -/
theorem apart_sum (A : Finset ℕ) (lo hi : ℕ → ℕ) (N : ℕ) (h1 : ∀ i ∈ A, hi i ≤ N) (h2 : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i) :
    ∑ i ∈ A, (hi i - lo i) ≤ N := by
  have h3 : ∑ i ∈ A, (hi i - lo i) = (A.biUnion fun i => Finset.Ico (lo i) (hi i)).card := by
    rw [Finset.card_biUnion]
    · simp
    · intro i hi' j hj hij
      rw [Function.onFun, Finset.disjoint_left]
      intro n hn hn'
      simp only [Finset.mem_Ico] at hn hn'
      have := h2 i hi' j hj hij
      omega
  rw [h3]
  refine (Finset.card_le_card (t := Finset.range N) fun n hn => ?_).trans_eq (Finset.card_range N)
  obtain ⟨i, hi', hn⟩ := Finset.mem_biUnion.1 hn
  have := h1 i hi'
  simp only [Finset.mem_Ico] at hn
  exact Finset.mem_range.2 (by omega)

/-- In x the end of a slice is the sum of the slices up to it. -/
theorem upTo_x (G : P1921.St c P m x) (hj : (rq c)[j]? = some r) (hc : isCut r = true) :
    hi_ c x P m j r = ∑ i ∈ upTo c P m x j r, outerOf c (keyOf c P m x) i := by
  obtain ⟨J, h1, -, h3, h4⟩ := P1752.ring_place G.real G.link _ j r hj hc rfl
  refine le_antisymm (h4.le.trans (Finset.sum_le_sum_of_subset fun i hi => ?_)) ?_
  · obtain ⟨b, hb, -, h5⟩ := h3 i hi
    exact Finset.mem_filter.2 ⟨h1 hi, b, hb, h5⟩
  · let f : ℕ → MosaicRequest := fun i => (rq c)[i]?.getD (.fresh [])
    have hf : ∀ i ∈ upTo c P m x j r, (rq c)[i]? = some (f i) ∧ isCut (f i) = true ∧ ringId c x P m j r = ringId c x P m i (f i) ∧
        hi_ c x P m i (f i) ≤ hi_ c x P m j r := fun i hi => by
      obtain ⟨g1, b, g2, g3⟩ := Finset.mem_filter.1 hi
      obtain ⟨b', g4, g5, g6⟩ := (mem_ringOf G.real G.link hj hc).1 g1
      cases g2.symm.trans g4
      have : f i = b := by simp only [f, g2, Option.getD_some]
      rw [this]; exact ⟨g2, g5, g6, g3⟩
    rw [Finset.sum_congr rfl fun i hi => P1752.outerOf_eq (x := x) (P := P) (m := m) (hf i hi).1 (hf i hi).2.1]
    exact apart_sum _ (fun i => lo_ c x P m i (f i)) (fun i => hi_ c x P m i (f i)) _ (fun i hi => (hf i hi).2.2.2) fun i hi i' hi' hne =>
      ring_apart G.real (hf i hi).1 (hf i' hi').1 (hf i hi).2.1 ((hf i hi).2.2.1.symm.trans (hf i' hi').2.2.1) hne

/-- `cutOf` counts the slices before j. -/
theorem cut_upTo (G : P1921.St c P m x) (hj : (rq c)[j]? = some r) (hc : isCut r = true) (k' : RawChartKey c) :
    cutOf c P m x k' (ringOf (rq c) j) j + outerOf c k' j = ∑ i ∈ upTo c P m x j r, outerOf c k' i := by
  have hself : j ∈ ringOf (rq c) j := (mem_ringOf G.real G.link hj hc).2 ⟨r, hj, hc, rfl⟩
  have h0 := slice_facts G.real hj hc
  have e : upTo c P m x j r = insert j ((ringOf (rq c) j).filter fun i => ∃ b b', (rq c)[i]? = some b ∧ (rq c)[j]? = some b' ∧
      (pieceOf c x P m i b).outerStop ≤ (pieceOf c x P m j b').outerStart) := by
    ext i
    rw [upTo, Finset.mem_insert, Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨h1, b, h2, h3⟩
      by_cases hij : i = j
      · exact .inl hij
      · obtain ⟨b', h4, h5, h6⟩ := (mem_ringOf G.real G.link hj hc).1 h1
        cases h2.symm.trans h4
        have h7 := ring_apart G.real h2 hj h5 h6.symm hij
        have h8 := slice_facts G.real h2 h5
        exact .inr ⟨h1, b, r, h2, hj, h7.resolve_right fun h => by omega⟩
    · rintro (rfl | ⟨h1, b, b', h2, h3, h4⟩)
      · exact ⟨hself, r, hj, le_rfl⟩
      · cases hj.symm.trans h3
        exact ⟨h1, b, h2, h4.trans h0.1.le⟩
  have hn : j ∉ (ringOf (rq c) j).filter fun i => ∃ b b', (rq c)[i]? = some b ∧ (rq c)[j]? = some b' ∧
      (pieceOf c x P m i b).outerStop ≤ (pieceOf c x P m j b').outerStart := fun h => by
    obtain ⟨-, b, b', h2, h3, h4⟩ := Finset.mem_filter.1 h
    cases hj.symm.trans h2
    cases hj.symm.trans h3
    exact absurd h4 (not_le.2 h0.1)
  rw [e, Finset.sum_insert hn, add_comm]
  rfl

variable (S : Scene c P m x P' k' m' B W y) (E : Echo c P m x P' k' m' y) (D : Draft c P' m' y)
include S E

/-- **The cuts of a ring of y.** -/
theorem cuts_y (hj : (rq c)[j]? = some r) (hc : isCut r = true) : lo_ c y P' m' j r < hi_ c y P' m' j r ∧
    hi_ c y P' m' j r = ∑ i ∈ upTo c P m x j r, outerOf c k' i ∧ len_ c y P' m' j r = ∑ i ∈ ringOf (rq c) j, outerOf c k' i := by
  have G := st_x S
  have hch : r.isChunk = true := P1752.cut_chunk hc
  have hpos : 0 < outerOf c k' j := S.marked.outer j r hj hch
  obtain ⟨A, runs, h1, h2, h3, h4, h5, h6, h7⟩ := slice_y S E hj hch
  have hA : A = ringOf (rq c) j := by
    rcases h7 with ⟨⟨t, u, rfl⟩, rfl⟩ | ⟨l, hl, hR, rfl⟩
    · exact midRing_eq G hj
    · cases r <;> simp [P1752.isCut, P865.isRing] at hc hR
      exact ringAt_eq G hj hl
  subst hA
  rw [← cut_upTo G hj hc k']
  exact ⟨by change (pc c y P' m' j r).outerStart < (pc c y P' m' j r).outerStop; omega, h5, (h6 hc).trans h1.length⟩

end CriticalFK.P2016.T2095

namespace CriticalFK.P2016.T2095
/-- **Gap 8 of the plan P1987.** -/
theorem Gap8_of : ReadKey := fun _ _ _ _ _ _ _ _ _ _ _ S E D => key_y S E D

#print axioms Gap8_of
end CriticalFK.P2016.T2095
