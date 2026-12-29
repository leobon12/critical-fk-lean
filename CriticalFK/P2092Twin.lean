import CriticalFK.P2092Data
import CriticalFK.P1986Kin

/-! P2092: the blueprint of a key k' along one chart x: its pieces, its rings and its words. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P2092
open I01 P1402 P1893 P1987
open P1302 (callers childStep readsTarget stopStep)
open P1751 (requests)
open P1752 (pieceOf isCut outerOf durOf sweepSet)
open P1921 (St)
open P1598 (AtJump)

variable {c : FiniteChartCode} {P P' : ℝ} {m : MosaicMarks} {x : PalmSample} {k' : RawChartKey c}

/-- What the twin asks of its key. -/
structure Fit (c : FiniteChartCode) (P' : ℝ) (k' : RawChartKey c) : Prop where
  one : 1 < P'
  fine : KeyFine c P' k'
  sound : Sound c k'
  outer : ∀ j r, (requests c)[j]? = some r → r.isChunk = true → 1 ≤ val c k' (.outer (chunkRank (requests c) j)) ∧
    0 ≤ val c k' (.outer (chunkRank (requests c) j)) + dsc c k' (chunkRank (requests c) j)
  bridge : ∀ j a ε, (requests c)[j]? = some (.bridge a ε) → 0 ≤ val c k' (.bridge j)
  mark : ∀ b n, (b, n) ∈ c.key.marks → 0 ≤ val c k' (.freshMark (Encodable.encode b) n)
  ring : ∀ S ⊆ Finset.range (requests c).length, |((∑ i ∈ S, discOf c k' i : ℤ) : ℝ)| ≤ P' ^ (3/4 : ℝ)

/-- The runs of the ring with the slices S. -/
def ringRuns (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (k' : RawChartKey c) (S : Finset ℕ) : List ℕ :=
  if h : ∃ runs, RingDrawn c P m x k' S runs ∧ (runs.sum : ℤ) = ∑ i ∈ S, ((outerOf c k' i : ℤ) + discOf c k' i) then h.choose else []

/-- The slices S are pieces of rings which do not meet. -/
def Apart (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (S : Finset ℕ) : Prop :=
  (∀ i ∈ S, ∃ r, (requests c)[i]? = some r ∧ r.isChunk = true ∧ (pieceOf c x P m i r).outerStart < (pieceOf c x P m i r).outerStop) ∧
    ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ r s, (requests c)[i]? = some r → (requests c)[j]? = some s →
      (pieceOf c x P m i r).outerStop ≤ (pieceOf c x P m j s).outerStart ∨ (pieceOf c x P m j s).outerStop ≤ (pieceOf c x P m i r).outerStart

theorem ring_drawn (hc : c.Separable) (F : Fit c P' k') {S : Finset ℕ} (h : Apart c P m x S) : RingDrawn c P m x k' S (ringRuns c P m x k' S) ∧
    ((ringRuns c P m x k' S).sum : ℤ) = ∑ i ∈ S, ((outerOf c k' i : ℤ) + discOf c k' i) := by
  let lo : ℕ → ℕ := fun i => ((requests c)[i]?.map fun r => (pieceOf c x P m i r).outerStart).getD 0
  let hi : ℕ → ℕ := fun i => ((requests c)[i]?.map fun r => (pieceOf c x P m i r).outerStop).getD 0
  let w : ℕ → List ℕ := fun i => sliceRuns k' (chunkRank (requests c) i)
  have hw : ∀ i ∈ S, (w i).length = outerOf c k' i ∧ ((w i).sum : ℤ) = outerOf c k' i + discOf c k' i := fun i hi => by
    obtain ⟨r, h1, h2, -⟩ := h.1 i hi
    obtain ⟨g1, g2⟩ := F.outer i r h1 h2
    obtain ⟨g3, g4⟩ := slice_nums hc F.sound g1 g2
    have e : (outerOf c k' i : ℤ) = val c k' (.outer (chunkRank (requests c) i)) := Int.toNat_of_nonneg (zero_le_one.trans g1)
    exact ⟨by have := g3.trans e.symm; exact_mod_cast this, by rw [e]; exact g4⟩
  have key : ∃ runs, RingDrawn c P m x k' S runs ∧ (runs.sum : ℤ) = ∑ i ∈ S, ((outerOf c k' i : ℤ) + discOf c k' i) := by
    obtain ⟨runs, g1, g2, g3⟩ := ring_ex S lo hi w (fun i hi' => by
      obtain ⟨r, h1, -, h3⟩ := h.1 i hi'
      simpa [lo, hi, h1] using h3) fun i hi' j hj hne => by
        obtain ⟨r, h1, -⟩ := h.1 i hi'
        obtain ⟨s, h2, -⟩ := h.1 j hj
        simpa [lo, hi, h1, h2] using h.2 i hi' j hj hne r s h1 h2
    have hcut : ∀ j ∈ S, cutOf c P m x k' S j = ∑ i ∈ S.filter (fun i => hi i ≤ lo j), (w i).length := fun j hj => by
      obtain ⟨s, h2, -⟩ := h.1 j hj
      refine Finset.sum_congr (Finset.filter_congr fun i hi' => ?_) fun i hi' => (hw i (Finset.mem_filter.1 hi').1).1.symm
      obtain ⟨r, h1, -⟩ := h.1 i hi'
      simp [lo, hi, h1, h2]
    refine ⟨runs, ⟨g1.trans (Finset.sum_congr rfl fun i hi => (hw i hi).1), fun j hj => ?_, fun j hj b i hb => ?_⟩, ?_⟩
    · rw [hcut j hj, ← (hw j hj).1, g3 j hj, (hw j hj).1]; exact (hw j hj).2
    · rw [hcut j hj, ← (hw j hj).1, g3 j hj, ← slice_kept hc b i, hb]
    · rw [g2, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i hi => (hw i hi).2
  rw [ringRuns, dite_eq_left key]
  exact key.choose_spec

theorem mid_apart (h : Draft c P m x) : Apart c P m x (midRing c) := by
  have get : ∀ i ∈ midRing c, ∃ t u, (requests c)[i]? = some (.central t u) := fun i hi => (Finset.mem_filter.1 hi).2
  refine ⟨fun i hi => ?_, fun i hi j hj hne r s h1 h2 => ?_⟩
  · obtain ⟨t, u, h1⟩ := get i hi
    exact ⟨_, h1, rfl, (P1752.slice_facts (P1986.real' h) h1 rfl).1⟩
  · obtain ⟨t, u, h3⟩ := get i hi
    obtain ⟨t', u', h4⟩ := get j hj
    rw [h1] at h3; rw [h2] at h4
    cases h3; cases h4
    exact (P1986.adm' h).separate i _ j _ h1 h2 hne

theorem ring_apart (h : Draft c P m x) (a : S12.Address) (l : ℕ) : Apart c P m x (ringAt c P m x a l) := by
  have G := P1986.st' h
  have get : ∀ i ∈ ringAt c P m x a l, ∃ r, (requests c)[i]? = some r ∧ P865.isRing r = true ∧ r.address = a ∧ (pieceOf c x P m i r).first = l := fun i hi => by
    obtain ⟨r, h1, h2, h3, h4⟩ := (Finset.mem_filter.1 hi).2
    have h5 := P1921.piece_desig G h1 (P865.ring_jump h2).1
    rw [h3] at h5
    exact ⟨r, h1, h2, h3, Option.some.inj (h5.symm.trans h4)⟩
  refine ⟨fun i hi => ?_, fun i hi j hj hne r s h1 h2 => ?_⟩
  · obtain ⟨r, h1, h2, -⟩ := get i hi
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h3, -⟩ := P865.ring_read h2 ((P1986.adm' h).valid i _ h1)
    exact ⟨r, h1, P865.chunk_of_ring h2, h3⟩
  · obtain ⟨r', h3, h4, h5, h6⟩ := get i hi
    obtain ⟨s', h3', h4', h5', h6'⟩ := get j hj
    rw [h1] at h3; rw [h2] at h3'
    cases h3; cases h3'
    exact (P865.compete (P1986.adm' h).toFine h1 h4 h2 (h5'.trans h5.symm) hne.symm).2.2 h4' (h6'.trans h6.symm)

/-- The word of piece number j of the caller a in the twin; σ j the side of the jump j. -/
def pieceWord (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (k' : RawChartKey c) (σ : ℕ → F14.Side) (a : S12.Address) (j : ℕ) : List Item :=
  match (requests c)[j]? with
  | some (.sweep _ _ _) => sweepWord k' (sweepRank (requests c) j)
  | some (.bridge _ _) => [(.bridge (σ j) (val c k' (.bridge j)).toNat, ⟨0, S03.pointDisk⟩)]
  | _ => [(.face (σ j) (ringRuns c P m x k' (ringAt c P m x a ((designatedStep x P (requests c) m a j).getD 0))), ⟨0, S03.pointDisk⟩)]

theorem word_sweep {σ a} {j b t u} (h : (requests c)[j]? = some (.sweep b t u)) : pieceWord c P m x k' σ a j = sweepWord k' (sweepRank (requests c) j) := by
  simp [pieceWord, h]
theorem word_bridge {σ a} {j b ε} (h : (requests c)[j]? = some (.bridge b ε)) :
    pieceWord c P m x k' σ a j = [(.bridge (σ j) (val c k' (.bridge j)).toNat, ⟨0, S03.pointDisk⟩)] := by simp [pieceWord, h]
theorem word_ring {σ a} {j l : ℕ} {r} (h : (requests c)[j]? = some r) (hr : P865.isRing r = true) (hl : designatedStep x P (requests c) m a j = some l) :
    pieceWord c P m x k' σ a j = [(.face (σ j) (ringRuns c P m x k' (ringAt c P m x a l)), ⟨0, S03.pointDisk⟩)] := by
  cases r <;> simp [P865.isRing] at hr <;> simp [pieceWord, h, hl]

theorem jump_or {r : MosaicRequest} (h : r.isJump = true) : (∃ a ε, r = .bridge a ε) ∨ P865.isRing r = true := by
  cases r <;> simp_all [MosaicRequest.isJump, P865.isRing]
theorem sweep_is {r : MosaicRequest} (h : r.isSweep = true) : ∃ a t u, r = .sweep a t u := by
  cases r <;> simp_all [MosaicRequest.isSweep]

/-- A bound for the numbers of the entries. -/
def markMax (c : FiniteChartCode) : ℕ := (c.key.marks.map Prod.snd).sum

/-- **The blueprint of the key k' along the chart x.** L the pieces of the callers, σ the sides of the jumps, β the births. -/
def twin (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (k' : RawChartKey c) (σ : ℕ → F14.Side) (β : S12.Address → S12.Address)
    (L : S12.Address → List ℕ) : Blueprint where
  runs := ringRuns c P m x k' (midRing c)
  born b := placeOf c P m x k' b.dropLast ((childStep x b).getD 0)
  sheet a := {
    source := if β a = a ∧ readsTarget c a then (val c k' (.freshMark (Encodable.encode a) 0)).toNat else 0
    list := if β a = a then (List.range (markMax c)).map fun j =>
      if (a, j + 1) ∈ c.key.marks then (val c k' (.freshMark (Encodable.encode a) (j + 1))).toNat else 0 else []
    steps := (L a).flatMap (pieceWord c P m x k' σ a)
    rest := restOf k' a }

/-- The chart x with the lists of its pieces, its births and the sides of its jumps. -/
structure Site (c : FiniteChartCode) (P : ℝ) (m : MosaicMarks) (x : PalmSample) (σ : ℕ → F14.Side) (β : S12.Address → S12.Address) (L : S12.Address → List ℕ) : Prop where
  sep : c.Separable
  draft : Draft c P m x
  code : codeAt c P m x = c
  row : ∀ a ∈ callers c, Row c P m x a (stopStep c x P m a) (L a)
  side : ∀ j r e, (requests c)[j]? = some r → r.isJump = true → (mosaicTrace x r.address)[(pieceOf c x P m j r).first]? = some e → e.step.side = σ j
  /-- the births which carry a mark -/
  birth : ∀ b n, (b, n) ∈ c.key.marks → b ∈ callers c ∧ β b = b ∧ readsTarget c b

namespace Site
variable {σ : ℕ → F14.Side} {β : S12.Address → S12.Address} {L : S12.Address → List ℕ}

theorem st (H : Site c P m x σ β L) : St c P m x := P1921.st_of (H.draft.whole H.code)

variable (H : Site c P m x σ β L)
include H

/-- The pieces of a caller. -/
theorem piece {a : S12.Address} (ha : a ∈ callers c) {j : ℕ} (hj : j ∈ L a) :
    (∃ t u, (requests c)[j]? = some (.sweep a t u)) ∨ ∃ r l, (requests c)[j]? = some r ∧ r.isJump = true ∧ r.address = a ∧
      (pieceOf c x P m j r).first = l ∧ designatedStep x P (requests c) m a j = some l ∧ AtJump c x P m a l := by
  obtain ⟨r, h1, h2, h3, -⟩ := (H.row a ha).kind j hj
  rcases h3 with h3 | h3
  · obtain ⟨b, t, u, rfl⟩ := sweep_is h3
    cases h2; exact .inl ⟨t, u, h1⟩
  · have := P1921.piece_desig H.st h1 h3
    rw [h2] at this
    exact .inr ⟨r, _, h1, h3, h2, rfl, this, j, r, h1, h3, h2, rfl⟩

omit H in
theorem wide_jump {j r} (h1 : (requests c)[j]? = some r) (h2 : r.isJump = true) : wide c k' j = 1 := ite_eq_right fun h => by
  obtain ⟨s, g1, g2⟩ := P1752.mem_sweepSet.1 h
  rw [h1, Option.some.injEq] at g1
  subst g1; exact not_both h2 g2

omit H in
theorem wide_sweep {j a t u} (h1 : (requests c)[j]? = some (.sweep a t u)) : wide c k' j = durOf c k' j :=
  ite_eq_left (P1752.mem_sweepSet.2 ⟨_, h1, rfl⟩)

theorem word_wide (F : Sound c k') {a : S12.Address} (ha : a ∈ callers c) : ∀ j ∈ L a, (pieceWord c P m x k' σ a j).length = wide c k' j := by
  intro j hj
  rcases H.piece ha hj with ⟨t, u, h1⟩ | ⟨r, l, h1, h2, -, -, h3, -⟩
  · rw [word_sweep h1, wide_sweep h1]
    exact (List.length_map (fun e : Item => S08.forgetStep e.1)).symm.trans (congrArg List.length (sweep_forget H.sep F _))
  · rw [wide_jump h1 h2]
    rcases jump_or h2 with ⟨b, ε, rfl⟩ | h4
    · rw [word_bridge h1]; rfl
    · rw [word_ring h1 h4 h3]; rfl

/-- The representative of a designated jump. -/
theorem rep {j r} (h1 : (requests c)[j]? = some r) (h2 : r.isJump = true) : r.address ∈ callers c ∧ ∃ q j' r', (L r.address)[q]? = some j' ∧ (requests c)[j']? = some r' ∧
    r'.isJump = true ∧ r'.address = r.address ∧ (pieceOf c x P m j' r').first = (pieceOf c x P m j r).first ∧
    designatedStep x P (requests c) m r.address j' = some (pieceOf c x P m j r).first ∧
    ∀ k', placeOf c P m x k' r.address (pieceOf c x P m j r).first = width c k' ((L r.address).take q) := by
  obtain ⟨e, -, -, h3, h4, ha⟩ := H.st.jump_data h1 h2
  obtain ⟨j', hj', r', g1, g2, g3⟩ := (H.row _ ha).jump j _ (P1921.piece_desig H.st h1 h2) (by
    have h3 : (pieceOf c x P m j r).last = (pieceOf c x P m j r).first + 1 := h3
    have h4 : (pieceOf c x P m j r).last ≤ stopStep c x P m r.address := h4
    change (pieceOf c x P m j r).first < _
    omega)
  obtain ⟨q, hq⟩ := List.mem_iff_getElem?.1 hj'
  obtain ⟨r'', k1, k2, -⟩ := (H.row _ ha).kind j' hj'
  rw [g1, Option.some.injEq] at k1
  subst k1
  have g4 := P1921.piece_desig H.st g1 g2
  rw [k2] at g4
  have g5 : (pieceOf c x P m j' r').first = (pieceOf c x P m j r).first := Option.some.inj (g4.symm.trans g3)
  exact ⟨ha, q, j', r', hq, g1, g2, k2, g5, g3, fun k' => g5 ▸ ((H.row _ ha).first q j' r' hq g1).2 k'⟩

end Site
end CriticalFK.P2092
