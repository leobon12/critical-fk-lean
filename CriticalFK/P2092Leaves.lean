import CriticalFK.P2092Strip

/-! P2092: the strips of the readers and the places at which the children leave (`Tracks.strip`). -/
noncomputable section
open Set Filter Topology
open scoped Classical BigOperators
namespace CriticalFK.P2092
open I01 P1402 P1893 P1987
open P1302 (callers childStep readsTarget stopStep)
open P1751 (requests)
open P1752 (pieceOf isCut outerOf durOf sweepSet)

variable {c : FiniteChartCode} {Q Q' : ℕ → ℝ} {M : ℕ → MosaicMarks} {X : ℕ → PalmSample} {K : ℕ → RawChartKey c} {s : ChartScales}
variable {σ : ℕ → F14.Side} {β : S12.Address → S12.Address} {L : S12.Address → List ℕ} {ι : S12.Address → ℕ} {B : ℕ → Blueprint} {W : ℕ → Views}

/-- The strips of the caller a. -/
def strips (c : FiniteChartCode) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (K : ℕ → RawChartKey c) (σ : ℕ → F14.Side) (B : ℕ → Blueprint)
    (L : S12.Address → List ℕ) (a : S12.Address) : List Strip := (L a).map fun j => (cutW c Q M X B a j, twinW c Q M X K σ a j)

namespace Scene
variable (H : Scene c Q Q' M X K s σ β L ι B W)
include H

theorem birth_short {a : S12.Address} (ha : a ∈ callers c) : (β a).length ≤ a.length := by
  have := ((flow_of (H.legal 0)).birth_prefix _ a rfl ha).1
  rw [H.view 0 a ha] at this; exact this.length_le

/-- The slices which a caller cuts are counted from outside at it and at its birth. -/
theorem outside {a : S12.Address} (ha : a ∈ callers c) {i j j' : ℕ} (h : j' ∈ ringOf c Q M X a i j) : chunkRank (requests c) j' ∉ P1986.ins c (Q 0) (M 0) (X 0) (β a) := by
  intro hk
  obtain ⟨r, h1, h2, h3⟩ := ringOf_get h
  obtain ⟨i', r', g1, g2, g3, g4⟩ := P1986.ins_above _ (β a) rfl _ hk
  have h5 := P881.rank_inj _ _ h1 (P865.chunk_of_ring h2) g1 g2 g3
  subst h5
  obtain rfl := Option.some.inj (h1.symm.trans g1)
  rcases g4 with ⟨t, u, rfl⟩ | g4
  · simp [P865.isRing] at h2
  · have := H.birth_short ha
    rw [h3] at g4; omega

theorem words {a : S12.Address} (ha : a ∈ callers c) : ∀ p ∈ strips c Q M X K σ B L a, Words (grp c Q M X K (β a)) p.1 p.2 := by
  intro p hp
  obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
  rcases (H.site 0).piece ha hj with ⟨t, u, h1⟩ | ⟨r, l, h1, h2, rfl, -⟩
  · exact H.words_sweep h1 _
  · rcases jump_or h2 with ⟨b, ε, rfl⟩ | h4
    · exact H.words_bridge h1 _
    · exact H.words_ring h1 h4 fun j' hj' => H.outside ha hj'

omit H in
theorem left_eq (a : S12.Address) (n i : ℕ) : left ((strips c Q M X K σ B L a).take n) i = ((L a).take n).flatMap fun j => cutW c Q M X B a j i := by
  rw [left, strips, ← List.map_take, List.flatMap_map]
omit H in
theorem right_eq (a : S12.Address) (n i : ℕ) : right ((strips c Q M X K σ B L a).take n) i = ((L a).take n).flatMap fun j => twinW c Q M X K σ a j i := by
  rw [right, strips, ← List.map_take, List.flatMap_map]

theorem steps_eq {a : S12.Address} (ha : a ∈ callers c) (i : ℕ) : ((B i).sheet a).steps.map Prod.fst = left (strips c Q M X K σ B L a) i ∧
    ((twins c Q M X K σ β L i).sheet a).steps.map Prod.fst = right (strips c Q M X K σ B L a) i := by
  constructor
  · rw [H.left_all ha, left, strips, List.flatMap_map]
  · rw [right, strips, List.flatMap_map]
    change ((L a).flatMap (pieceWord c (Q i) (M i) (X i) (K i) σ a)).map Prod.fst = _
    rw [List.map_flatMap]; rfl

theorem left_len {a : S12.Address} (ha : a ∈ callers c) (n i : ℕ) :
    (left ((strips c Q M X K σ B L a).take n) i).length = width c (mineOf c Q M X i) ((L a).take n) := by
  rw [left_eq]; exact word_length fun j hj => H.cut_length ha i j (List.mem_of_mem_take hj)
theorem right_len {a : S12.Address} (ha : a ∈ callers c) (n i : ℕ) :
    (right ((strips c Q M X K σ B L a).take n) i).length = width c (K i) ((L a).take n) := by
  rw [right_eq]
  exact word_length fun j hj => by
    rw [twinW, List.length_map]; exact (H.site i).word_wide (H.tan.sound i) ha j (List.mem_of_mem_take hj)

/-- A child leaves at a piece of the list, at the same one in all charts. -/
theorem leave {b : S12.Address} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) :
    ∃ (q j : ℕ) (r : MosaicRequest), (L b.dropLast)[q]? = some j ∧ ∀ i, P1986.By c (Q i) (M i) (X i) b j r := by
  obtain ⟨j₀, r₀, B₀⟩ := P1986.by_ex (H.tan.run.draft 0) hb h1 h2
  obtain ⟨-, q, j, r, g1, g2, g3, g4, -, g6, -⟩ := (H.site 0).rep B₀.get B₀.jump
  rw [B₀.addr] at g1 g4 g6
  have h3 := P1921.piece_desig (H.site 0).st B₀.get B₀.jump
  rw [B₀.addr] at h3
  exact ⟨q, j, r, g1, H.tan.run.by_all hb h1 h2 ⟨g2, g3, g4, by rw [B₀.step, h3]; exact g6.symm⟩⟩

theorem born_eq {b : S12.Address} {q j : ℕ} {r : MosaicRequest} (hb : b ∈ callers c) (h1 : b ≠ []) (h2 : b ≠ [0]) (hq : (L b.dropLast)[q]? = some j)
    (hB : ∀ i, P1986.By c (Q i) (M i) (X i) b j r) (i : ℕ) : childStep (X i) b = some (begOf c Q M X i j) ∧
      ∀ k', placeOf c (Q i) (M i) (X i) k' b.dropLast (begOf c Q M X i j) = width c k' ((L b.dropLast).take q) := by
  have h3 := P1921.piece_desig (H.site i).st (hB i).get (hB i).jump
  rw [(hB i).addr, ← (hB i).step] at h3
  exact ⟨by rw [h3, begOf, (hB i).get]; rfl, H.beg_width (P1596.drop_mem hb h1 h2) hq i⟩

/-- **The strips.** -/
theorem strip : ∀ a ∈ callers c, readsTarget c a → ∃ L' : List Strip, (∀ p ∈ L', Words (grp c Q M X K (β a)) p.1 p.2) ∧
    (∀ᶠ i in atTop, ((B i).sheet a).steps.map Prod.fst = left L' i ∧ ((twins c Q M X K σ β L i).sheet a).steps.map Prod.fst = right L' i) ∧
    ∀ b ∈ callers c, b ≠ [] → b ≠ [0] → b.dropLast = a → ∃ n, Leaves (grp c Q M X K) β L' n b ∧
      ∀ᶠ i in atTop, (B i).born b = (left (L'.take n) i).length ∧ (twins c Q M X K σ β L i).born b = (right (L'.take n) i).length := by
  intro a ha _
  refine ⟨strips c Q M X K σ B L a, H.words ha, .of_forall (H.steps_eq ha), ?_⟩
  rintro b hb h1 h2 rfl
  obtain ⟨q, j, r, hq, hB⟩ := H.leave hb h1 h2
  have hn := H.born_eq hb h1 h2 hq hB
  have hj := (hB 0).jump
  have hget := (hB 0).get
  have hL : (strips c Q M X K σ B L b.dropLast)[q]? = some (cutW c Q M X B b.dropLast j, twinW c Q M X K σ b.dropLast j) := by
    rw [strips, List.getElem?_map, hq]; rfl
  refine ⟨q, ?_, .of_forall fun i => ⟨?_, ?_⟩⟩
  · rcases jump_or hj with ⟨a', ε, rfl⟩ | hr
    · have e : a' = b.dropLast := (hB 0).addr
      subst e
      refine .inl ⟨σ j, _, _, ?_, (H.tan.duo _).nat_mem (H.tan.bridge_tied _ hget), (H.tan.duo _).nat_mem (H.tan.bridge_tied _ hget)⟩
      rw [hL]
      refine congrArg some (Prod.ext (funext (H.cut_bridge hget)) (funext fun i => ?_))
      change twinW c Q M X K σ b.dropLast j i = _
      rw [twinW, word_bridge hget]; rfl
    · obtain ⟨f, f', g1, g2, -, -, g5⟩ := H.ring_ties hget hr
      rw [(hB 0).addr] at g1 g2 g5
      refine .inr ⟨σ j, f, f', by rw [hL, g1, g2], ?_, g5 _ fun j' hj' => ?_⟩
      · -- the disk of a ring step is a new caller
        obtain ⟨e, he, h3⟩ := (H.legal 0).kids b hb h1 h2
        obtain ⟨l, h4, h5⟩ := (H.drawn 0).born b hb h1 h2
        obtain ⟨l', e', t, runs, runs', fl, k1, k2, k3, k4, -⟩ := (H.drawn 0).ring j r hget hr
        rw [(hB 0).addr] at k1 k4
        rw [← (hB 0).step, h4, Option.some.injEq] at k1
        subst k1
        rw [h5, k4, Option.some.injEq] at he
        subst he
        rw [← H.view 0 b hb]; exact h3.2
      · refine P1986.ringSet_ins (H.tan.run.draft 0) hb h1 h2 (hB 0) hr (Finset.mem_filter.2 ?_)
        obtain ⟨r', k1, k2, k3⟩ := ringOf_get hj'
        obtain ⟨-, r'', k4, k5, k6, k7⟩ := Finset.mem_filter.1 hj'
        have k8 := P1921.piece_desig (H.site 0).st k1 (P1986.jump_of_ring k2)
        rw [k3, k7] at k8
        refine ⟨P865.mem_rings.2 ⟨r', k1, k2, k3⟩, ?_⟩
        rw [P865.firstAt_eq k1, P865.firstAt_eq hget]
        rw [begOf, hget] at k8
        exact (Option.some.inj k8).symm
  · rw [H.left_len (P1596.drop_mem hb h1 h2), ← (hn i).2]
    obtain ⟨l, h4, h5⟩ := (H.drawn i).born b hb h1 h2
    rw [(hn i).1, Option.some.injEq] at h4
    rw [h5, h4]
  · rw [H.right_len (P1596.drop_mem hb h1 h2), ← (hn i).2]
    change placeOf c (Q i) (M i) (X i) (K i) b.dropLast ((childStep (X i) b).getD 0) = _
    rw [(hn i).1]; rfl

end Scene
end CriticalFK.P2092
