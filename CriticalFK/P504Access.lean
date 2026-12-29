import CriticalFK.P504Step
import CriticalFK.P504Recursion
import CriticalFK.P503DiskEncoding
import CriticalFK.I01StatementsSpine

/-! Access to the ancestral tips (Lemma 10.3), by induction over the code; J = 3. -/
noncomputable section
open MeasureTheory
open scoped Classical
namespace CriticalFK.P504
open S03 I01 S08 P160 F14 S19

/-- One filling of a segment, with its place in the disk. -/
structure Part (T : Filling) where
  code : DiskCode
  F : Filling
  g : Site F.2 → Site T.2
  rep : Represents code F
  lip : Lip g

def Part.push {R T : Filling} (g : Site R.2 → Site T.2) (hg : Lip g) (P : Part R) : Part T :=
  ⟨P.code, P.F, g ∘ P.g, P.rep, fun n u v h => hg _ _ _ (P.lip _ _ _ h)⟩

/-- The tips of one segment: bounded steps, every filling is rooted near a tip, and the
fillings cover the disk. -/
theorem segment_access (p t : ℕ) (c : DiskCode) (T : Filling) (h : Represents c T) :
    ∃ (s : ℕ → Site T.2) (L : List (Part T)), L.map Part.code = (runSegment p t c).fillings ∧
      s 0 = boundaryVertex T.2 0 ∧
      (∀ i < (runSegment p t c).word.length, Near T.2 3 (s i) (s (i+1))) ∧
      (∀ P ∈ L, ∃ r ≤ (runSegment p t c).word.length,
        Near T.2 3 (s r) (P.g (boundaryVertex P.F.2 0))) ∧
      ∀ v, ∃ P ∈ L, ∃ u, P.g u = v := by
  have stop : ∃ (s : ℕ → Site T.2) (L : List (Part T)), L.map Part.code = [c] ∧
      s 0 = boundaryVertex T.2 0 ∧
      (∀ i < ([] : F14.Word).length, Near T.2 3 (s i) (s (i+1))) ∧
      (∀ P ∈ L, ∃ r ≤ ([] : F14.Word).length,
        Near T.2 3 (s r) (P.g (boundaryVertex P.F.2 0))) ∧
      ∀ v, ∃ P ∈ L, ∃ u, P.g u = v := by
    refine ⟨fun _ => boundaryVertex T.2 0, [⟨c, T, id, h, fun _ _ _ h => h⟩], rfl, rfl,
      fun i hi => absurd hi (Nat.not_lt_zero i), ?_, fun v => ⟨_, List.mem_singleton.2 rfl, v, rfl⟩⟩
    intro P hP
    cases List.mem_singleton.1 hP
    exact ⟨0, Nat.zero_le _, .refl _ _⟩
  induction t generalizing c T with
  | zero => exact stop
  | succ t ih =>
    rw [runSegment]
    split_ifs with hb
    swap
    · exact stop
    obtain ⟨R, S, gR, gS, hR, hS, GR, GS, hc⟩ := code_step c hb.2 T h
    obtain ⟨s, L, h1, h2, h3, h4, h5⟩ := ih c.retained R hR (by
      refine ⟨fun _ => boundaryVertex R.2 0, [⟨_, R, id, hR, fun _ _ _ h => h⟩], rfl, rfl,
        fun i hi => absurd hi (Nat.not_lt_zero i), ?_,
        fun v => ⟨_, List.mem_singleton.2 rfl, v, rfl⟩⟩
      intro P hP
      cases List.mem_singleton.1 hP
      exact ⟨0, Nat.zero_le _, .refl _ _⟩)
    let s' : ℕ → Site T.2 := fun n => match n with
      | 0 => boundaryVertex T.2 0
      | n+1 => gR (s n)
    refine ⟨s', ⟨_, S, gS, hS, GS.1⟩ :: L.map (Part.push gR GR.1), ?_, rfl, ?_, ?_, ?_⟩
    · simp only [SegmentOutput.prepend, List.map_cons, List.map_map, ← h1]; rfl
    · intro i hi
      simp only [SegmentOutput.prepend, List.length_cons] at hi
      cases i with
      | zero =>
        change Near T.2 3 (boundaryVertex T.2 0) (gR (s 0))
        rw [h2]; exact GR.2
      | succ i => exact GR.1 _ _ _ (h3 i (by omega))
    · intro P hP
      rcases List.mem_cons.1 hP with rfl | hP
      · exact ⟨0, Nat.zero_le _, GS.2⟩
      · obtain ⟨P', hP', rfl⟩ := List.mem_map.1 hP
        obtain ⟨r, hr, hn⟩ := h4 P' hP'
        exact ⟨r+1, by simp only [SegmentOutput.prepend, List.length_cons]; omega, GR.1 _ _ _ hn⟩
    · intro v
      rcases hc v with ⟨u, rfl⟩ | ⟨u, rfl⟩
      · obtain ⟨P, hP, u, rfl⟩ := h5 u
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.2 ⟨P, hP, rfl⟩), u, rfl⟩
      · exact ⟨_, List.mem_cons_self, u, rfl⟩

/-- `S19.TutteAccess` for the recursion of a code, in terms of `Near`. -/
def Access {T : Filling} (t : RecursionTree) (tip : List ℕ → ℕ → Site T.2) : Prop :=
  tip [] 0 = boundaryVertex T.2 0 ∧
  (∀ a, nodeAt a t ≠ none → ∀ i < (wordAt t a).length, Near T.2 3 (tip a i) (tip a (i+1))) ∧
  (∀ a i, nodeAt (a ++ [i]) t ≠ none →
    ∃ r ≤ (wordAt t a).length, Near T.2 3 (tip (a ++ [i]) 0) (tip a r)) ∧
  ∀ v, ∃ a, nodeAt a t ≠ none ∧ ∃ r ≤ (wordAt t a).length, Near T.2 3 v (tip a r)

theorem tree_access (c : DiskCode) (hc : c.WellFormed) (T : Filling) (h : Represents c T) :
    ∃ tip, Access (T := T) (diskRecursion c) tip := by
  generalize hn : c.nodes = n
  induction n using Nat.strong_induction_on generalizing c T with
  | h n ih =>
    obtain ⟨s, L, h1, h2, h3, h4, h5⟩ :=
      segment_access c.perimeter (segmentBudget c.perimeter) c T h
    let L' := L.filter fun P => 0 < P.code.perimeter
    have hL : recursiveChildren c = L'.map Part.code := by
      rw [recursiveChildren, balancedSegment, ← h1, List.filter_map]; rfl
    have ih' : ∀ P ∈ L', ∃ tip, Access (T := P.F) (diskRecursion P.code) tip := by
      intro P hP
      have hm : P.code ∈ recursiveChildren c := hL ▸ List.mem_map.2 ⟨P, hP, rfl⟩
      exact ih _ (hn ▸ child_nodes hc hm) _ (children_wf hc hm) _ P.rep rfl
    choose tp htp using ih'
    let tip : List ℕ → ℕ → Site T.2 := fun a r => match a with
      | [] => s r
      | i :: a => if hi : i < L'.length then L'[i].g (tp L'[i] (List.getElem_mem hi) a r)
        else boundaryVertex T.2 0
    have tin : ∀ i (hi : i < L'.length) a r,
        tip (i :: a) r = L'[i].g (tp L'[i] (List.getElem_mem hi) a r) :=
      fun i hi a r => dite_eq_left hi
    have nin : ∀ i (hi : i < L'.length) a,
        nodeAt (i :: a) (diskRecursion c) = nodeAt a (diskRecursion L'[i].code) := by
      intro i hi a
      rw [recursion_eq c hc, nodeAt, hL, List.map_map, List.getElem?_map,
        List.getElem?_eq_getElem hi]
      rfl
    have nout : ∀ i a, nodeAt (i :: a) (diskRecursion c) ≠ none → i < L'.length := by
      intro i a hne
      by_contra hi
      apply hne
      rw [recursion_eq c hc, nodeAt, hL, List.map_map, List.getElem?_map,
        List.getElem?_eq_none (by omega)]
      rfl
    have win : ∀ i (hi : i < L'.length) a,
        wordAt (diskRecursion c) (i :: a) = wordAt (diskRecursion L'[i].code) a := by
      intro i hi a
      simp only [wordAt, nin i hi]
    have w0 : wordAt (diskRecursion c) [] = (balancedSegment c).word := by
      rw [recursion_eq c hc]; rfl
    refine ⟨tip, h2, ?_, ?_, ?_⟩
    · intro a ha i hi
      cases a with
      | nil => rw [w0] at hi; exact h3 i hi
      | cons j a =>
        have hj := nout j a ha
        rw [win j hj] at hi
        rw [nin j hj] at ha
        rw [tin j hj, tin j hj]
        exact L'[j].lip _ _ _ ((htp _ (List.getElem_mem hj)).2.1 a ha i hi)
    · intro a i ha
      cases a with
      | nil =>
        have hi := nout i [] ha
        obtain ⟨r, hr, hn⟩ := h4 _ (List.mem_of_mem_filter (List.getElem_mem hi))
        refine ⟨r, by rw [w0]; exact hr, ?_⟩
        change Near T.2 3 (tip (i :: []) 0) (s r)
        rw [tin i hi, (htp _ (List.getElem_mem hi)).1]
        exact hn.symm
      | cons j a =>
        have hj := nout j (a ++ [i]) ha
        change nodeAt (j :: (a ++ [i])) _ ≠ none at ha
        rw [nin j hj] at ha
        obtain ⟨r, hr, hn⟩ := (htp _ (List.getElem_mem hj)).2.2.1 a i ha
        refine ⟨r, by rw [win j hj]; exact hr, ?_⟩
        change Near T.2 3 (tip (j :: (a ++ [i])) 0) (tip (j :: a) r)
        rw [tin j hj, tin j hj]
        exact L'[j].lip _ _ _ hn
    · intro v
      obtain ⟨P, hP, u, rfl⟩ := h5 v
      by_cases hp : 0 < P.code.perimeter
      · have hP' : P ∈ L' := List.mem_filter.2 ⟨hP, by simpa using hp⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP'
        obtain ⟨a, ha, r, hr, hn⟩ := (htp _ (List.getElem_mem hi)).2.2.2 u
        refine ⟨i :: a, by rw [nin i hi]; exact ha, r, by rw [win i hi]; exact hr, ?_⟩
        rw [tin i hi]
        exact L'[i].lip _ _ _ hn
      · have h0 : P.F.1 = 0 := by
          have := P503.represents_perimeter P.rep; omega
        obtain ⟨r, hr, hn⟩ := h4 P hP
        refine ⟨[], by rw [nodeAt]; exact Option.some_ne_none _, r, by rw [w0]; exact hr, ?_⟩
        rw [P487.point_vertex h0 P.F.2 u (boundaryVertex P.F.2 0)]
        exact hn.symm

/-- Lemma 10.3, access: with J = 3, and for every disk and every tape. -/
theorem AncestralAccess_of : CriticalFK.I01.AncestralAccess := by
  refine ⟨3, fun p => ae_of_all _ fun x => ?_⟩
  have hx := P503.DiskEncoding_of.1 p x.1 x.2
  obtain ⟨tip, h1, h2, h3, h4⟩ := tree_access _ hx.1 _ hx.2.1
  refine ⟨tip, h1.trans (root_site x.1).symm,
    fun a ha i hi => near_distance (h2 a ha i hi), fun a i ha => ?_, fun v => ?_⟩
  · obtain ⟨r, hr, hn⟩ := h3 a i ha
    exact ⟨r, hr, near_distance hn⟩
  · obtain ⟨a, ha, r, hr, hn⟩ := h4 v
    exact ⟨a, ha, r, hr, near_distance hn⟩

#print axioms AncestralAccess_of
end CriticalFK.P504
