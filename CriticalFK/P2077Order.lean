import CriticalFK.P227Complete
import IGBlueprint.Lib.N62_6FinLnk

/-! P2077: a readout shows the order in which the path visits the points of K. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P2077
open S11 P227

/-- The curve visits x not later than y. -/
def Le (P : Curve) (x y : Sph) : Prop := ∃ s t : ℝ, 0 ≤ s ∧ s ≤ t ∧ t ≤ 1 ∧ P.run s = x ∧ P.run t = y

/-- The same, read from a list of records. -/
def Ord (l : List (DirectedRecord Sph)) (x y : Sph) : Prop :=
  (∃ r ∈ l, Le r.portion x y) ∨ ∃ r₁ r₂, [r₁, r₂].Sublist l ∧ x ∈ r₁.portion.trace ∧ y ∈ r₂.portion.trace

theorem zip_pairwise {α : Type*} (f : α → ℝ) : ∀ L : List α, L.Pairwise (fun x y => f x ≤ f y) → (L.zip L.tail).Pairwise fun p q => f p.2 ≤ f q.1
  | [], _ => by simp
  | [_], _ => by simp
  | a :: b :: l, h => by
    have h1 := (List.pairwise_cons.1 h).2
    rw [List.tail_cons, List.zip_cons_cons]
    refine List.pairwise_cons.2 ⟨fun q hq => ?_, by simpa using zip_pairwise f (b :: l) h1⟩
    rcases List.mem_cons.1 (List.of_mem_zip (a := q.1) (b := q.2) hq).1 with e | e
    · rw [e]
    · exact (List.pairwise_cons.1 h1).1 _ e

theorem two_mem {α : Type*} {p q : α} : ∀ {L : List α}, p ∈ L → q ∈ L → p = q ∨ [p, q].Sublist L ∨ [q, p].Sublist L
  | [], h, _ => by simp at h
  | a :: l, hp, hq => by
    have sg : ∀ {r : α}, r ∈ l → [a, r].Sublist (a :: l) := fun h => (List.singleton_sublist.2 h).cons_cons _
    rcases List.mem_cons.1 hp with rfl | hp' <;> rcases List.mem_cons.1 hq with rfl | hq'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (sg hq'))
    · exact Or.inr (Or.inr (sg hp'))
    · exact (two_mem hp' hq').imp id fun h => h.imp (fun h => h.cons _) fun h => h.cons _

theorem le_part {P : Curve} (hP : P.Simple) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) {x y : Sph} :
    Le (P.part u v) x y ↔ ∃ s t : ℝ, u ≤ s ∧ s ≤ t ∧ t ≤ v ∧ P.run s = x ∧ P.run t = y := by
  have fwd : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → ∃ s' t' : ℝ, u ≤ s' ∧ s' ≤ t' ∧ t' ≤ v ∧ P.run s' = (P.part u v).run s ∧ P.run t' = (P.part u v).run t := by
    intro s t h0 h1 h2
    obtain ⟨s', a1, a2, -⟩ := N62_6Fin.part_run P u v huv (t := s) ⟨h0, h1.trans h2⟩
    obtain ⟨t', b1, b2, b3⟩ := N62_6Fin.part_run P u v huv (t := t) ⟨h0.trans h1, h2⟩
    obtain ⟨r, hr, e⟩ := b3.subset (mem_image_of_mem _ (show s ∈ Icc 0 t from ⟨h0, h1⟩))
    have e' : r = s' := hP ⟨hu.trans hr.1, hr.2.trans (b1.2.trans hv)⟩ ⟨hu.trans a1.1, a1.2.trans hv⟩ (e.trans a2)
    exact ⟨s', t', a1.1, e' ▸ hr.2, b1.2, a2.symm, b2.symm⟩
  constructor
  · rintro ⟨s, t, h0, h1, h2, rfl, rfl⟩
    exact fwd s t h0 h1 h2
  · rintro ⟨s, t, h0, h1, h2, rfl, rfl⟩
    have e := N15_1.trace_part P hu huv hv
    obtain ⟨a, ha, ea⟩ := e.superset (mem_image_of_mem P.run (show s ∈ Icc u v from ⟨h0, h1.trans h2⟩))
    obtain ⟨b, hb, eb⟩ := e.superset (mem_image_of_mem P.run (show t ∈ Icc u v from ⟨h0.trans h1, h2⟩))
    rcases le_total a b with h | h
    · exact ⟨a, b, ha.1, h, hb.2, ea, eb⟩
    · obtain ⟨t', s', k0, k1, k2, k3, k4⟩ := fwd b a hb.1 h ha.2
      have I : ∀ {r : ℝ}, u ≤ r → r ≤ v → r ∈ unitInterval := fun p q => ⟨hu.trans p, q.trans hv⟩
      have e1 : t' = t := hP (I k0 (k1.trans k2)) (I (h0.trans h1) h2) (k3.trans eb)
      have e2 : s' = s := hP (I (k0.trans k1) k2) (I h0 (h1.trans h2)) (k4.trans ea)
      have e3 : s = t := le_antisymm h1 (by rw [← e1, ← e2]; exact k1)
      exact ⟨a, a, ha.1, le_rfl, ha.2, ea, by rw [ea, e3]⟩

section
variable {A : List DirectedPortion} {K : Set Sph} {V : Window} {P : Curve}

theorem sorted_pairwise (A : List DirectedPortion) (P : Curve) : (sorted A P).Pairwise fun u v => u.time P ≤ v.time P := by
  have := List.pairwise_mergeSort (le := fun u v : Tok => decide (u.time P ≤ v.time P))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at *; exact h1.trans h2)
    (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) (toks A P)
  simpa [sorted] using this

/-- Every visit of K is in a portion which is read (`P227.covered`, with the time). -/
theorem slot_at (hP : P.Simple) (hB : Band A K (onSphere V) P) (R : Set Sph) (f : SphereMap) {t : ℝ} (ht : t ∈ unitInterval) (hz : P.run t ∈ K) :
    ∃ p ∈ (sorted A P).zip (sorted A P).tail, p.1.time P ≤ t ∧ t ≤ p.2.time P ∧ Read K V (record R f P p.1 p.2) := by
  have hm : ∀ c, c ∈ sorted A P ↔ c ∈ toks A P := fun c => List.mem_mergeSort
  have hp := sorted_pairwise A P
  have hsrc := (hm _).2 (src_mem (A := A) (P := P))
  have htgt := (hm _).2 (tgt_mem (A := A) (P := P))
  obtain ⟨u, v, h, h1, h2⟩ : ∃ u v, (u, v) ∈ (sorted A P).zip (sorted A P).tail ∧ u.time P ≤ t ∧ t ≤ v.time P := by
    cases hs : sorted A P with
    | nil => rw [hs] at hsrc; simp at hsrc
    | cons a l =>
      rw [hs] at hp hsrc htgt
      refine pair_at (fun u => u.time P) (t := t) l a ?_ ?_ ⟨_, htgt, by rw [time_tgt hP]; exact ht.2⟩ hp
      · have : a.time P ≤ Tok.src.time P := by
          rcases List.mem_cons.1 hsrc with e | e
          · rw [← e]
          · exact (List.pairwise_cons.1 hp).1 _ e
        rw [time_src hP] at this
        exact this.trans ht.1
      · rintro rfl
        have e1 := List.mem_singleton.1 hsrc
        have e2 := List.mem_singleton.1 htgt
        cases e1.trans e2.symm
  have n := sorted_next h
  have hpc : P.run t ∈ piece P u v := mem_image_of_mem _ ⟨h1, h2⟩
  have hin := next_stays' hP hB n ⟨_, hpc, hz⟩
  refine ⟨(u, v), h, h1, h2, ?_, ?_⟩
  · show ((P.part _ _).trace ∩ K).Nonempty
    rw [piece_part hP n]; exact ⟨_, hpc, hz⟩
  · show (P.part _ _).trace ⊆ _
    rw [piece_part hP n]; exact hin

/-- **The order of the visits to K is read from the records.** -/
theorem le_iff (hP : P.Simple) (hB : Band A K (onSphere V) P) (R : Set Sph) (f : SphereMap) {x y : Sph} (hx : x ∈ K) (hy : y ∈ K) :
    Le P x y ↔ Ord (anchoredReadout K V R f A P) x y := by
  have hz := zip_pairwise (fun u : Tok => u.time P) _ (sorted_pairwise A P)
  have sp : ∀ {p : Tok × Tok}, p ∈ (sorted A P).zip (sorted A P).tail → 0 ≤ p.1.time P ∧ p.1.time P ≤ p.2.time P ∧ p.2.time P ≤ 1 := fun {p} hp =>
    have n := sorted_next (u := p.1) (v := p.2) hp
    ⟨(Tok.time_spec hP n.left).1.1, n.le, (Tok.time_spec hP n.right).1.2⟩
  rw [readout_sorted]
  constructor
  · rintro ⟨s, t, h0, h1, h2, rfl, rfl⟩
    obtain ⟨p, hp, p1, p2, p3⟩ := slot_at hP hB R f ⟨h0, h1.trans h2⟩ hx
    obtain ⟨q, hq, q1, q2, q3⟩ := slot_at hP hB R f ⟨h0.trans h1, h2⟩ hy
    obtain ⟨a0, a1, a2⟩ := sp hp
    obtain ⟨b0, b1, b2⟩ := sp hq
    have one : t ≤ p.2.time P → Ord ((((sorted A P).zip (sorted A P).tail).map fun x => record R f P x.1 x.2).filter fun r => Read K V r) (P.run s) (P.run t) := fun h => Or.inl ⟨record R f P p.1 p.2,
      List.mem_filter.2 ⟨List.mem_map.2 ⟨p, hp, rfl⟩, decide_eq_true p3⟩, (le_part hP a0 a1 a2).2 ⟨s, t, p1, h1, h, rfl, rfl⟩⟩
    rcases two_mem hp hq with rfl | h | h
    · exact one q2
    · refine Or.inr ⟨record R f P p.1 p.2, record R f P q.1 q.2, ?_, ?_, ?_⟩
      · have := (h.map fun x => record R f P x.1 x.2).filter fun r => decide (Read K V r)
        simpa [p3, q3] using this
      · show _ ∈ (P.part _ _).trace
        rw [N15_1.trace_part _ a0 a1 a2]; exact mem_image_of_mem _ ⟨p1, p2⟩
      · show _ ∈ (P.part _ _).trace
        rw [N15_1.trace_part _ b0 b1 b2]; exact mem_image_of_mem _ ⟨q1, q2⟩
    · have h3 : q.2.time P ≤ p.1.time P := by
        have := hz.sublist h
        exact (List.pairwise_cons.1 this).1 p (by simp)
      exact one ((q2.trans h3).trans a1)
  · rintro (⟨r, hr, h⟩ | ⟨r₁, r₂, h, h1, h2⟩)
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hr).1
      obtain ⟨a0, a1, a2⟩ := sp hp
      obtain ⟨s, t, k0, k1, k2, k3, k4⟩ := (le_part hP a0 a1 a2).1 h
      exact ⟨s, t, a0.trans k0, k1, k2.trans a2, k3, k4⟩
    · obtain ⟨l, hl, e⟩ := List.sublist_map_iff.1 (h.trans List.filter_sublist)
      obtain ⟨p, l', rfl, rfl, e'⟩ := List.map_eq_cons_iff.1 e.symm
      obtain ⟨q, l'', rfl, rfl, e''⟩ := List.map_eq_cons_iff.1 e'
      obtain ⟨a0, a1, a2⟩ := sp (hl.subset (show p ∈ _ by simp))
      obtain ⟨b0, b1, b2⟩ := sp (hl.subset (show q ∈ _ by simp))
      have h3 : p.2.time P ≤ q.1.time P := (List.pairwise_cons.1 (hz.sublist hl)).1 q (by simp)
      change x ∈ (P.part _ _).trace at h1
      change y ∈ (P.part _ _).trace at h2
      rw [N15_1.trace_part _ a0 a1 a2] at h1
      rw [N15_1.trace_part _ b0 b1 b2] at h2
      obtain ⟨s, hs, rfl⟩ := h1
      obtain ⟨t, ht, rfl⟩ := h2
      exact ⟨s, t, a0.trans hs.1, hs.2.trans (h3.trans ht.1), ht.2.trans b2, rfl, rfl⟩

end

end CriticalFK.P2077
#print axioms CriticalFK.P2077.le_iff
