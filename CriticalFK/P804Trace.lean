import CriticalFK.P659Located
import CriticalFK.P656Trace

/-! P804: disjoint dart images and loss of the initial active occurrence. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P804
open I01 S03 S08 S48 ST1 P490 P656 P659

theorem bridge_images {n : ℕ+} {M : Decorated n} {z : PeelState M}
    {D E : EmbeddedDisk M} (hz : z.Valid) (h : EmbeddedBridge z D E) :
    (∀ a b, D.dart a ≠ E.dart b) ∧
    (∀ a, sideNumber (D.dart a) ≠ z.frame.active) ∧
    (∀ b, sideNumber (E.dart b) ≠ z.frame.active) := by
  obtain ⟨e,he,hD,hE,_⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro a b hab
    rw [hD,hE] at hab
    have := e.injective (hz.1 hab)
    cases this
  · intro a ha
    rw [hD,← he.2.2.2] at ha
    have := e.injective (hz.1 (sideNumber_injective ha))
    cases this
  · intro b hb
    rw [hE,← he.2.2.2] at hb
    have := e.injective (hz.1 (sideNumber_injective hb))
    cases this

theorem face_images {k : ℕ} {x : FiniteSample k}
    {z : PeelState (representative x.1.1)} {s runs}
    {D E : EmbeddedDisk (representative x.1.1)}
    (hz : z.Valid) (h : EmbeddedFace x z s runs D E) :
    (∀ a b, D.dart a ≠ E.dart b) ∧
    (∀ a, sideNumber (D.dart a) ≠ z.frame.active) ∧
    (∀ b, sideNumber (E.dart b) ≠ z.frame.active) := by
  obtain ⟨_,_,_,e,he,hD,hE,_⟩ := h
  refine ⟨?_,?_,?_⟩
  · intro a b hab
    rw [hD,hE] at hab
    have := e.injective (hz.1 hab)
    cases this
  · intro a ha
    rw [hD,← he.2.2.2] at ha
    have := e.injective (hz.1 (sideNumber_injective ha))
    cases this
  · intro b hb
    rw [hE,← he.2.2.2] at hb
    have := e.injective (hz.1 (sideNumber_injective hb))
    cases this

theorem event_images {k : ℕ} {x : FiniteSample k}
    {z : PeelState (representative x.1.1)} {a : PeelEvent (representative x.1.1)}
    (ha : IsPeelEvent x z a) :
    (∀ b c, a.child.dart b ≠ a.after.disk.dart c) ∧
    (∀ b, sideNumber (a.child.dart b) ≠ z.frame.active) ∧
    (∀ c, sideNumber (a.after.disk.dart c) ≠ z.frame.active) := by
  obtain ⟨hz,_,_,_,h⟩ := ha
  rcases a with ⟨step,inst,C,E⟩
  rcases step with ⟨s,j⟩ | ⟨s,runs⟩ <;> cases inst <;> try contradiction
  · obtain ⟨_,_,_,hB,_⟩ := h
    cases s
    · exact bridge_images hz hB
    · obtain ⟨hsep,hE,hC⟩ := bridge_images hz hB
      exact ⟨fun a b hab => hsep b a hab.symm,hC,hE⟩
  · obtain ⟨_,_,hF,_⟩ := h
    exact face_images hz hF

theorem trace_child_sub {k : ℕ} {x : FiniteSample k} (fuel : ℕ)
    {z : PeelState (representative x.1.1)} {a : PeelEvent (representative x.1.1)}
    (ha : a ∈ peelTrace x fuel z) (b : DiskDart a.child.filling.2) :
    ∃ c, a.child.dart b = z.disk.dart c := by
  induction fuel generalizing z with
  | zero => simp [peelTrace] at ha
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace,hn] at ha
    | some e =>
      obtain ⟨⟨f,_,hf⟩,⟨g,_,hg⟩⟩ := event_sub (nextPeel_some hn)
      simp only [peelTrace,hn,List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨f b,hf b⟩
      · obtain ⟨c,hc⟩ := ih ha
        exact ⟨g c,hc.trans (hg c)⟩

theorem trace_disjoint {k : ℕ} {x : FiniteSample k} (fuel : ℕ)
    (z : PeelState (representative x.1.1)) :
    (peelTrace x fuel z).Pairwise (fun a b => ∀ d e, a.child.dart d ≠ b.child.dart e) := by
  induction fuel generalizing z with
  | zero => simp [peelTrace]
  | succ fuel ih =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace,hn]
    | some a =>
      rw [peelTrace,hn,List.pairwise_cons]
      refine ⟨?_,ih a.after⟩
      intro b hb d e he
      obtain ⟨c,hc⟩ := trace_child_sub fuel hb e
      exact (event_images (nextPeel_some hn)).1 d c (he.trans hc)

theorem trace_misses_active {k : ℕ} {x : FiniteSample k} (fuel : ℕ)
    {z : PeelState (representative x.1.1)} {a : PeelEvent (representative x.1.1)}
    (ha : a ∈ peelTrace x fuel z) :
    z.frame.active ∈ z.disk.boundary ∧
    ∀ b, sideNumber (a.child.dart b) ≠ z.frame.active := by
  cases fuel with
  | zero => simp [peelTrace] at ha
  | succ fuel =>
    cases hn : nextPeel x z with
    | none => simp [peelTrace,hn] at ha
    | some e =>
      have he := nextPeel_some hn
      refine ⟨valid_active he.1,?_⟩
      simp only [peelTrace,hn,List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact (event_images he).2.1
      · intro b hb
        obtain ⟨c,hc⟩ := trace_child_sub fuel ha b
        rw [hc] at hb
        exact (event_images he).2.2 c hb

theorem pairwise_darts {n : ℕ+} {M : Decorated n} {l : List (PeelEvent M)}
    (hl : l.Pairwise (fun a b => ∀ d e, a.child.dart d ≠ b.child.dart e))
    {i j : ℕ} {a b : PeelEvent M} (hi : l[i]? = some a) (hj : l[j]? = some b)
    (hij : i ≠ j) : ∀ d e, a.child.dart d ≠ b.child.dart e := by
  obtain ⟨hi',rfl⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj',rfl⟩ := List.getElem?_eq_some_iff.mp hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact List.pairwise_iff_getElem.mp hl i j hi' hj' hlt
  · intro d e he
    have hh := List.pairwise_iff_getElem.mp hl j i hj' hi' hgt
    exact hh e d he.symm

theorem caller_disjoint {k : ℕ} (x : FiniteSample k)
    (c : FanCaller (representative x.1.1)) :
    (callerTrace x c).Pairwise (fun a b => ∀ d e, a.child.dart d ≠ b.child.dart e) := by
  unfold callerTrace
  cases ht : c.target x with
  | none => exact List.Pairwise.nil
  | some t => exact trace_disjoint _ _

theorem caller_misses {k : ℕ} {x : FiniteSample k}
    {c : FanCaller (representative x.1.1)} {a : PeelEvent (representative x.1.1)}
    (ha : a ∈ callerTrace x c) :
    ∃ i ∈ c.disk.boundary, ∀ b, sideNumber (a.child.dart b) ≠ i := by
  unfold callerTrace at ha
  cases ht : c.target x with
  | none => simp [ht] at ha
  | some t =>
    rw [ht] at ha
    obtain ⟨hb,hn⟩ := trace_misses_active _ ha
    exact ⟨_,hb,hn⟩

end CriticalFK.P804

#print axioms CriticalFK.P804.trace_disjoint
#print axioms CriticalFK.P804.trace_misses_active
