import CriticalFK.P1615State
import CriticalFK.P1158Plan

/-! P1615: `P1158.Gap4`, corresponding routes in two maps with the same outside. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1615
open I01 S03 S08 S48 P490 P656 P659 P1158

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

theorem forall_imp {α β : Type*} {R S : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    (hS : ∀ a ∈ l, ∀ b, R a b → S a b) : List.Forall₂ S l l' := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (hS _ (by simp) _ h) (ih fun a ha => hS a (by simp [ha]))

theorem trace_in (fuel : ℕ) : ∀ z : PeelState (ST1.representative x.2.1.1.1), ∀ a ∈ peelTrace x.2.1 fuel z,
    rg a.child ⊆ rg z.disk ∧ rg a.after.disk ⊆ rg z.disk ∧ a.after.Valid := by
  induction fuel with
  | zero => intro z a ha; simp [peelTrace] at ha
  | succ fuel ih =>
    intro z a ha
    cases hn : nextPeel x.2.1 z with
    | none => simp [peelTrace, hn] at ha
    | some b =>
      have hb := nextPeel_some hn
      obtain ⟨h1, h2, -⟩ := P913.event_split hb
      simp only [peelTrace, hn, List.mem_cons] at ha
      rcases ha with rfl | ha
      · exact ⟨h1, h2, hb.2.1⟩
      · obtain ⟨h3, h4, h5⟩ := ih b.after a ha
        exact ⟨h3.trans h2, h4.trans h2, h5⟩

/-- Routes in disks apart from D. -/
theorem traces_apart (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) {fuel fuel' : ℕ}
    {z : PeelState (ST1.representative x.2.1.1.1)} {z' : PeelState (ST1.representative x'.2.1.1.1)}
    (hz : z.Valid) (hz' : z'.Valid) (hl : Located z.disk) (hl' : Located z'.disk)
    (hE : DiskLift D D' ρ z.disk z'.disk) (hd : Disjoint (rg z.disk) (rg D))
    (hf : z'.frame = frameMap (across h ht).names z.frame)
    (c1 : Fintype.card (DiskDart z.disk.filling.2) < fuel)
    (c2 : Fintype.card (DiskDart z'.disk.filling.2) < fuel') :
    List.Forall₂ (EventLift D D' ρ) (peelTrace x.2.1 fuel z) (peelTrace x'.2.1 fuel' z') := by
  refine forall_imp (traces_related (across h ht) fuel fuel' z z' hz hz' hl hl' ⟨lift_apart h hE hd, hf⟩ false
    (by rw [hE.blue]; simp) c1 c2) ?_
  rintro a ha b ⟨e1, e2, ⟨e3, e4⟩, e5, e6⟩
  obtain ⟨m1, m2, m3⟩ := trace_in fuel z a ha
  have l2 := rel_lift h e3 (by simpa using e6) (hd.mono_left m2)
  exact ⟨e1, rel_lift h e2 (by simpa using e5) (hd.mono_left m1), l2,
    frame_lift (φ := (across h ht).names) h.names.choose_spec m3 l2 e4⟩

/-- Routes in disks which contain D, if D is cut off on the way or later. -/
theorem traces_big (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (fuel : ℕ) : ∀ (fuel' : ℕ)
    (z : PeelState (ST1.representative x.2.1.1.1)) (z' : PeelState (ST1.representative x'.2.1.1.1)),
    z.Valid → z'.Valid → Located z.disk → Located z'.disk → Big D D' ρ z.disk z'.disk →
    z'.frame = frameMap (across h ht).names z.frame → Hits D fuel z →
    Fintype.card (DiskDart z.disk.filling.2) < fuel → Fintype.card (DiskDart z'.disk.filling.2) < fuel' →
    List.Forall₂ (EventLift D D' ρ) (peelTrace x.2.1 fuel z) (peelTrace x'.2.1 fuel' z') := by
  have hφ : ∀ i i', Lab ρ i i' → i' = (across h ht).names i := h.names.choose_spec
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ _ _ c1 _; omega
  | succ fuel ih =>
    intro fuel' z z' hz hz' hl hl' hE hf hh c1 c2
    obtain ⟨fuel', rfl⟩ : ∃ n, fuel' = n + 1 := ⟨fuel' - 1, by omega⟩
    cases hn : nextPeel x.2.1 z with
    | none =>
      cases hn' : nextPeel x'.2.1 z' with
      | none => simp [peelTrace, hn, hn']
      | some b' =>
        exact (nextPeel_none hn (step_bwd h ht hφ hz hl hl' hE hf (hits_none hn hh) (nextPeel_some hn'))).elim
    | some b =>
      have hb := nextPeel_some hn
      have hc := hits_some hn hh
      have hD := hc.imp_right And.left
      cases hn' : nextPeel x'.2.1 z' with
      | none => exact (nextPeel_none hn' (step_fwd h ht hφ hz' hl hl' hE hf hb hD)).elim
      | some b' =>
        have hb' := nextPeel_some hn'
        obtain ⟨he, hfr⟩ := step_lift h ht hφ hl hl' hE hf hb hb' hD
        have k1 := event_smaller hb
        have k2 := event_smaller hb'
        have m1 := (event_located hl hb).2
        have m2 := (event_located hl' hb').2
        simp only [peelTrace, hn, hn']
        refine .cons he ?_
        rcases hc with hc | ⟨hc, hc'⟩
        · exact traces_apart h ht hb.2.1 hb'.2.1 m1 m2 he.after
            ((P913.event_split hb).2.2.mono_left hc).symm hfr (by omega) (by omega)
        · exact ih fuel' _ _ hb.2.1 hb'.2.1 m1 m2 (lift_big h he.after hc) hfr hc' (by omega) (by omega)

theorem enough {y : PalmSample} {E : ED y} (hE : Function.Injective E.dart) :
    Fintype.card (DiskDart E.filling.2) < 6 * (y.1 + 1) + 1 := by
  have hh := Fintype.card_le_of_injective E.dart hE
  rw [P70.tutteSide_card] at hh
  exact Nat.lt_succ_of_le hh

/-- The routes of corresponding callers correspond. -/
theorem Gap4_of : CriticalFK.P1158.Gap4 := by
  intro x x' D D' ρ h ht c c' hv hv' hl hl' hc hD
  have hφ : ∀ i i', Lab ρ i i' → i' = (across h ht).names i := h.names.choose_spec
  have htar := hc.target ht hφ hv hv'
  cases hu : c.target x.2.1 with
  | none =>
    rw [hu] at htar
    have h1 : c'.target x'.2.1 = none := htar
    have h2 : callerTrace x.2.1 c = [] := by simp [callerTrace, hu]
    have h3 : callerTrace x'.2.1 c' = [] := by simp [callerTrace, h1]
    rw [h2, h3]; exact .nil
  | some t =>
    rw [hu] at htar
    have hu' : c'.target x'.2.1 = some ((across h ht).names t) := htar
    have hp : 0 < c.disk.boundary.length := by
      rw [boundary_length]; have := target_perimeter hv (by simp [hu]); omega
    have hf : (start c' ((across h ht).names t)).frame = frameMap (across h ht).names (start c t).frame := by
      change frameAt _ _ _ = frameMap _ (frameAt _ _ _)
      rw [lab_map hφ hc.disk.boundary, hc.source, idxOf_map_perm, frameAt_map hp]
    rw [trace_start hu, trace_start hu']
    rcases hD with hD | ⟨a, g, hg, he⟩
    · exact traces_apart h ht (caller_initial hv hu) (caller_initial hv' hu') hl hl' hc.disk hD hf
        (enough hv.1) (enough hv'.1)
    · obtain ⟨u, hu2, hh⟩ := cut_hits a c g hv hg he
      obtain rfl : t = u := Option.some.inj (hu.symm.trans hu2)
      have hsub : rg D ⊆ rg c.disk := by
        obtain ⟨e, he, hd⟩ := he
        rw [← core_rg hd]
        have h1 := (P913.children_split (x := x.2.1) g).2 (detachedCaller x.2.1 g e) (by
          simp only [callerChildren, List.mem_mergeSort, List.mem_append, List.mem_map]
          exact .inl ⟨e, he, rfl⟩)
        rw [P505.detachedCaller_disk] at h1
        exact h1.trans (P913.descend_subset (x := x.2.1) a hg)
      exact traces_big h ht _ _ _ _ (caller_initial hv hu) (caller_initial hv' hu') hl hl'
        (lift_big h hc.disk hsub) hf hh (enough hv.1) (enough hv'.1)

#print axioms Gap4_of
end CriticalFK.P1615
