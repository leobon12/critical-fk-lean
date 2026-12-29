import CriticalFK.P1827Good

/-! P1827: the sides of the walls with datum 0 modulo 4 colour the loops of the surface; this colouring alternates, and the
bounded side of the central loop is blue. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1827
open I01 S10 P705

theorem cuts_map (f : ST3.Sphere ≃ₜ ST3.Sphere) {K I J : ST3.Loop} (hd : Disjoint I.trace K.trace)
    (h : Cuts (K.map f) (I.map f) (J.map f)) : Cuts K I J := by
  intro p hp q hq hj
  refine h (f p) (by rw [P38.loop_map_trace]; exact mem_image_of_mem _ hp) (f q)
    (by rw [P38.loop_map_trace]; exact mem_image_of_mem _ hq) ?_
  unfold Joins at hj ⊢
  rw [P38.loop_map_trace, ← image_compl_eq f.bijective, ← f.image_connectedComponentIn (disjoint_left.1 hd hp)]
  exact mem_image_of_mem _ hj

/-- The sides of a wall whose loop is an image. -/
theorem wall_side {W : S10.Wall} (hW : W.Valid) {f : ST3.Sphere ≃ₜ ST3.Sphere} {L : ST3.Loop} (hs : L.IsSimple)
    (hi : (OnePoint.infty : ST3.Sphere) ∉ L.trace) (e : W.loop = L.map f) (c : Bool) :
    ∃ s, W.side s = f '' S08.sideDomain L c := by
  have T := P495.sideDomains_twoSides hs hi
  have hne : (S08.sideDomain L c).Nonempty := by cases c; exacts [T.connA.nonempty, T.connB.nonempty]
  obtain ⟨p, hp⟩ := hne
  have hoff : p ∈ L.traceᶜ := T.union.le (by cases c; exacts [.inl hp, .inr hp])
  have hc : connectedComponentIn L.traceᶜ p = S08.sideDomain L c := by
    cases c; exacts [T.compA hp, T.symm.compA hp]
  have h1 : f p ∈ W.loop.traceᶜ := by
    rw [e, P38.loop_map_trace, ← image_compl_eq f.bijective]; exact mem_image_of_mem _ hoff
  have h2 : connectedComponentIn W.loop.traceᶜ (f p) = f '' S08.sideDomain L c := by
    rw [e, P38.loop_map_trace, ← image_compl_eq f.bijective, ← f.image_connectedComponentIn hoff, hc]
  rcases (P209.sides hW .left).union.ge h1 with h | h
  · exact ⟨_, (side_component hW h).symm.trans h2⟩
  · exact ⟨_, (side_component hW h).symm.trans h2⟩

section Sample
variable {g : ReadChart} {s : S09.SphereMarked} {w : WallSample} (hP : Painted g s w) (hG : GoodMarked s)
include hP

theorem wall_of_loop (i : ST3.Occurrence s.1.1.2) : ∃ W, Occurs (walls false w.1) W ∧
    W.loop = (ST3.occurrenceLoop i).map (gaugeMap g s.1) := by
  obtain ⟨u, hu⟩ := gauge_loops g s.1
  obtain ⟨V, hV, hVi⟩ := P706.occurrence_wall (hP.loops ▸ hP.good.enum) (u i)
  obtain ⟨W, hW, h⟩ := hP.good.same.1 V hV
  exact ⟨W, hW, h.1.symm.trans (hVi.trans (hu i))⟩

theorem loop_of_wall {W : S10.Wall} (hW : Occurs (walls false w.1) W) :
    ∃ i : ST3.Occurrence s.1.1.2, W.loop = (ST3.occurrenceLoop i).map (gaugeMap g s.1) := by
  obtain ⟨u, hu⟩ := gauge_loops g s.1
  have h5 : Enumerates w.2 (gaugeTarget g s.1).2 := hP.loops ▸ hP.good.enum
  obtain ⟨V, ⟨n, hn⟩, hV⟩ := hP.good.same.2 W hW
  have hd : 0 < V.loop.diameter := by
    rw [hV.1]
    exact Metric.diam_pos (P209.simple_trace_nontrivial ((hP.good.nice.valid false).1 W hW).1.1)
      (P170.trace_isClosed _).isCompact.isBounded
  have h6 : 0 < (gaugeTarget g s.1).2.multiplicity ⟨V.loop, hd⟩ := by
    have h7 := h5 ⟨V.loop, hd⟩
    have h8 : 0 < ({n | ∃ W', w.2 n = some W' ∧ W'.loop = V.loop} : Set ℕ).encard := encard_pos.2 ⟨n, V, hn, rfl⟩
    rw [← h7] at h8
    exact_mod_cast h8
  let j : ST3.Occurrence (gaugeTarget g s.1).2 := ⟨(⟨V.loop, hd⟩, 0), h6⟩
  refine ⟨u.symm j, ?_⟩
  rw [← hu (u.symm j), u.apply_symm_apply]
  exact hV.1.symm

include hG

/-- **The colouring of the loops by the walls.** -/
theorem exists_colour (hy : s.1.1.2.IsSimpleDisjoint) (h0 : s.2.2 = false) :
    ∃ (W : ST3.Occurrence s.1.1.2 → S10.Wall) (σ : ST3.Occurrence s.1.1.2 → Bool → Side) (col : ST3.Occurrence s.1.1.2 → Bool),
      (∀ i, Occurs (walls false w.1) (W i) ∧ (W i).loop = (ST3.occurrenceLoop i).map (gaugeMap g s.1) ∧
        ∀ c, (W i).side (σ i c) = gaugeMap g s.1 '' S08.sideDomain (ST3.occurrenceLoop i) c ∧
          (Zero4 ((W i).datum (σ i c)) ↔ col i = c)) ∧
      Alternates col ∧ ∀ i, ST3.occurrenceLoop i = s.2.1 → col i = false := by
  set f := gaugeMap g s.1 with hf
  have hS := hP.good.nice.valid false
  choose W hW hWl using wall_of_loop hP
  have hv (i) : (W i).Valid := (hS.1 _ (hW i)).1
  have hsi (i) : (ST3.occurrenceLoop i).IsSimple := (hG.1.2 i).1
  have hin (i) : (OnePoint.infty : ST3.Sphere) ∉ (ST3.occurrenceLoop i).trace := (hG.1.2 i).2.1
  choose σ hσ using fun i c => wall_side (hv i) (hsi i) (hin i) (hWl i) c
  have hop (i) : σ i false = (σ i true).opp := by
    refine (P209.side_cases (σ i true) (σ i false)).resolve_left fun h => ?_
    have T := P495.sideDomains_twoSides (hsi i) (hin i)
    have h1 : f '' S08.sideDomain (ST3.occurrenceLoop i) false = f '' S08.sideDomain (ST3.occurrenceLoop i) true := by
      rw [← hσ, ← hσ, h]
    have h2 := f.injective.image_injective h1
    obtain ⟨p, hp⟩ := T.connA.nonempty
    exact T.disj.le_bot ⟨hp, h2 ▸ hp⟩
  let col : ST3.Occurrence s.1.1.2 → Bool := fun i => decide (Zero4 ((W i).datum (σ i true)))
  have hcol (i c) : Zero4 ((W i).datum (σ i c)) ↔ col i = c := by
    cases c
    · rw [hop]
      have := zero4_opp (hS.1 _ (hW i)).2.1 (σ i true)
      simp only [col, decide_eq_false_iff_not]
      tauto
    · simp only [col, decide_eq_true_iff]
  refine ⟨W, σ, col, fun i => ⟨hW i, hWl i, fun c => ⟨hσ i c, hcol i c⟩⟩, fun i j hij hb c d hc hd => ?_, fun i hi => ?_⟩
  · have hinj {a b : ST3.Loop} (ha : a.IsSimple) (hb : b.IsSimple) (h : a.map f = b.map f) : a = b := by
      refine P192.simple_eq_of_trace ha hb (f.injective.image_injective ?_)
      rw [← P38.loop_map_trace, ← P38.loop_map_trace, h]
    rw [← hcol, ← hcol]
    refine facing_datum hP.good.nice (hW i) (hW j) ?_ ?_ ?_ fun Y hY h1 h2 hcut => ?_
    · rw [hWl, hWl]; exact fun h => occ_ne hy hij (hinj (hsi i) (hsi j) h)
    · rw [hWl, hσ, P38.loop_map_trace]; exact image_mono hc
    · rw [hWl, hσ, P38.loop_map_trace]; exact image_mono hd
    · obtain ⟨k, hk⟩ := loop_of_wall hP hY
      rw [hk, hWl] at h1 h2
      rw [hk, hWl, hWl] at hcut
      have hki : k ≠ i := fun h => h1 (by rw [h])
      have hkj : k ≠ j := fun h => h2 (by rw [h])
      have : k ∈ between i j := ⟨hki, hkj, cuts_map f (hy.2 i k hki.symm) hcut⟩
      rw [hb] at this; exact this
  · -- the central loop
    obtain ⟨V, hV, hVW⟩ := hP.good.same.2 _ (hW i)
    have hL : V.loop = gaugeLoop g s := by rw [hVW.1, hWl, hi]; rfl
    have hoff : s.1.2 0 ∉ (ST3.occurrenceLoop i).trace := (hG.1.2 i).2.2.1
    obtain ⟨c, hc⟩ := P539.side_exists (hsi i) (hin i) hoff
    have h1 : f (s.1.2 0) ∈ V.side (σ i c) := by
      rw [P208.sameWall_side hVW, hσ]; exact mem_image_of_mem _ hc
    have h2 := wallBlue_iff hP.good.valid hV h1
    rw [hL, P208.sameWall_datum hVW, hcol] at h2
    have h3 : markBlue s ↔ c = false := by
      unfold markBlue
      rw [h0, ← hi]; exact P539.side_unique (hsi i) (hin i) hc
    have h4 := h2.symm.trans (hP.blue.trans h3)
    revert h4
    cases col i <;> cases c <;> simp

end Sample
end CriticalFK.P1827
#print axioms CriticalFK.P1827.exists_colour
