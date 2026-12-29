import CriticalFK.P1992Start
import CriticalFK.P2067Tree

/-! P2082, part 1 (deterministic): the rims of positive callers of one good exploration, and of two. `wall`: cell and rim of a positive address are a side and the loop of a wall.
`unique`: a loop is the rim of one positive address (and of two for the central one). `cell_match`: if the closed cells of two positive addresses agree in the open set P, up to a homeomorphism, and
the rim of the first lies in P, then rims and cells correspond. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2082
open S10 S11 K13 P231 P1832 P1853 P1864 P1855 P1551
open S04 (boundaryCircle)

/-- What is used of one surface with its exploration. -/
structure Good (r : Tour) (V : S12.Address → Visit) : Prop where
  facts : P2036.TreeFacts r.1
  tour : P2067.Toured r.1 r.2 V
  rim : P1992.Rimmed r
  source : ∀ n g, Met r.2.1 n → (branchOf r.2.1 n g).exploration.geometry.trunk 0 = source r.2.1 n
  marks : Function.Injective r.1.2.1.1.1.2

/-- The rim of the caller of a visit. -/
def loop (r : Tour) (W : Visit) : Set Sph := (quantum r.2.1 W.caller).embed '' boundaryCircle

variable {r r' : Tour} {V V' : S12.Address → Visit}

theorem Good.ready (h : Good r V) : P2036.Ready r.1 r.2 V := h.tour.ready h.facts
theorem Good.core (h : Good r V) (a : S12.Address) : K13.core r.1 a = closure (cell r (V a)) := (h.tour.nodes a).2.1
theorem Good.nest (h : Good r V) : Nest r V := h.rim.sound.nest V h.tour.tour h.core

/-- A positive visit is a fresh visit. -/
theorem enters (h : IsTour r.2 V) : ∀ a, (V a).positive = true → ∃ n b c z, (V a).Enters r.2.1 n b c z := by
  refine address_cases _ (fun _ => ⟨_, _, _, _, h.blue⟩) (fun _ => ⟨_, _, _, _, h.red⟩) fun a i _ hp => ?_
  obtain ⟨j, -, x, -, hW⟩ := h.children a i
  dsimp only at hW
  split_ifs at hW with c1 c2
  · obtain ⟨n, -, hE⟩ := hW; exact ⟨_, _, _, _, hE⟩
  · rw [hW] at hp; cases hp
  · obtain ⟨n, -, hE⟩ := hW; exact ⟨_, _, _, _, hE⟩

/-- **Cell and rim of a positive address.** -/
theorem wall (h : Good r V) {a : S12.Address} (hp : (V a).positive = true) : ∃ W t, Occurs (walls false (signs r)) W ∧ W.Valid ∧ cell r (V a) = W.side t ∧
    loop r (V a) = W.loop.trace ∧ Disjoint (centreOf r) (W.side t) := by
  have hV := h.tour.tour
  obtain ⟨k0, hcell, -⟩ := whole hV a hp
  have hm := visit_met hV a
  obtain ⟨-, W, t, -, -, h3, hv, h5, -, -, -, h9⟩ := region_side h.rim.sound.fine.seen hm k0
  have e := hcell.trans h5
  refine ⟨W, t, h3, hv, e, ?_, h5 ▸ h9⟩
  have inj := P1863.embed_inj h.rim.tour.charts hm
  have hc := (quantum r.2.1 (V a).caller).continuous_embed
  have cB : closure (Metric.ball (0 : ℂ) 1) = Metric.closedBall 0 1 := closure_ball _ one_ne_zero
  have e1 : closure (cell r (V a)) = (quantum r.2.1 (V a).caller).embed '' Metric.closedBall 0 1 := by
    rw [hcell]
    refine Subset.antisymm (closure_minimal (image_mono Metric.ball_subset_closedBall) ((isCompact_closedBall _ _).image hc).isClosed) ?_
    rw [← cB]; exact image_closure_subset_closure_image hc
  rw [← trace_of (P209.sides hv t), ← e, e1, hcell]
  show _ = _ \ ((quantum r.2.1 (V a).caller).embed '' Metric.ball 0 1)
  rw [← inj.image_sdiff_subset Metric.ball_subset_closedBall]
  unfold loop
  congr 1
  ext z
  simp only [Set.mem_sdiff, mem_closedBall_zero_iff, mem_ball_zero_iff, not_lt]
  exact ⟨fun hz => ⟨le_of_eq hz, ge_of_eq hz⟩, fun hz => le_antisymm hz.1 hz.2⟩

/-- The rim of a root is the central loop. -/
theorem root_loop (h : Good r V) {a : S12.Address} (ha : a = [] ∨ a = [0]) : loop r (V a) = centreOf r := by
  have hV := h.tour.tour
  have hp : (V a).positive = true := by rcases ha with rfl | rfl; exacts [hV.blue.positive, hV.red.positive]
  obtain ⟨W, t, h1, h2, h3, h4, -⟩ := wall h hp
  have hs := h.rim.sound.fine.seen
  obtain ⟨b, hb⟩ : ∃ b, IsRoot r.2.1 b (V a).caller := by
    rcases ha with rfl | rfl
    · exact ⟨true, hV.blue.caller ▸ hV.roots true⟩
    · exact ⟨false, hV.red.caller ▸ hV.roots false⟩
  obtain ⟨W', t', g1, g2, g3⟩ := root_side hs hb (centred h.rim.sound.fine.shown)
  obtain ⟨rfl, -⟩ := side_one hs h1 g1 (h3.symm.trans ((whole hV a hp).2.1.trans g2))
  exact h4.trans g3

/-- The rim of another positive caller does not meet the central loop. -/
theorem far_loop (h : Good r V) {a : S12.Address} (hp : (V a).positive = true) (h0 : a ≠ []) (h1 : a ≠ [0]) : Disjoint (centreOf r) (loop r (V a)) := by
  have hs := h.rim.sound.fine.seen
  obtain ⟨W, t, g1, g2, g3, g4, g5⟩ := wall h hp
  have hne := P1992.off_centre h.rim.sound h.tour.tour h.core h0 h1 g1 g3
  obtain ⟨C, c1, c2⟩ := P1992.centre_wall' h.rim.sound
  rw [g4, ← c2]
  refine (hs.nice.valid false).2.2.2 C W c1 g1 fun e => hne ?_
  rw [← e]; exact c2

/-- **One rim, one positive address.** -/
theorem unique (h : Good r V) {a b : S12.Address} (ha : (V a).positive = true) (hb : (V b).positive = true) (e : loop r (V a) = loop r (V b)) (hr : a = [] ↔ b = []) : a = b := by
  have hs := h.rim.sound.fine.seen
  have ne : ∀ {c}, (V c).positive = true → (loop r (V c)).Nonempty := fun _ => ⟨_, 1, one_mem, rfl⟩
  have key : ∀ {a b}, (V a).positive = true → (V b).positive = true → loop r (V a) = loop r (V b) → (a = [] ∨ a = [0]) → b = [] ∨ b = [0] := fun {a b} ha hb e h1 => by
    by_contra hn
    have hd := far_loop h hb (fun k => hn (.inl k)) fun k => hn (.inr k)
    rw [← e, root_loop h h1, disjoint_self] at hd
    have := ne ha
    rw [root_loop h h1] at this
    exact this.ne_empty hd
  by_cases h1 : a = [] ∨ a = [0]
  · rcases h1 with k | k
    · exact k.trans (hr.1 k).symm
    · rcases key ha hb e (.inr k) with k' | k'
      · exact absurd (hr.2 k') (by rw [k]; simp)
      · exact k.trans k'.symm
  have h2 : ¬(b = [] ∨ b = [0]) := fun k => h1 (key hb ha e.symm k)
  obtain ⟨W, t, g1, g2, g3, g4, g5⟩ := wall h ha
  obtain ⟨W', t', f1, f2, f3, f4, f5⟩ := wall h hb
  obtain rfl := P1992.wall_one hs g1 f1 (g4.symm.trans (e.trans f4))
  have ht : t' = t := by
    refine (P209.side_cases t t').resolve_right fun k => ?_
    subst k
    obtain ⟨C, c1, c2⟩ := P1992.centre_wall' h.rim.sound
    have hd := far_loop h ha (fun k => h1 (.inl k)) fun k => h1 (.inr k)
    rw [g4] at hd
    obtain ⟨y, hy⟩ : (centreOf r).Nonempty := by rw [← c2]; exact range_nonempty _
    rcases ((P209.sides g2 t).union.ge (disjoint_left.1 hd hy) : y ∈ W.side t ∪ W.side t.opp) with k | k
    · exact disjoint_left.1 g5 hy k
    · exact disjoint_left.1 f5 hy k
  subst ht
  have ec : cell r (V a) = cell r (V b) := g3.trans f3.symm
  have half : ∀ {a b : S12.Address}, a ≠ [] → a ≠ [0] → cell r (V a) = cell r (V b) → a <+: b := fun {a b} k0 k1 ec => by
    rcases position h.nest k0 k1 b with k | k | k
    · exact k
    · exact absurd ec.ge (over_strict h.tour.tour h.nest k)
    · rw [ec, disjoint_self] at k
      exact absurd k (cell_ne h.tour.tour b).ne_empty
  have p1 := half (fun k => h1 (.inl k)) (fun k => h1 (.inr k)) ec
  have p2 := half (fun k => h2 (.inl k)) (fun k => h2 (.inr k)) ec.symm
  exact p1.eq_of_length (le_antisymm p1.length_le p2.length_le)

/-- Two connected open sets with one edge which meet are equal. -/
theorem same_open {A B L : Set Sph} (oA : IsOpen A) (oB : IsOpen B) (cA : IsPreconnected A) (cB : IsPreconnected B) (eA : closure A \ A = L) (eB : closure B \ B = L)
    (hm : (A ∩ B).Nonempty) : A = B := by
  have key : ∀ {A B : Set Sph}, IsOpen A → IsPreconnected B → closure A \ A = L → closure B \ B = L → (A ∩ B).Nonempty → B ⊆ A := fun {A B} oA cB eA eB hm => by
    have hs : B ⊆ A ∪ (closure A)ᶜ := fun y hy => by
      by_cases k : y ∈ closure A
      · refine .inl (by_contra fun hn => ?_)
        have : y ∈ closure B \ B := by rw [eB, ← eA]; exact ⟨k, hn⟩
        exact this.2 hy
      · exact .inr k
    obtain ⟨x, h1, h2⟩ := hm
    exact cB.subset_left_of_subset_union oA isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hs ⟨x, h2, h1⟩
  exact (key oB cA eB eA (by rwa [inter_comm])).antisymm (key oA cB eA eB hm)

/-- **Rims and cells correspond.** -/
theorem cell_match (h : Good r V) (h' : Good r' V') (f : Sph ≃ₜ Sph) {a b : S12.Address} (ha : (V a).positive = true) (hb : (V' b).positive = true) {P : Set Sph} (hP : IsOpen P)
    (hin : f ⁻¹' loop r (V a) ⊆ P) (hc : K13.core r'.1 b ∩ P = f ⁻¹' K13.core r.1 a ∩ P) :
    loop r' (V' b) = f ⁻¹' loop r (V a) ∧ cell r' (V' b) = f ⁻¹' cell r (V a) := by
  obtain ⟨W, t, g1, g2, g3, g4, -⟩ := wall h ha
  obtain ⟨W', t', f1, f2, f3, f4, -⟩ := wall h' hb
  have S := P209.sides g2 t
  have S' := P209.sides f2 t'
  set A := cell r' (V' b)
  set B := f ⁻¹' cell r (V a)
  have oA : IsOpen A := h'.nest.opens b
  have oB : IsOpen B := (h.nest.opens a).preimage f.continuous
  have cA : IsPreconnected A := by rw [f3]; exact S'.connA.isPreconnected
  have cB : IsPreconnected B := by
    show IsPreconnected (f ⁻¹' cell r (V a))
    rw [← Homeomorph.image_symm, g3]; exact S.connA.isPreconnected.image _ f.symm.continuous.continuousOn
  have eA : closure A \ A = loop r' (V' b) := by rw [f3, trace_of S', f4]
  have clB : closure B = f ⁻¹' closure (cell r (V a)) := (f.preimage_closure _).symm
  have eB : closure B \ B = f ⁻¹' loop r (V a) := by
    rw [clB, ← preimage_sdiff, g3, trace_of S, g4]
  have iB : interior (closure B) = B := by
    rw [clB, ← f.preimage_interior, g3]
    show _ = f ⁻¹' cell r (V a)
    rw [g3]
    exact congrArg (f ⁻¹' ·) (Subset.antisymm (P1761.interior_side S) (interior_maximal subset_closure S.openA))
  rw [h'.core, h.core, ← clB] at hc
  have hsub : f ⁻¹' loop r (V a) ⊆ loop r' (V' b) := fun p hp => by
    have hpP := hin hp
    have hpB : p ∈ closure B \ B := by rw [eB]; exact hp
    have hpA : p ∈ closure A := (hc.ge ⟨hpB.1, hpP⟩).1
    rw [← eA]
    refine ⟨hpA, fun k => hpB.2 ?_⟩
    rw [← iB]
    refine mem_interior.2 ⟨A ∩ P, fun q hq => (hc.le ⟨subset_closure hq.1, hq.2⟩).1, oA.inter hP, k, hpP⟩
  have hloop : f ⁻¹' loop r (V a) = loop r' (V' b) := by
    rw [f4, g4, ← Homeomorph.image_symm, ← P38.loop_map_trace] at hsub ⊢
    exact P209.trace_eq_of_subset (P38.loop_map_simple _ g2.1) f2.1 f2.2 hsub
  refine ⟨hloop.symm, same_open oA oB cA cB eA (eB.trans hloop) ?_⟩
  obtain ⟨p, hp⟩ : (f ⁻¹' loop r (V a)).Nonempty := ⟨f.symm ((quantum r.2.1 (V a).caller).embed 1), by rw [mem_preimage, f.apply_symm_apply]; exact ⟨1, one_mem, rfl⟩⟩
  have hpA : p ∈ closure A := by
    have : p ∈ closure A \ A := by rw [eA]; exact hsub hp
    exact this.1
  obtain ⟨q, q1, q2⟩ := mem_closure_iff.1 hpA P hP (hin hp)
  refine ⟨q, q2, by_contra fun hn => ?_⟩
  have : q ∈ closure B \ B := ⟨(hc.le ⟨subset_closure q2, q1⟩).1, hn⟩
  rw [eB, hloop, ← eA] at this
  exact this.2 q2

end CriticalFK.P2082
