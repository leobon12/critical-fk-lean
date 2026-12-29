import CriticalFK.P472Ends
import CriticalFK.P472Final

/-! P472, part 50: **a good sample gives the physical data**. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.P472
open S05 S44 P112 S04 S07
open P106 (Gen)

variable {d : S05.MarkedD} {g : Geometry} {h : IGBlueprint.HField}

theorem enum_jump {v : CornerPath} {n : ℕ} {t : ℝ≥0} {a : Side} (hn : jumpEnumeration v n = some (t, a)) :
    (t : ℝ≥0∞) < v.1 ∧ contourBefore v a t < contourAfter v a t := by
  have hj : IsJump v (t, a) := ((P142.isJumpEnumeration.2 v).1 (t, a)).2 ⟨n, hn⟩
  refine ⟨hj.2.1, ?_⟩
  rw [P144.after_some hn]; linarith [P144.duration_pos n]

/-- The value at every occurrence lies in the closed disk. -/
theorem Full4.val_le (E : Full4 h d g) (u : Occurrence (branchPath (cutReadout 2 (d, g)))) :
    ‖S09.branchPoint (cutReadout 2 (d, g)) u.val.1 u.val.2‖ ≤ 1 := by
  have S := E.env.smp
  have hv := S.corner
  obtain ⟨⟨a, r⟩, h0, h1⟩ := u
  dsimp only at h0 h1 ⊢
  rcases h1.eq_or_lt with e | h1'
  · rw [e, (S.target_point a).2]; exact S.marks.2.1.le
  have tr : ∀ {t : ℝ≥0}, (t : ℝ≥0∞) < (branchPath (cutReadout 2 (d, g))).1 → ‖completedTrunk (cutReadout 2 (d, g)) t‖ ≤ 1 := fun {t} ht => by
    rw [S.comp_trunk ht]; exact P100.trace_le S.crit.fair S.marks _
  rcases le_or_gt r 1 with k | k
  · rw [front_label d g hv ⟨h0, k⟩]; exact (run_unit S.marks.2.1 _).le
  · obtain ⟨t, ht, b1, b2⟩ := time_of hv k.le h1'
    rcases (P183.before_le_after (branchPath (cutReadout 2 (d, g))) a t).eq_or_lt with e | hlt
    · have := E.tip_val (u := ⟨(a, r), h0, h1⟩) (t := t) ⟨ht, Or.inl (le_antisymm (b2.trans e.symm.le) b1)⟩
      exact (congrArg norm this).trans_le (tr ht)
    · obtain ⟨n, x, q, hx, -, -, -, -, e⟩ := E.child_full ht hlt
      rw [e r ⟨b1, b2⟩]
      have hN : Noncollapsed x.chart := ⟨(E.env.child_cht hx).cont, (E.env.child_cht hx).diff, (E.env.child_cht hx).bij.injOn⟩
      exact mem_closedBall_zero_iff.1 (P149.offspring_image_in_closed_parent (γ := 2) (p := (d, g)) S.marks S.crit.gen.tame S.crit.gen.full0
        (c := pinchChild 2 d g x) (n := n) (by show (rawCut 2 d g n).map _ = _; rw [hx]; rfl) hN _)

/-- **The physical data of a good sample.** -/
theorem Full4.phys (E : Full4 h d g) (hP : Polarity (branchPath (cutReadout 2 (d, g)))) :
    ∃ F U ℓ, Phys (branchPath (cutReadout 2 (d, g))) (S09.branchPoint (cutReadout 2 (d, g))) (completedTrunk (cutReadout 2 (d, g))) F U ℓ := by
  have S := E.env.smp
  have hv := S.corner
  have hd := S.marks
  have hg := S.crit.gen
  obtain ⟨hM, hA⟩ := E.parent_circle
  have hsum := E.parent_sum
  have hl : 0 < sidePath (branchPath (cutReadout 2 (d, g))) .left 0 := (hv.2.2.2.1 0 (by simpa using hv.1)).1
  have hr : 0 < sidePath (branchPath (cutReadout 2 (d, g))) .right 0 := (hv.2.2.2.1 0 (by simpa using hv.1)).2
  have hcont := fun a => E.point_cont a
  have hle := E.val_le
  have htip := fun t u (hu : IsTipCopy (branchPath (cutReadout 2 (d, g))) t u) => E.tip_val hu
  have hlink := E.contact hP.1
  have hsim := S.trunk_simple
  have hfl := fun (a : Side) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) => front_label d g hv (a := a) hu
  have htgt : ∀ u : Occurrence (branchPath (cutReadout 2 (d, g))), IsTargetCopy (branchPath (cutReadout 2 (d, g))) u →
      S09.branchPoint (cutReadout 2 (d, g)) u.val.1 u.val.2 = completedTrunk (cutReadout 2 (d, g)) (branchPath (cutReadout 2 (d, g))).1.toNNReal := fun u hu => by
    rw [← point_occ, P149.cutReadout_target_image 2 (d, g) hv u hu]
    refine (completedTrunk_after (cutReadout 2 (d, g)) _ ?_).symm
    rw [ENNReal.coe_toNNReal hv.2.1.ne]; exact le_rfl
  have hNC : ∀ {n : ℕ} {x : PinchDisk S05.D}, rawCut 2 d g n = some x → Noncollapsed x.chart := fun {n x} hx =>
    ⟨(E.env.child_cht hx).cont, (E.env.child_cht hx).diff, (E.env.child_cht hx).bij.injOn⟩
  have hoff : ∀ {n : ℕ} {x : PinchDisk S05.D}, rawCut 2 d g n = some x → ∀ u : Occurrence (branchPath (cutReadout 2 (d, g))),
      S09.branchPoint (cutReadout 2 (d, g)) u.val.1 u.val.2 ∉ bornRegion d g (rationalPoint n) := fun {n x} hx u => by
    have h1 := P149.occurrenceImage_off_child (γ := 2) (p := (d, g)) hd hg.tame hg.full0 hv (fun m c hc => by
      have hc' : (rawCut 2 d g m).map (pinchChild 2 d g) = some c := hc
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hc'
      exact (show Noncollapsed y.chart from hNC hy)) (c := pinchChild 2 d g x) (n := n) (by show (rawCut 2 d g n).map _ = _; rw [hx]; rfl) u
    rw [point_occ] at h1
    have e : (pinchChild 2 d g x).chart '' IGBlueprint.D = bornRegion d g (rationalPoint n) := (E.env.child_cht hx).bij.image_eq
    rwa [e] at h1
  have hchild := fun (k : ℕ) (t : ℝ≥0) (a : Side) (hk : jumpEnumeration (branchPath (cutReadout 2 (d, g))) k = some (t, a)) =>
    E.child_full (enum_jump hk).1 (enum_jump hk).2
  generalize hb : S09.branchPoint (cutReadout 2 (d, g)) = β at *
  generalize hT : completedTrunk (cutReadout 2 (d, g)) = T at *
  have hlink' : ∀ u w : Occurrence (branchPath (cutReadout 2 (d, g))), Contact (branchPath (cutReadout 2 (d, g))) u w → β u.val.1 u.val.2 = β w.val.1 w.val.2 :=
    fun u w k => by
      have := hlink u w k
      rwa [point_occ, point_occ, hb] at this
  have hlife : (branchPath (cutReadout 2 (d, g))).1 = (cutReadout 2 (d, g)).exploration.lifetime := rfl
  have hsim' : ContinuousOn T (Icc 0 (branchPath (cutReadout 2 (d, g))).1.toNNReal) ∧ InjOn T (Icc 0 (branchPath (cutReadout 2 (d, g))).1.toNNReal) := by
    rw [← hT]; exact hsim
  set v := branchPath (cutReadout 2 (d, g)) with hvd
  -- one child for each slot
  have hex : ∀ k : ℕ, ∃ (n : ℕ) (x : PinchDisk S05.D) (q : ℝ → ℝ), ∀ t a, jumpEnumeration v k = some (t, a) →
      rawCut 2 d g n = some x ∧ (quantumClock 2 d g x.time).toNNReal = t ∧
      ContinuousOn q (Icc (contourBefore v a t) (contourAfter v a t)) ∧ BijOn q (Icc (contourBefore v a t) (contourAfter v a t)) (Icc 0 x.perimeter) ∧
      ((q (contourBefore v a t) = 0 ∧ q (contourAfter v a t) = x.perimeter) ∨ (q (contourBefore v a t) = x.perimeter ∧ q (contourAfter v a t) = 0)) ∧
      ∀ u ∈ Icc (contourBefore v a t) (contourAfter v a t), β a u = (pinchChild 2 d g x).image (q u) := fun k => by
    cases hk : jumpEnumeration v k with
    | none =>
      exact ⟨0, ⟨d.1, 0, false, false, 0, 0, id, fun _ => 0, 0⟩, id, fun t a hj => by cases hj⟩
    | some j =>
      obtain ⟨t, a⟩ := j
      obtain ⟨n, x, q, k1⟩ := hchild k t a hk
      refine ⟨n, x, q, fun t' a' e => ?_⟩
      cases e
      exact k1
  choose N X Q hX using hex
  have hNi : ∀ k m j j', jumpEnumeration v k = some j → jumpEnumeration v m = some j' → N k = N m → k = m := by
    rintro k m ⟨t, a⟩ ⟨t', a'⟩ hk hm e
    obtain ⟨p1, p2, -⟩ := hX k t a hk
    obtain ⟨q1, q2, -⟩ := hX m t' a' hm
    rw [e, q1] at p1
    have e1 : X m = X k := Option.some.inj p1
    rw [e1, p2] at q2
    have hjk := (P142.isJumpEnumeration.2 v)
    have e2 := P144.jump_same_time hv ((hjk.1 (t, a)).2 ⟨k, hk⟩) ((hjk.1 (t', a')).2 ⟨m, hm⟩) q2
    exact hjk.2 k m _ hk (e2 ▸ hm)
  have hrim : ∀ {n : ℕ} {x : PinchDisk S05.D}, rawCut 2 d g n = some x → incomingPrime d g x ∈ boundaryCircle := fun {n x} hx =>
    (P112.pinch_run hd hg.tame hg.full0 hx).2.2.1
  refine ⟨fun k => (X k).chart, fun k => bornRegion d g (rationalPoint (N k)), fun k u =>
    boundaryLabel ((X k).disk.1.2.2 : Measure ℂ) (incomingPrime d g (X k)) ((if (X k).side != (X k).positive then Q k u else -Q k u) / (X k).perimeter), ?_⟩
  refine ⟨hv, hP, hlink', htip, htgt, hsim'.1, hsim'.2, hle, fun a => ?_, fun a u hu => ?_, fun z hz => ?_, fun a u hu a' u' hu' e => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (hcont a).mono (Icc_subset_Icc le_rfl (P142.one_lt_end hv).le)
  · rw [hfl a u hu]; exact run_unit hd.2.1 _
  · obtain ⟨i, u, hu, e⟩ := fork_all hl hr hsum hA hd.2.1 hz
    cases i
    · exact ⟨.left, u, hu, (hfl .left u hu).trans e⟩
    · exact ⟨.right, u, hu, (hfl .right u hu).trans e⟩
  · rw [hfl a u hu, hfl a' u' hu'] at e
    exact (fork_eq hl hr hsum hA hd.2.1 hu hu' e).imp (fun k => ⟨P230.toBool_inj k.1, k.2⟩) id
  · rintro k ⟨t, a⟩ hk
    exact E.env.child_cht (hX k t a hk).1
  · rintro k ⟨t, a⟩ hk
    obtain ⟨-, hq, -, -, -⟩ := P149.rawCut_component_data (hX k t a hk).1
    obtain ⟨z, hz, e⟩ := P149.bornRegion_component hq
    show bornRegion d g (rationalPoint (N k)) ⊆ _
    rw [show bornRegion d g (rationalPoint (N k)) = connectedComponentIn (complementAt d g (birthTime d g (rationalPoint (N k))).toNNReal) z from e]
    exact (connectedComponentIn_subset _ _).trans fun w hw => hw.1
  · rintro k m ⟨t, a⟩ ⟨t', a'⟩ hk hm hne
    exact P149.rawCut_regions_disjoint (hX k t a hk).1 (hX m t' a' hm).1 fun e => hne (hNi k m _ _ hk hm e)
  · rintro k ⟨t, a⟩ hk u
    exact hoff (hX k t a hk).1 u
  · intro k t a hk
    obtain ⟨p1, p2, p3, -⟩ := hX k t a hk
    have D := E.env.child _ _ p1
    exact (run_cont D.per D.circle (hrim p1) ((X k).side != (X k).positive)).comp_continuousOn p3
  · intro k t a hk u hu
    exact run_unit (hrim (hX k t a hk).1) _
  · intro k t a hk z hz
    obtain ⟨p1, p2, p3, p4, -⟩ := hX k t a hk
    have D := E.env.child _ _ p1
    obtain ⟨q, hq, e⟩ := run_all D.per D.circle (hrim p1) ((X k).side != (X k).positive) hz
    obtain ⟨u, hu, rfl⟩ := p4.surjOn hq
    exact ⟨u, hu, e⟩
  · intro k t a hk u hu w hw e
    obtain ⟨p1, p2, p3, p4, p5, -⟩ := hX k t a hk
    have D := E.env.child _ _ p1
    have hlt := (enum_jump hk).2
    have hB : contourBefore v a t ∈ Icc (contourBefore v a t) (contourAfter v a t) := ⟨le_rfl, hlt.le⟩
    have hA' : contourAfter v a t ∈ Icc (contourBefore v a t) (contourAfter v a t) := ⟨hlt.le, le_rfl⟩
    have ends : ∀ {y : ℝ}, y ∈ Icc (contourBefore v a t) (contourAfter v a t) → (Q k y = 0 ∨ Q k y = (X k).perimeter) →
        y = contourBefore v a t ∨ y = contourAfter v a t := fun {y} hy k1 => by
      rcases p5 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rcases k1 with k1 | k1
      · exact Or.inl (p4.injOn hy hB (k1.trans e1.symm))
      · exact Or.inr (p4.injOn hy hA' (k1.trans e2.symm))
      · exact Or.inr (p4.injOn hy hA' (k1.trans e2.symm))
      · exact Or.inl (p4.injOn hy hB (k1.trans e1.symm))
    rcases run_eq D.per D.circle (hrim p1) ((X k).side != (X k).positive) (p4.mapsTo hu) (p4.mapsTo hw) e with k1 | ⟨k1, k2⟩ | ⟨k1, k2⟩
    · exact Or.inl (p4.injOn hu hw k1)
    · exact Or.inr ⟨ends hu (Or.inl k1), ends hw (Or.inr k2)⟩
    · exact Or.inr ⟨ends hu (Or.inr k1), ends hw (Or.inl k2)⟩
  · intro k t a hk
    obtain ⟨p1, p2, p3, p4, p5, -⟩ := hX k t a hk
    have D := E.env.child _ _ p1
    have z0 : ∀ q, (q = 0 ∨ q = (X k).perimeter) → boundaryLabel ((X k).disk.1.2.2 : Measure ℂ) (incomingPrime d g (X k))
        ((if (X k).side != (X k).positive then q else -q) / (X k).perimeter) = incomingPrime d g (X k) := by
      rintro q (rfl | rfl)
      · exact label_int _ _ (by split_ifs <;> simp)
      · exact label_int _ _ (by split_ifs <;> simp [neg_div, div_self D.per.ne'])
    rcases p5 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [z0 _ (Or.inl e1), z0 _ (Or.inr e2)]
    · rw [z0 _ (Or.inr e1), z0 _ (Or.inl e2)]
  · intro k t a hk u hu
    exact (hX k t a hk).2.2.2.2.2 u hu
  · intro ε hε
    refine Set.Finite.of_injOn (f := N) (t := {n | (∃ x, rawCut 2 d g n = some x) ∧ ∃ z ∈ bornRegion d g (rationalPoint n),
      ∃ w ∈ bornRegion d g (rationalPoint n), ε / 2 < dist z w}) ?_ ?_ (S.crit.regions_small hd (half_pos hε))
    · rintro k ⟨hk, x, hx, y, hy, hxy⟩
      obtain ⟨⟨t, a⟩, hk⟩ := Option.isSome_iff_exists.1 hk
      obtain ⟨p1, -⟩ := hX k t a hk
      have hC := E.env.child_cht p1
      have h1 : (X k).chart x ∈ closure (bornRegion d g (rationalPoint (N k))) := hC.img ▸ mem_image_of_mem _ hx
      have h2 : (X k).chart y ∈ closure (bornRegion d g (rationalPoint (N k))) := hC.img ▸ mem_image_of_mem _ hy
      obtain ⟨z, hz, k1⟩ := Metric.mem_closure_iff.1 h1 (ε / 4) (by positivity)
      obtain ⟨w, hw, k2⟩ := Metric.mem_closure_iff.1 h2 (ε / 4) (by positivity)
      refine ⟨⟨_, p1⟩, z, hz, w, hw, ?_⟩
      have t1 := dist_triangle4 ((X k).chart x) z w ((X k).chart y)
      rw [dist_comm w] at t1
      linarith
    · rintro k ⟨hk, -⟩ m ⟨hm, -⟩ e
      obtain ⟨j, hk⟩ := Option.isSome_iff_exists.1 hk
      obtain ⟨j', hm⟩ := Option.isSome_iff_exists.1 hm
      exact hNi k m j j' hk hm e

end CriticalFK.P472
