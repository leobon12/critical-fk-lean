import CriticalFK.P2067Sets
import CriticalFK.P1992Rim
import CriticalFK.P470Fine
import CriticalFK.P740Jordan
import CriticalFK.P2038Curve
import CriticalFK.P1761Sides

/-! P2067, rings. Two charts of one closed disk of the sphere differ by an automorphism of the unit disk (`exists_change`; the open disk is the interior of the closed one, `regular_jordan`).
So two rims which begin at the same point and run in the same direction pass the same arcs, up to an increasing change of the fractions (`ring_match`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2067
open I01 P701 P1621 P1622 P598 P1998 P1995 P1996
open S04 (boundaryCircle CircleLength boundaryLabel lengthTurn DiskAut autMap circleFrom initialArc turn)
open P91 (cdf)

/-! Lengths on the circle. -/
section Circle
variable {ν ν' : Measure ℂ} {s s' : ℝ} {x : ℂ}

/-- The change of the fractions between two lengths. -/
theorem exists_fraction (hs : 0 < s) (H : CircleLength ν s) (hs' : 0 < s') (H' : CircleLength ν' s') (hx : x ∈ boundaryCircle) :
    ∃ h : ℝ → ℝ, h 0 = 0 ∧ h 1 = 1 ∧ StrictMonoOn h (Icc 0 1) ∧ MapsTo h (Icc 0 1) (Icc 0 1) ∧ SurjOn h (Icc 0 1) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, boundaryLabel ν' x (h t) = boundaryLabel ν x t := by
  have key : ∀ t, ∃ u, t ∈ Icc (0 : ℝ) 1 → u ∈ Icc (0 : ℝ) 1 ∧ cdf ν s x u = t := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨u,h1,h2⟩ := P91.cdf_surj hs H hx ht; exact ⟨u,fun _ => ⟨h1,h2⟩⟩
    · exact ⟨0,fun h => absurd h ht⟩
  choose g hg using key
  have m := P91.cdf_strict hs H hx
  have m' := P91.cdf_strict hs' H' hx
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have gm : StrictMonoOn g (Icc 0 1) := fun a ha b hb hab => by
    refine (m.lt_iff_lt (hg a ha).1 (hg b hb).1).1 ?_
    rwa [(hg a ha).2,(hg b hb).2]
  have gc : ∀ u ∈ Icc (0 : ℝ) 1, g (cdf ν s x u) = u := fun u hu => by
    have hc := P91.cdf_mem (x := x) hs H hu
    exact m.injOn (hg _ hc).1 hu (hg _ hc).2
  have g0 : g 0 = 0 := by have := gc 0 i0; rwa [P91.cdf_zero] at this
  have g1 : g 1 = 1 := by have := gc 1 i1; rwa [P91.cdf_one hs H] at this
  refine ⟨fun t => cdf ν' s' x (g t),?_,?_,fun a ha b hb hab => m' (hg a ha).1 (hg b hb).1 (gm ha hb hab),fun t ht => P91.cdf_mem hs' H' (hg t ht).1,fun y hy => ?_,fun t ht => ?_⟩
  · show cdf ν' s' x (g 0) = 0; rw [g0, P91.cdf_zero]
  · show cdf ν' s' x (g 1) = 1; rw [g1, P91.cdf_one hs' H']
  · obtain ⟨u,h1,h2⟩ := P91.cdf_surj hs' H' hx hy
    exact ⟨_,P91.cdf_mem (x := x) hs H h1,by dsimp only; rw [gc u h1]; exact h2⟩
  · dsimp only
    rw [P91.label_cdf hs' H' hx (hg t ht).1]
    conv_rhs => rw [← (hg t ht).2]
    exact (P91.label_cdf hs H hx (hg t ht).1).symm

/-- An automorphism carries labels to labels. -/
theorem label_move (hs : 0 < s) (H : CircleLength ν s) (A : DiskAut) (hx : x ∈ boundaryCircle) (t : ℝ) : boundaryLabel (ν.map (autMap A)) (autMap A x) t = autMap A (boundaryLabel ν x t) := by
  have hy := P91.label_mem ν hx t
  have hx' : autMap A x ∈ boundaryCircle := P88.autMap_circle A hx
  have hy' : autMap A (boundaryLabel ν x t) ∈ boundaryCircle := P88.autMap_circle A hy
  have H' := P470.circle_map H A
  have e : lengthTurn (ν.map (autMap A)) (autMap A x) (autMap A (boundaryLabel ν x t)) = Int.fract t := by
    rw [← P468.coord_label hs H hx t]
    unfold S04.lengthTurn
    rw [P1863.arc_move rfl H.1 hx hy, Measure.map_apply (P88.measurable_autMap A) MeasurableSet.univ, preimage_univ]
  have := P468.label_coord hs H' hx' hy'
  rw [e, P91.label_fract] at this
  exact this

end Circle

/-! Disks of the sphere. -/

/-- A Jordan disk is the interior of its closure. -/
theorem regular_jordan {G : Set Sph} (hG : JordanDisk G) : interior (closure G) = G := by
  have ho : IsOpen G := (Lib.N46_1.disk_rim G hG).1
  obtain ⟨ha,hf⟩ := P38.jordanBoundary_spec G hG
  set a := (P38.jordanBoundary G hG).val
  have hc : IsConnected G := by obtain ⟨f,hf,-⟩ := hG; exact hf.1.2.1.2
  obtain ⟨x,hx⟩ := hc.nonempty
  have hd : Disjoint G a.trace := by rw [hf, ho.frontier_eq]; exact disjoint_sdiff_right
  obtain ⟨A,B,h⟩ := P209.exists_twoSides ha (disjoint_left.mp hd hx)
  have key : ∀ {A B : Set Sph}, P209.TwoSides a.trace A B → G ⊆ A → interior (closure G) = G := by
    intro A B h hGA
    have hAG : A ⊆ G := by
      have hs : A ⊆ G ∪ (closure G)ᶜ := by
        intro y hy
        by_cases hyc : y ∈ closure G
        · refine Or.inl ?_
          by_contra hyG
          apply disjoint_left.mp h.disjA hy
          rw [hf, ho.frontier_eq]; exact ⟨hyc,hyG⟩
        · exact Or.inr hyc
      exact h.connA.isPreconnected.subset_left_of_subset_union ho isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) hs ⟨x,hGA hx,hx⟩
    rw [hGA.antisymm hAG]
    exact Subset.antisymm (P1761.interior_side h) (interior_maximal subset_closure h.openA)
  rcases h.side_of hc.isPreconnected hd with h1 | h1
  · exact key h h1
  · exact key h.symm h1

theorem fits_regular {q : S11.QuantumChart} {U : Window} (h : P223.Fits q U) : interior (closure (q.embed '' IGBlueprint.D)) = q.embed '' IGBlueprint.D := by
  obtain ⟨⟨R,-,hR⟩,hi⟩ := h
  rw [P223.embed_image hR]
  refine regular_jordan ⟨q.sphereMap,⟨hR,P2038.sphereMap_cont q⟩,fun x hx y hy e => ?_⟩
  have hc : closure (disc : Set Sph) ⊆ pt '' closure IGBlueprint.D := by
    refine closure_minimal (image_mono subset_closure) (IsCompact.isClosed ?_)
    have : IsCompact (closure IGBlueprint.D) := by
      rw [show closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 from closure_ball _ one_ne_zero]; exact isCompact_closedBall _ _
    exact this.image OnePoint.continuous_coe
  obtain ⟨u,hu,rfl⟩ := hc hx
  obtain ⟨w,hw,rfl⟩ := hc hy
  exact congrArg pt (hi hu hw e)

/-- **Two charts of one closed disk**, one seen through the similarity. -/
theorem exists_change {q q' : S11.QuantumChart} {U U' : Window} (h : P223.Fits q U) (h' : P223.Fits q' U') {z a : ℂ} (ha : a ≠ 0)
    (hR : closure (q'.embed '' IGBlueprint.D) = affineSphere z a ⁻¹' closure (q.embed '' IGBlueprint.D)) :
    ∃ A : DiskAut, ∀ v ∈ Metric.closedBall (0 : ℂ) 1, affineSphere z a (q'.embed v) = q.embed (autMap A v) := by
  have e : q'.embed '' IGBlueprint.D = P1991.move z a ha ⁻¹' (q.embed '' IGBlueprint.D) := by
    rw [← fits_regular h', hR, ← P1991.move_coe ha, ← Homeomorph.preimage_interior, fits_regular h]
  have hD : U' = P1897.bk z a U := by
    refine SetLike.coe_injective (Set.ext fun w => ?_)
    obtain ⟨⟨R,r1,r2⟩,-⟩ := h
    obtain ⟨⟨R',r1',r2'⟩,-⟩ := h'
    rw [P223.embed_image r2, P223.embed_image r2'] at e
    have k1 : w ∈ points U' ↔ pt w ∈ R' := by rw [← r1']; rfl
    have k2 : z + a * w ∈ points U ↔ pt (z + a * w) ∈ R := by rw [← r1]; rfl
    refine k1.trans (Iff.trans ?_ k2.symm)
    rw [e, mem_preimage, show P1991.move z a ha (pt w) = pt (z + a * w) from P1917.aff_pt z ha w]
  obtain ⟨A,hA⟩ := P231.exists_relative (hD ▸ h' : P223.Fits _ (P1897.bk z a U)) (P1897.mvC_fits z ha q.disk h)
  refine ⟨A,fun v hv => ?_⟩
  have e1 : q'.embed v = (P1917.aff z a ha).symm (q.embed (autMap A v)) := hA.2.2 v hv
  rw [← P1991.move_coe ha, e1]
  exact (P1917.aff z a ha).apply_symm_apply _

/-- **Two rims of one closed disk** which begin at the same point and run in the same direction. -/
theorem rim_match {q q' : S11.QuantumChart} {U U' : Window} (h : P223.Fits q U) (h' : P223.Fits q' U') {z a : ℂ} (ha : a ≠ 0)
    (hR : closure (q'.embed '' IGBlueprint.D) = affineSphere z a ⁻¹' closure (q.embed '' IGBlueprint.D)) {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    {ν ν' : Measure ℂ} (H : CircleLength ν s) (H' : CircleLength ν' s') {x x' : ℂ} (hx : x ∈ boundaryCircle) (hx' : x' ∈ boundaryCircle)
    (hst : affineSphere z a (q'.embed x') = q.embed x) (l : Bool) :
    ∃ g : ℝ → ℝ, RingMatch (fun c => (P1991.move z a ha).symm (q.embed (boundaryLabel ν x (P1480.turnTo l c)))) (fun c => q'.embed (boundaryLabel ν' x' (P1480.turnTo l c))) g := by
  obtain ⟨A,hA⟩ := exists_change h h' ha hR
  have hcl : closure IGBlueprint.D = Metric.closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
  have in' : ∀ {w : ℂ}, w ∈ boundaryCircle → w ∈ Metric.closedBall (0 : ℂ) 1 := P1863.circle_closed
  have hAx : autMap A x' = x := by
    rw [hA _ (in' hx')] at hst
    exact h.2 (by rw [show P223.cB = closure IGBlueprint.D from rfl, hcl]; exact in' (P88.autMap_circle A hx')) (by rw [show P223.cB = closure IGBlueprint.D from rfl, hcl]; exact in' hx) hst
  have H1 := P470.circle_map H' A
  obtain ⟨f,f0,f1,fm,fI,fS,fl⟩ := exists_fraction hs H hs' H1 hx
  have key : ∀ t ∈ Icc (0 : ℝ) 1, q'.embed (boundaryLabel ν' x' (f t)) = (P1991.move z a ha).symm (q.embed (boundaryLabel ν x t)) := fun t ht => by
    rw [Homeomorph.eq_symm_apply, P1991.move_apply, hA _ (in' (P91.label_mem ν' hx' _)), ← label_move hs' H' A hx', hAx, fl t ht]
  have onto : ∀ c ∈ Icc (0 : ℝ) 1, ∀ c' ∈ Icc (0 : ℝ) 1, f '' Icc c c' = Icc (f c) (f c') := by
    intro c hc c' hc'
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨t,ht,rfl⟩
      have hI : t ∈ Icc (0 : ℝ) 1 := ⟨hc.1.trans ht.1,ht.2.trans hc'.2⟩
      exact ⟨fm.monotoneOn hc hI ht.1,fm.monotoneOn hI hc' ht.2⟩
    · obtain ⟨t,ht,rfl⟩ := fS ⟨(fI hc).1.trans hy.1,hy.2.trans (fI hc').2⟩
      exact ⟨t,⟨(fm.le_iff_le hc ht).1 hy.1,(fm.le_iff_le ht hc').1 hy.2⟩,rfl⟩
  cases l with
  | false =>
    refine ⟨f,f0,f1,fm,fun c hc c' hc' _ => ?_⟩
    simp only [P1480.turnTo, Bool.false_eq_true, ite_false]
    rw [← onto c hc c' hc', image_image]
    exact image_congr fun t ht => key t ⟨hc.1.trans ht.1,ht.2.trans hc'.2⟩
  | true =>
    have flip : ∀ {t : ℝ}, t ∈ Icc (0 : ℝ) 1 → 1 - t ∈ Icc (0 : ℝ) 1 := fun ht => ⟨by linarith [ht.2],by linarith [ht.1]⟩
    refine ⟨fun c => 1 - f (1 - c),by simp [f1],by simp [f0],fun c hc c' hc' hlt => ?_,fun c hc c' hc' _ => ?_⟩
    · have := fm (flip hc') (flip hc) (by linarith)
      show 1 - f (1 - c) < 1 - f (1 - c')
      linarith
    · simp only [P1480.turnTo, ite_true]
      have e1 : (fun t : ℝ => 1 - t) '' Icc (1 - f (1 - c)) (1 - f (1 - c')) = f '' Icc (1 - c') (1 - c) := by
        rw [onto _ (flip hc') _ (flip hc), image_const_sub_Icc, sub_sub_cancel, sub_sub_cancel]
      have e2 : (fun t : ℝ => 1 - t) '' Icc c c' = Icc (1 - c') (1 - c) := image_const_sub_Icc _ _ _
      rw [← image_image (fun t => q'.embed (boundaryLabel ν' x' t)) (fun t : ℝ => 1 - t), e1,
        ← image_image (fun t => (P1991.move z a ha).symm (q.embed (boundaryLabel ν x t))) (fun t : ℝ => 1 - t), e2, image_image]
      exact image_congr fun t ht => key t ⟨(flip hc').1.trans ht.1,ht.2.trans (flip hc).2⟩

end CriticalFK.P2067
