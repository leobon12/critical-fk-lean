import CriticalFK.P1761Loops
import CriticalFK.P1761Walls
import CriticalFK.P1587Places
import CriticalFK.P39Inside

/-! P1761: `DisksAreWalls` from two facts about the limit of the exploration at one sample: the core of a positive disk is a closed
side of a loop, away from the central loop (`CoresAreSides`), and all loops but finitely many arise in this way (`LoopsAreCores`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1761
open I01 P1586
open ST3 (LoopCollection Occurrence occurrenceLoop)

/-- a is a positive disk of the exploration, not one of the two root disks (the clauses of `P1432.DiskAround` without place). -/
def Positive (v : SurfaceInput) (a : S12.Address) : Prop :=
  a ≠ [] ∧ a ≠ [0] ∧ ∃ p, P598.nodeAt v a = some p ∧ p.2.1 = true ∧ 0 < P598.perimOf p ∧ P598.sourceOf p ≠ 0

/-- The loops of the input, in its own chart. -/
abbrev loopsOf (v : SurfaceInput) : LoopCollection := v.2.1.1.1.1.2

/-- The central loop of the input. -/
abbrev central (v : SurfaceInput) : ST3.Loop := v.2.1.1.2.1

/-- D is a side of the loop i; its closure is the core of the positive disk a; the central loop does not come into D. -/
def RingOf (v : SurfaceInput) (a : S12.Address) (i : Occurrence (loopsOf v)) (D : Set ST1.Sphere) : Prop :=
  Positive v a ∧ (∃ q ∈ (occurrenceLoop i).traceᶜ, D = connectedComponentIn (occurrenceLoop i).traceᶜ q) ∧
    P1587.rawCore v a = closure D ∧ Disjoint D (central v).trace

def CoresAreSides : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → ∀ᵐ ω ∂x.primary.law, ∀ a,
    Positive (surfaceInput x ω) a → ∃ i D, RingOf (surfaceInput x ω) a i D

def LoopsAreCores : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → ∀ᵐ ω ∂x.primary.law,
    {i : Occurrence (loopsOf (surfaceInput x ω)) | ¬∃ a D, RingOf (surfaceInput x ω) a i D}.Finite

/-! ### The central loop is not a point -/

theorem central_big {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} (hx : IsSurface .free x) :
    ∀ᵐ ω ∂x.primary.law, 0 < (central (surfaceInput x ω)).diameter := by
  let := P12.loop_secondCountable
  have hm : MeasurableSet {z : S09.SphereMarked | 0 < z.2.1.diameter} :=
    (P39.diameter_measurable.comp (by fun_prop : Measurable fun z : S09.SphereMarked => z.2.1)) measurableSet_Ioi
  have h1 : ∀ᵐ z ∂S09.sphereMarkedLaw, 0 < z.2.1.diameter := by
    show S09.sphereMarkedLaw {z | 0 < z.2.1.diameter}ᶜ = 0
    rw [P192.sphereMarkedLaw_eq, Measure.bind_apply hm.compl P192.measurable_limMark.aemeasurable]
    refine (lintegral_congr fun y => ?_).trans lintegral_zero
    have h2 : ∀ᵐ L ∂S08.loopCounting y.1.2, 0 < L.diameter :=
      (P189.ae_counting (p := fun L => 0 < L.diameter)).2 fun i => i.val.1.2
    have h3 : ∀ᵐ p ∂(S08.loopCounting y.1.2).prod S08.fairSide, 0 < p.1.diameter :=
      Measure.quasiMeasurePreserving_fst.ae h2
    show P192.limMark y {z | 0 < z.2.1.diameter}ᶜ = 0
    rw [P192.limMark, Measure.map_apply measurable_prodMk_left hm.compl]
    exact ae_iff.1 h3
  have h2 : ∀ᵐ q ∂pairContinuumClass, 0 < q.1.2.1.diameter :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_of_ae h1)
  exact ae_of_ae_map (hx.1.2.1.prodMk hx.1.2.2.1).aemeasurable (hx.1.2.2.2.1.ae_le h2)

/-! ### Sides of a loop -/

theorem side_of_wall {W : S10.Wall} (hW : W.Valid) {q : ST1.Sphere} (hq : q ∈ W.loop.traceᶜ) :
    ∃ side, connectedComponentIn W.loop.traceᶜ q = wallSide W side := by
  have hs := P209.wall_sides hW
  rcases (hs.union ▸ hq : q ∈ W.left ∪ W.right) with h | h
  · exact ⟨true, hs.compA h⟩
  · exact ⟨false, hs.symm.compA h⟩

theorem two_sides {W : S10.Wall} (hW : W.Valid) (side : Bool) :
    P209.TwoSides W.loop.trace (wallSide W side) (wallSide W !side) := by
  cases side
  · exact (P209.wall_sides hW).symm
  · exact P209.wall_sides hW

/-- The interior of a closed side is the side. -/
theorem interior_side {T A B : Set ST1.Sphere} (h : P209.TwoSides T A B) : interior (closure A) ⊆ A := by
  intro z hz
  have hd : Disjoint (interior (closure A)) B := by
    refine disjoint_left.2 fun w hw hB => ?_
    obtain ⟨u, hu, huA⟩ := mem_closure_iff.1 (interior_subset hw) B h.openB hB
    exact disjoint_left.1 h.disj huA hu
  by_contra hA
  have hzT : z ∈ T := by
    by_contra hT
    have : z ∈ A ∪ B := by rw [h.union]; exact hT
    exact this.elim hA (disjoint_left.1 hd hz)
  obtain ⟨u, hu, huB⟩ := mem_closure_iff.1 (h.clB hzT) _ isOpen_interior hz
  exact disjoint_left.1 hd hu huB

theorem chart_side (v : SurfaceInput) (i : Occurrence (loopsOf v)) {q : ST1.Sphere} (hq : q ∈ (occurrenceLoop i).traceᶜ) :
    gaugeMap .marks v.2.1.1.1 '' connectedComponentIn (occurrenceLoop i).traceᶜ q =
      connectedComponentIn (chartLoop v i).traceᶜ (gaugeMap .marks v.2.1.1.1 q) ∧
      gaugeMap .marks v.2.1.1.1 q ∈ (chartLoop v i).traceᶜ := by
  have e : (chartLoop v i).traceᶜ = gaugeMap .marks v.2.1.1.1 '' (occurrenceLoop i).traceᶜ := by
    rw [chartLoop, P38.loop_map_trace, image_compl_eq (gaugeMap .marks v.2.1.1.1).bijective]
  exact ⟨by rw [e, (gaugeMap .marks v.2.1.1.1).image_connectedComponentIn hq], by rw [e]; exact mem_image_of_mem _ hq⟩

/-- A set with two points leaves the small balls. -/
theorem leaves (z : ℂ) {T : Set ST1.Sphere} (h : ¬T.Subsingleton) : ∀ᶠ n in atTop, ¬T ⊆ pt '' ((win z n : Window) : Set ℂ) := by
  obtain ⟨p, hp, hpz⟩ : ∃ p ∈ T, p ≠ pt z := by
    by_contra hc
    push Not at hc
    exact h fun a ha b hb => (hc a ha).trans (hc b hb).symm
  induction p using OnePoint.rec with
  | infty => exact .of_forall fun n hn => by obtain ⟨w, -, hw⟩ := hn hp; exact OnePoint.coe_ne_infty w hw
  | coe w =>
    have hd : 0 < dist w z := dist_pos.2 fun e => hpz (by rw [e]; rfl)
    refine ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hd).mono fun n hn hs => ?_
    obtain ⟨u, hu, he⟩ := hs hp
    have hu' : u = w := OnePoint.coe_injective he
    have : dist u z < 1 / ((n : ℝ) + 1) := hu
    rw [hu'] at this
    exact absurd this (not_lt.2 hn.le)

theorem big_not_point {L : ST3.Loop} (h : 0 < L.diameter) : ¬L.trace.Subsingleton := fun hs =>
  h.ne' (Metric.diam_subsingleton hs)

/-! ### The reduction -/

theorem disksAreWalls_of (H : WallInputs) (h1 : CoresAreSides) (h2 : LoopsAreCores) : DisksAreWalls := by
  intro Ω _ x hx z
  have hC := H.cle
  have h6 := H.six.1
  have hdown {p : Ω → Prop} (h : ∀ᵐ ω ∂x.primary.law, p ω) : ∀ᵐ t ∂surfaceLaw .marks x, p t.1 := by
    have hf := P513.FieldCompanionExtension_of hC h6
    have : IsMarkovKernel fieldCompanionKernel := hf.1
    obtain ⟨hp, -, hs, -⟩ := P589.surface_core .free x hx
    rw [P705.surfaceLaw_painted .marks x hs]
    have h3 : ∀ᵐ ω ∂(x.primary.law ⊗ₘ (P705.paintedKernel .marks).comap x.sphere hs).fst, p ω := by
      rw [Measure.fst_compProd]; exact h
    exact ae_of_ae_map measurable_fst.aemeasurable h3
  filter_upwards [lower_ae hC h6 hx (walls_are_loops H hx), hdown (h1 Ω x hx), hdown (h2 Ω x hx), hdown (central_big hx)]
    with t ⟨hw1, hw2⟩ hcs hlc hbig
  set v := surfaceInput x t.1 with hv
  change ∀ W, S10.Occurs (S10.walls false t.2.1) W → W.Valid ∧ ∃ i, W.loop = chartLoop v i at hw1
  change ∀ i, ∃ W, S10.Occurs (S10.walls false t.2.1) W ∧ W.loop = chartLoop v i at hw2
  set f := gaugeMap .marks v.2.1.1.1 with hf
  -- the exceptional loops and the central loop are not in small balls
  have htr (L : ST3.Loop) (hL : 0 < L.diameter) : ¬(f '' L.trace).Subsingleton := fun h =>
    big_not_point hL fun a ha b hb => f.injective (h (mem_image_of_mem f ha) (mem_image_of_mem f hb))
  have e1 : ∀ᶠ n in atTop, ∀ i ∈ {i : Occurrence (loopsOf v) | ¬∃ a D, RingOf v a i D},
      ¬(chartLoop v i).trace ⊆ pt '' ((win z n : Window) : Set ℂ) := by
    refine (Filter.eventually_all_finite hlc).2 fun i _ => leaves z ?_
    rw [chartLoop, P38.loop_map_trace]
    exact htr _ i.val.1.2
  filter_upwards [e1, leaves z (htr _ hbig)] with n hn1 hn2
  -- what a ring gives in the chart
  have ring {a i D} (h : RingOf v a i D) {W : S10.Wall} (hW : W.Valid) (hWi : W.loop = chartLoop v i) :
      ∃ side, P598.core .marks v a = closure (wallSide W side) ∧ Disjoint (wallSide W side) (f '' (central v).trace) := by
    obtain ⟨-, ⟨q, hq, rfl⟩, hcore, hd⟩ := h
    obtain ⟨g1, g2⟩ := chart_side v i hq
    rw [← hWi] at g1 g2
    obtain ⟨side, hs⟩ := side_of_wall hW g2
    refine ⟨side, ?_, ?_⟩
    · rw [P1587.core_eq, hcore, ← hs, ← g1, ← hf, f.image_closure]
    · rw [← hs, ← g1]; exact (disjoint_image_iff f.injective).2 hd
  constructor
  · intro W side hW
    obtain ⟨g1, g2, g3, g4, δ, hδ, g5⟩ := hW
    obtain ⟨-, i, hi⟩ := hw1 W g1
    have hT := two_sides g2 side
    have hsub : closure (wallSide W side) ⊆ pt '' ((win z n : Window) : Set ℂ) := subset_union_left.trans g4
    have hring : ∃ a D, RingOf v a i D := by
      by_contra hc
      exact hn1 i hc (hi ▸ subset_union_right.trans g4)
    obtain ⟨a, D, hr⟩ := hring
    obtain ⟨side', hs1, hs2⟩ := ring hr g2 hi
    have hss : side' = side := by
      by_contra hne
      have hne' : side' = !side := by cases side <;> cases side' <;> simp_all
      obtain ⟨q, hq, hqn⟩ := not_subset.1 hn2
      refine disjoint_left.1 hs2 ?_ hq
      rw [hne']
      by_contra hqs
      by_cases hqT : q ∈ W.loop.trace
      · exact hqn (hsub (hT.clA hqT))
      · have : q ∈ wallSide W side ∪ wallSide W !side := by rw [hT.union]; exact hqT
        exact this.elim (fun h => hqn (hsub (subset_closure h))) hqs
    rw [hss] at hs1
    obtain ⟨⟨p1, p2, p, p3, p4, p5, p6⟩, -⟩ := hr
    refine ⟨a, ⟨p1, p2, p, p3, p4, p5, p6, ?_, δ, hδ, fun w hw => ?_⟩, hs1⟩
    · rw [hs1]; exact hsub
    · rw [hs1]; exact (g5 w hw).trans subset_closure
  · intro a ha
    obtain ⟨p1, p2, p, p3, p4, p5, p6, p7, δ, hδ, p8⟩ := ha
    obtain ⟨i, D, hr⟩ := hcs a ⟨p1, p2, p, p3, p4, p5, p6⟩
    obtain ⟨W, hW, hWi⟩ := hw2 i
    have hval := (hw1 W hW).1
    obtain ⟨side, hs1, -⟩ := ring hr hval hWi
    have hT := two_sides hval side
    rw [hs1] at p7 p8
    refine ⟨W, side, ⟨hW, hval, fun h => ?_, union_subset p7 (hT.clA.trans p7), δ / 2, half_pos hδ, fun w hw => ?_⟩, hs1⟩
    · obtain ⟨w, -, hw⟩ := p7 h
      exact OnePoint.coe_ne_infty w hw
    · have h3 : pt '' Metric.ball w δ ⊆ interior (closure (wallSide W side)) :=
        interior_maximal ((image_mono Metric.ball_subset_closedBall).trans (p8 w hw))
          (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball)
      exact (image_mono (Metric.closedBall_subset_ball (half_lt_self hδ))).trans (h3.trans (interior_side hT))

end CriticalFK.P1761
#print axioms CriticalFK.P1761.disksAreWalls_of
