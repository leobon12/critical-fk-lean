import CriticalFK.P1860Point
import CriticalFK.P1860Start
import CriticalFK.P1832Plan
import CriticalFK.P1867
import CriticalFK.P1830Near
import CriticalFK.P1625Defs

/-! P1860: `P1832.Gap3`. The place of the marked link converges to the root point of the exploration. The list edges of the blue root with small labels are near
to the marked link (`start_near`), each list edge converges to its target (`list_point`), and targets with small labels are near to the root point. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1860
open K13 I01
open P560 (labelAt)
open P1823 (listEdge)
open P1832 (SubLimit)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- The places show at most the closed cell. -/
theorem placed_sub (a : S12.Address) : placed (surfaceInput x ω) a ⊆ closure ((x.primary.limit ω).cell a) := by
  intro z hz
  by_contra h
  obtain ⟨i, h1, h2⟩ := P1625.ballUnion_basis isClosed_closure.isOpen_compl h
  have h3 : decide ((x.primary.limit ω).cell a ∩ I01.ballUnion i).Nonempty = true := hz i h1
  obtain ⟨y, hy, hy'⟩ := of_decide_eq_true h3
  exact h2 hy' (subset_closure hy)

/-- **The marked link converges to the root point**, in the chart of the marks. -/
theorem start_point (S : Fit x ω) (S' : P1867.Seen x.primary ω) {D : Data} {V : S12.Address → Visit} (T : Tour D V (x.primary.limit ω).tree)
    (F : ST1.Sphere ≃ₜ ST1.Sphere)
    (hF : ∀ a, closure ((quantum D.1 (V a).caller).embed '' (V a).part) ⊆ F '' closure ((x.primary.limit ω).cell a)) :
    Tendsto (fun j => F (x.primary.placement ω j (startFlag (x.primary.finite j ω)))) atTop (𝓝 D.2) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have h3 : 0 < ε / 3 := by positivity
  have hB := T.tour.blue
  obtain ⟨δ₁, hδ₁, hg⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous F.continuous) (ε / 3) h3
  obtain ⟨δ₂, hδ₂, hs⟩ := start_near S' hδ₁
  have N := T.nice []
  obtain ⟨s, hs0, hc⟩ := N.disk
  obtain ⟨δ₃, hδ₃, he⟩ := Metric.continuousAt_iff.1 (quantum D.1 (V []).caller).continuous_embed.continuousAt (ε / 3) h3
  obtain ⟨δ₄, hδ₄, ht⟩ := turn_near hs0 hc (x := (V []).touch) hB.circle hδ₃
  obtain ⟨n, hn1, hn2⟩ := S'.central_run.dense 0 (min 1 (min δ₂ δ₄)) le_rfl (by positivity) (min_le_left _ _)
  have hl : labelAt (x.primary.limit ω).tree [] n = S04.lengthTurn (rim D.1 (V []).caller) (V []).touch (target D.1 (V []).caller n) := by
    rw [T.label]; exact fresh_label N hB.fresh hB.start hB.circle n
  have h4 := he (ht _ (N.ends.2.2 n).1 (by
    change S04.lengthTurn (rim D.1 (V []).caller) (V []).touch (target D.1 (V []).caller n) < δ₄
    rw [← hl]; exact hn2.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
  change dist ((quantum D.1 (V []).caller).embed (target D.1 (V []).caller n)) _ < _ at h4
  rw [hB.caller, hB.touch] at h4
  filter_upwards [hs n ⟨hn1, hn2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩, list_point S T F hF n h3] with j ⟨y, hy, h5⟩ h6
  have h7 := h6 y hy
  have h8 := hg h5
  rw [dist_comm] at h8
  linarith [dist_triangle4 (F (x.primary.placement ω j (startFlag (x.primary.finite j ω)))) (F (x.primary.placement ω j y))
    ((quantum D.1 (rootCaller D.1 true)).embed (target D.1 (rootCaller D.1 true) n)) D.2]

/-- The start point in the uniformized sphere and in the chart of the marks. -/
theorem start_map (j : ℕ) : surfaceMap .marks x ω j (P1831.startPoint (x.primary.finite j ω)) =
    frame (x.sphere ω).1 (x.primary.placement ω j (startFlag (x.primary.finite j ω))) := by
  have h : P1831.startPoint (x.primary.finite j ω) =
      primaryCoordinate x.primary ω j (x.primary.placement ω j (startFlag (x.primary.finite j ω))) := by
    rw [P1830.coordinate_eq, Homeomorph.symm_apply_apply]; rfl
  rw [h]
  simp [surfaceMap, stageMap, gaugeMap, frame]

/-- Almost every sample is good. -/
theorem fit_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} (hx : IsSurface κ x) :
    ∀ᵐ ω ∂x.primary.law, Fit x ω ∧ P1867.Seen x.primary ω := by
  obtain ⟨m1, m2, -, -⟩ := P1824.mesh_ae hx
  obtain ⟨D, -, hD, aD⟩ := P1691.Gap2_of h1 h3 Ω x.primary (P1621.kind_of_surface hx)
  have := P599.Cut.markLaw_sfinite
  have hM : (ae mosaicMarkLaw).NeBot := by
    have := P657.seeds_probability
    have := P599.Cut.markLaw_sfinite
    refine ae_neBot.2 fun h => ?_
    have h0 : mosaicMarkLaw univ = 0 := by rw [h]; rfl
    unfold mosaicMarkLaw at h0
    rw [← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul, Measure.count_eq_zero_iff] at h0
    exact univ_nonempty.ne_empty h0
  filter_upwards [P1848.sam_ae h1 h3 hx, m1, m2, aD, Measure.ae_ae_of_ae_prod (P1867.good_ae h1 h3 (P599.marked_of_surface κ x hx))]
    with ω a1 a2 a3 a4 a5
  exact ⟨⟨a1, (hD _ a4).apart, a2, a3.1⟩, a5.exists.choose_spec.1⟩

/-- **The task.** -/
theorem gap3_of (H : CutInputs) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1832.Gap3 := by
  intro κ Ω _ x hx hn _ q hq E hE he r hr
  obtain ⟨X, -, -⟩ := P1468.kind_ae h1 h3 (P599.marked_of_surface κ x hx)
  have := X.prob
  have := hq.markov
  have eL : x.primary.law.map E = inputLaw x := (Measure.map_congr he).symm
  have hpr : IsProbabilityMeasure (inputLaw x) := eL ▸ (Measure.isProbabilityMeasure_map_iff hE.aemeasurable).2 inferInstance
  have e2 : (x.primary.law ⊗ₘ q.comap E hE).map (fun w => (E w.1, w.2)) = inputLaw x ⊗ₘ q := by
    rw [← eL]; exact P1832.map_draw _ hE q
  have hm : Measurable fun w : Ω × Data => (E w.1, w.2) := (hE.comp measurable_fst).prodMk measurable_snd
  have hall : ∀ᵐ w ∂(inputLaw x ⊗ₘ q), Realizes w.1 w.2 ∧ ∀ n, Met w.2.1 n → NiceFan w.2.1 n := hq.shown.and (nice_ae H hq)
  rw [← e2] at hall
  obtain ⟨s, hs, hfast⟩ := P1830.fast_subsequence (A := fun ε j => {ω | ∃ z, ε < dist (surfaceMap .marks x ω j z) z}) hn
    (fun j a b hab ω ⟨z, hz⟩ => ⟨z, hab.trans_lt hz⟩) hr
  refine ⟨s, hs, ?_⟩
  have up : ∀ {p : Ω → Prop}, (∀ᵐ ω ∂x.primary.law, p ω) → ∀ᵐ w ∂(x.primary.law ⊗ₘ q.comap E hE), p w.1 := fun {p} h => by
    have h' : ∀ᵐ ω ∂(x.primary.law ⊗ₘ q.comap E hE).map Prod.fst, p ω := by
      rw [← Measure.fst, Measure.fst_compProd]; exact h
    exact ae_of_ae_map measurable_fst.aemeasurable h'
  filter_upwards [ae_of_ae_map hm.aemeasurable hall, up he, up hfast, up (fit_ae h1 h3 hx)] with w ⟨hR, hN⟩ hE' hf ⟨S, S'⟩
  rw [← hE'] at hR
  obtain ⟨V, hV, hA⟩ := hR.tour
  have T : Tour w.2 V (x.primary.limit w.1).tree := by
    refine ⟨hV, hN, fun a => ?_⟩
    obtain ⟨p, hp, h⟩ := (hA a).1
    refine ⟨p, ?_, h⟩
    change (match (x.primary.limit w.1).tree a with | .inl _ => none | .inr p => some p) = some p at hp
    rcases ht : (x.primary.limit w.1).tree a with _ | p'
    · rw [ht] at hp; cases hp
    · rw [ht] at hp; rw [Option.some.inj hp]
  have hlim := start_point S S' T (frame (x.sphere w.1).1) fun a => by
    rw [← (hA a).2.2]; exact image_mono (placed_sub a)
  have hlim := hlim.comp (hr.comp hs).tendsto_atTop
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.1 hlim (ε / 2) (half_pos hε), hf (ε / 2) (half_pos hε)] with j h5 h6
  have h7 : dist (surfaceMap .marks x w.1 (r (s j)) (P1831.startPoint (x.primary.finite (r (s j)) w.1)))
      (P1831.startPoint (x.primary.finite (r (s j)) w.1)) ≤ ε / 2 := not_lt.1 fun h => h6 ⟨_, h⟩
  rw [start_map, dist_comm] at h7
  have h5 : dist (frame (x.sphere w.1).1 (x.primary.placement w.1 (r (s j)) (startFlag (x.primary.finite (r (s j)) w.1)))) w.2.2 < ε / 2 := h5
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt h7 h5).trans_eq (add_halves ε))

/-- **`P1832.Gap3`.** All hypotheses are named statements of Sections 4 to 7 and 8. -/
theorem Gap3_of (h53 : CriticalFK.S07.P5_3) (h53' : CriticalFK.S44.P5_3) (h57 : CriticalFK.S07.P5_7_repaired) (mixed : CriticalFK.S44.P5_3_mixed)
    (dense : CriticalFK.S44.Q13_dense) (clock : CriticalFK.S44.Q17_clock) (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) :
    CriticalFK.P1832.Gap3 := gap3_of ⟨h53, h53', h57, mixed, dense, clock⟩ h1 h3

end CriticalFK.P1860
#print axioms CriticalFK.P1860.Gap3_of
#check (CriticalFK.P1860.Gap3_of : CriticalFK.S07.P5_3 → CriticalFK.S44.P5_3 → CriticalFK.S07.P5_7_repaired → CriticalFK.S44.P5_3_mixed →
  CriticalFK.S44.Q13_dense → CriticalFK.S44.Q17_clock → CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P1832.Gap3)
