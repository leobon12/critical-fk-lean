import CriticalFK.P1823Plan
import CriticalFK.P1852

/-! P1843: `P1823.Gap2`. At a positive address the loop of the sphere is the one whose closed side is the limit cell (`P1852.node_side`); the
chart `marks` moves loops, sides and areas (as in `P1822.sides_gauge`). Loops with a side of this area are this loop, by `LoopsApart`; its trace lies in
the closed side, that is in the core, and every point of the core is near to the finite cells along all sizes (`P1761.Sound.fill`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1843
open I01 P701 P1823
open ST3 (Occurrence occurrenceLoop)

/-- Loops and their sides in the chart `marks`: the loops are the images, every side is the image of a side, with the same area. -/
theorem gauge_loops {y : S09.SphereSample} (hy : P705.GoodSample y) :
    ∃ e : Occurrence y.1.2 ≃ Occurrence (gaugeTarget .marks y).2,
      (∀ i, (occurrenceLoop (e i)).trace = gaugeMap .marks y '' (occurrenceLoop i).trace) ∧
      ∀ i b, ∃ b', ((gaugeTarget .marks y).1.2 : Measure ST1.Sphere) (S08.sideDomain (occurrenceLoop (e i)) b') =
        (y.1.1.2 : Measure ST1.Sphere) (S08.sideDomain (occurrenceLoop i) b) := by
  let g : ST1.Sphere ≃ₜ ST1.Sphere := S16.prescribedNormalization y.2
  have hg : gaugeMap .marks y = g := ite_eq_left rfl
  have ht : gaugeTarget .marks y = (ST2.resampledState y.1.1 y.2,ST3.mapCollection g y.1.2) := ite_eq_left rfl
  rw [hg, ht]
  have mass (S : Set ST1.Sphere) : ((ST2.resampledState y.1.1 y.2).2 : Measure ST1.Sphere) (g '' S) =
      (y.1.1.2 : Measure ST1.Sphere) S := by
    rw [P49.resampledState_area]
    change Measure.map g _ _ = _
    rw [show (g : ST1.Sphere → ST1.Sphere) = g.toMeasurableEquiv from rfl, g.toMeasurableEquiv.map_apply]
    exact congrArg _ (preimage_image_eq S g.injective)
  obtain ⟨e,he⟩ := ST3.mapCollection_spec g y.1.2
  refine ⟨e, fun i => ?_, fun i b => ?_⟩
  · exact (congrArg ST3.Loop.trace (he i)).trans (P192.trace_map g _)
  · obtain ⟨h1,h2,-,h4⟩ := hy.2 i
    have hinf : g.symm OnePoint.infty = y.2 2 := (ST2.normalizingMap_spec hy.1).2 2
    have hu : y.2 2 ∈ S08.sideDomain (occurrenceLoop i) false ∪ S08.sideDomain (occurrenceLoop i) true :=
      (P495.sideDomains_twoSides h1 h2).union ▸ h4
    have key : ∃ b', S08.sideDomain ((occurrenceLoop i).map g) b' = g '' S08.sideDomain (occurrenceLoop i) b := by
      rcases hu with hu | hu
      · obtain ⟨p,q⟩ := P783.moved_sides h1 h2 g (hinf ▸ hu)
        cases b; exacts [⟨true, p⟩, ⟨false, q⟩]
      · obtain ⟨p,q⟩ := P783.moved_sides h1 h2 g (hinf ▸ hu)
        cases b; exacts [⟨false, q⟩, ⟨true, p⟩]
    obtain ⟨b', hb⟩ := key
    refine ⟨b', ?_⟩
    change ((ST2.resampledState y.1.1 y.2).2 : Measure ST1.Sphere) (S08.sideDomain (occurrenceLoop (e i)) b') = _
    rw [he, hb, mass]

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- A point of the finite cell at an address is a point of the disk of the caller. -/
theorem cell_point {j : ℕ} {a : S12.Address} {w : ST1.Sphere} (h : w ∈ finitePrimaryCell x.primary ω j a) :
    ∃ c, finiteCaller (x.primary.finite j ω) a = some c ∧ ∃ q ∈ c.disk.cell, x.primary.placement ω j q = w := by
  unfold finitePrimaryCell at h
  cases hc : finiteCaller (x.primary.finite j ω) a with
  | none => rw [hc] at h; exact h.elim
  | some c => rw [hc] at h; exact ⟨c, rfl, h⟩

/-- **The loops fit, at one sample.** -/
theorem fit_at (H : P1761.Sound x ω) (hy : P705.GoodSample (x.sphere ω).1) (hA : LoopsApart (gaugeTarget .marks (x.sphere ω).1)) :
    LoopsFit x ω := by
  intro a h1 h2 hs
  obtain ⟨v, hv, hv2⟩ : ∃ v, (x.primary.limit ω).tree a = .inr v ∧ v.2.1 = true := by
    unfold SignAt at hs
    cases ht : (x.primary.limit ω).tree a with
    | inl u => rw [ht] at hs; exact hs.elim
    | inr v => rw [ht] at hs; exact ⟨v, rfl, hs⟩
  obtain ⟨i, b, hcell, harea⟩ := P1852.node_side H ⟨h1, h2, v, hv, hv2⟩
  have hn : P1822.nodeArea (x.primary.limit ω).tree a = P594.nodeArea ((x.primary.limit ω).tree a) := by
    unfold P1822.nodeArea P594.nodeArea; rw [hv]; rfl
  rw [hn] at harea
  obtain ⟨e, he1, he2⟩ := gauge_loops hy
  obtain ⟨b', hb'⟩ := he2 i b
  have hE : ENNReal.ofReal (Real.exp (2 * x.height ω)) *
      ((gaugeTarget .marks (x.sphere ω).1).1.2 : Measure ST1.Sphere) (S08.sideDomain (occurrenceLoop (e i)) b') =
        P594.nodeArea ((x.primary.limit ω).tree a) := by rw [hb']; exact harea
  refine ⟨⟨e i, hs, b', hE⟩, fun z hz ε hε => ?_⟩
  obtain ⟨k, hz⟩ := mem_iUnion.1 hz
  obtain ⟨⟨-, d, hd⟩, hz⟩ := mem_iUnion.1 hz
  have hki : k = e i := hA.1 k (e i) d b' ((ENNReal.mul_right_inj (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
    ENNReal.ofReal_ne_top).1 (hd.trans hE.symm))
  have hz' : z ∈ (occurrenceLoop (e i)).trace := hki ▸ hz
  rw [he1] at hz'
  obtain ⟨w, hw, rfl⟩ := hz'
  have hwK : w ∈ P1587.rawCore (surfaceInput x ω) a := by
    rw [← P1473.limit_core H a, hcell, P495.sideDomain_closure (hy.2 i).1 (hy.2 i).2.1]
    exact .inr hw
  obtain ⟨δ, hδ, hg⟩ := Metric.continuous_iff.1 (gaugeMap .marks (x.sphere ω).1).continuous w ε hε
  filter_upwards [H.fill a w hwK δ hδ] with j ⟨u, hu, hd⟩
  obtain ⟨c, hc, q, hq, rfl⟩ := cell_point hu
  exact ⟨c, hc, q, hq, hg _ (by rwa [dist_comm])⟩

/-- **`P1823.Gap2`.** -/
theorem Gap2_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hT : CriticalFK.S02.T1_1)
    (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1823.Gap2 := by
  intro κ Ω _ x hx
  filter_upwards [P1473.sound_ae h1 h3 hT h9 hx, P1822.good_surface hC h9 hx] with ω H hy hA using fit_at H hy hA

end CriticalFK.P1843
#print axioms CriticalFK.P1843.Gap2_of
