import CriticalFK.P2062
import CriticalFK.P2063Repair

/-! P2106: the coupling of `P2011.Gap1` together with the event that the rings are balanced (`P1311.SlicedUpTo`), which `P2011.Run` drops. The event
stands beside `Run`, so that no definition has to be changed. Same construction as `P2062.Gap1_of`. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2106
open I01 S48 P1637 P2062

/-- The rings of all callers are balanced in the limit, along one sample of the coupling. -/
def Sliced (P : ℕ → ℝ) (x : ℕ → PalmSample) : Prop := ∀ ε > 0, ∀ᶠ j in atTop, P1311.SlicedUpTo ε (P j) (x j)

/-- `P2011.Gap1` with balanced rings. -/
def Coupling : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → P660.DiskCoupled Φ (P1491.Both Φ) → ∀ K : Kernel (Core Z) EmbeddedPart, IsEmbedding Φ K →
    P1816.MixedShown ((coreLaw Φ ⊗ₘ K).map Prod.snd) → K13.HasExploration (K13.builtLaw Φ K) → ∀ P : ℕ → ℝ, (∀ j, 0 < P j) → Tendsto P atTop atTop →
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (ξ : RawSurfaceData Y) (q : Y → ℝ × (Bool → Z)) (E : Y → Bool → ST1.Sphere ≃ₜ ST1.Sphere)
      (H : ∀ (y : Y) (j : ℕ), P2011.Place (ξ.primary.finite j y)),
      IsRawChartExtraction ξ ∧ IsSharedInput (inputLaw ξ) ∧ ξ.primary.scale = P ∘ s ∧ Measurable q ∧ ξ.primary.law.map q = pairFanLaw Φ ∧
      ∀ᵐ y ∂ξ.primary.law, (P2011.Run Φ (P ∘ s) (fun j => ξ.primary.finite j y) (q y) (E y) (H y) ∧ Sliced (P ∘ s) fun j => ξ.primary.finite j y) ∧
        ∃ g : ST1.Sphere ≃ₜ ST1.Sphere, ∀ ε > 0, ∀ᶠ j in atTop, ∀ p, dist (ξ.primary.placement y j p) (g (H y j p)) < ε

variable {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- `P2062.raw_of` which keeps the event. -/
theorem raw_sliced (hM : CriticalFK.S48.FanMesh) (hΦ : IsFan Φ) (h0 : Φ.start = none) (hD : P660.DiskCoupled Φ (P1491.Both Φ)) {P : ℕ → ℝ}
    (hP0 : ∀ j, 0 < P j) (hP : Tendsto P atTop atTop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (R : P661.Raw Z Y),
      IsProbabilityMeasure R.law ∧ R.scale = P ∘ s ∧ (∀ j, Measurable (R.x j) ∧ R.law.map (R.x j) = pairLaw (R.scale j)) ∧
      Measurable R.q ∧ R.law.map R.q = coreLaw Φ ∧
      (∀ᵐ y ∂(R.law), 0 < (R.q y).2.1 ∧ Welded Φ (R.q y).2 (R.e y) ∧ P661.Placed Φ R y) ∧
      PairSpatialEstimates Φ R.law R.scale R.x (fun y => (R.q y).2) R.e R.H ∧
      ∀ᵐ y ∂(R.law), ∃ E, P2011.Run Φ (P ∘ s) (fun j => R.x j y) (R.q y).2 E (R.H y) ∧ Sliced (P ∘ s) fun j => R.x j y := by
  obtain ⟨s, hs, Y, i1, i2, law, x, q, β, E, H, a1, a2, a3, a4, a5, a6⟩ := P660.placed (X := P1491.Both Φ) (B := P1311.SlicedUpTo) hΦ h0 hD
    P1311.sliced_mono (fun ε hε => P1311.sliced_likely P1177.Gap6_of hε) hP0 hP
  refine ⟨s, hs, Y, i1, i2, ⟨law, P ∘ s, x, fun y => (β y, q y), fun y side => P660.shutOf (E y side), H⟩, a1, rfl, a2, a4.prodMk a3, a5,
    a6.mono fun y h => ⟨h.1, h.2.1, ⟨h.2.2.1, fun ε hε => (h.2.2.2.1 ε hε).1, fun ε hε => (h.2.2.2.1 ε hε).2⟩⟩,
    estimates hM hΦ h0 (fun j => hP0 _) (hP.comp hs.tendsto_atTop) a3 a4 a5 a6, a6.mono fun y h => ⟨E y, ⟨h.1, h.2.1, h.2.2.2.1, ?_⟩, h.2.2.2.2.2.1⟩⟩
  -- the second line is for the repaired `P2011.Run`
  first
  | exact ⟨h.2.2.2.2.1, fun _ _ => Eventually.of_forall fun _ => trivial, h.2.2.2.2.2.2⟩
  | exact h.2.2.2.2

/-- **The coupled fans are one extraction, with balanced rings.** Hypotheses as in `P2062.Gap1_of`. -/
theorem coupling_of (h1 : CriticalFK.I01.FiniteFanRealization) (h2 : CriticalFK.S48.FanMesh) (h3 : CriticalFK.S48.TreeExists)
    (h5 : CriticalFK.S48.FanTheorem) (h6 : CriticalFK.I01.MosaicLimitsExist) (h7 : CriticalFK.S08.P5_9)
    (h8 : CriticalFK.S48.LengthAgreement) (h9 : CriticalFK.S02.CLE4SphereLaw) : Coupling := by
  intro Ω Z _ _ _ _ T Φ hΦ h0 hD K hK hX hEx P hP0 hP
  have hE := P1699.Gap2_of h7 h8 h9
  have hTD := treeDetermines_of hE (P1700.Gap3_of h2) (P1701.Gap4_of h2)
  obtain ⟨s, hs, Y, _, _, R, hp, hsc, hx, hq, hl, hy, hgeom, hrun⟩ := raw_sliced h2 hΦ h0 hD hP0 hP
  obtain ⟨Ω₁, _, _, x, hb, e1, -, e4, q, mq, lq, hH⟩ := bare_with
    (Q := fun x q H => ∃ E, P2011.Run Φ (P ∘ s) x q.2 E H ∧ Sliced (P ∘ s) x) h1 h2 h6 hTD (P1702.Gap5_of h2) hΦ h0 hK hEx hX hp
    (fun j => by rw [hsc]; exact hP0 _) (by rw [hsc]; exact hP.comp hs.tendsto_atTop) hx hq hl hy hgeom hrun
  obtain ⟨c, hc⟩ := charts_with h7 hb
  obtain ⟨S, b1, b2, -, -⟩ := marks_with h6 hc
  have hprob : IsProbabilityMeasure x.primary.law := hb.primary.2.2.1.1
  let ξ := P1704.fresh (P1703.withCharts x c) S
  have hfst : MeasurePreserving (Prod.fst : Ω₁ × (Fin 3 → ℝ) → Ω₁) ξ.primary.law x.primary.law := measurePreserving_fst
  have hlaw : inputLaw ξ = (coreLaw Φ ⊗ₘ K).map fun w => (coreTree Φ w.1,w.2) := b1.trans e4
  let Good : ∀ (y : Ω₁ × (Fin 3 → ℝ)) (_ : Bool → ST1.Sphere ≃ₜ ST1.Sphere) (_ : ∀ j, P2011.Place (ξ.primary.finite j y)), Prop := fun y E H =>
    (P2011.Run Φ (P ∘ s) (fun j => ξ.primary.finite j y) (q y.1).2 E H ∧ Sliced (P ∘ s) fun j => ξ.primary.finite j y) ∧
      ∃ g : ST1.Sphere ≃ₜ ST1.Sphere, ∀ ε > 0, ∀ᶠ j in atTop, ∀ p, dist (ξ.primary.placement y j p) (g (H j p)) < ε
  -- one sample
  have key : ∀ᵐ y ∂ξ.primary.law, ∃ E H, Good y E H := by
    filter_upwards [hfst.quasiMeasurePreserving.ae (hH.and (near_charts h3 h5 hb.primary hc.primary))] with y hy
    obtain ⟨⟨H, ⟨E, hr, hsl⟩, g, hg⟩, hn⟩ := hy
    refine ⟨E, H, ⟨run_remark _ hr, fun ε hε => (hsl ε hε).mono fun j hj => P2063.sliced_remark _ hj⟩, g, fun ε hε => (hn ε hε).mono fun j hj p => ?_⟩
    have h1 := hj p
    have h2 : dist ((P1703.withCharts x c).primary.placement y.1 j p) (g (H j p)) < ε :=
      (congrArg (dist ((P1703.withCharts x c).primary.placement y.1 j p)) (hg j p)) ▸ h1
    exact h2
  have key' : ∀ y, ∃ E H, (∃ E H, Good y E H) → Good y E H := fun y => by
    by_cases hy : ∃ E H, Good y E H
    · obtain ⟨E, H, h⟩ := hy
      exact ⟨E, H, fun _ => h⟩
    · exact ⟨fun _ => Homeomorph.refl _, ξ.primary.placement y, fun h => absurd h hy⟩
  choose E H hEH using key'
  refine ⟨s, hs, Ω₁ × (Fin 3 → ℝ), inferInstance, ξ, fun y => (q y.1).2, E, H, b2, ?_, e1.trans hsc, mq.snd.comp measurable_fst, ?_,
    key.mono fun y hy => hEH y hy⟩
  · rw [hlaw]; exact shared_input h1 h2 h3 h5 h6 h7 hTD hΦ h0 hK hX hEx
  · have e : (fun y : Ω₁ × (Fin 3 → ℝ) => (q y.1).2) = (fun v : Core Z => v.2) ∘ q ∘ Prod.fst := rfl
    have e' : ξ.primary.law.map (q ∘ Prod.fst) = coreLaw Φ := (P599.map_pull hfst mq.aemeasurable).trans lq
    rw [e, ← Measure.map_map measurable_snd (mq.comp measurable_fst), e']
    have hfb : IsProbabilityMeasure fairBit := P659.fairBit_probability
    have := hΦ.2.2.2.1
    have s1 : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
    have s2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
    change (fairBit.prod (pairFanLaw Φ)).map Prod.snd = _
    rw [Measure.map_snd_prod, measure_univ, one_smul]

end CriticalFK.P2106
#print axioms CriticalFK.P2106.coupling_of
