import CriticalFK.P2062Estimates
import CriticalFK.P2062Geo
import CriticalFK.P2062Bare
import CriticalFK.P2062Charts
import CriticalFK.P2062Marks
import CriticalFK.P2062Run
import CriticalFK.P2011Plan
import CriticalFK.P1637Final

/-! P2062: **`P2011.Gap1`**: the coupled fans are one extraction. The construction of `P1637` is made twice with ONE embedding kernel, for the given
coupling and for the coupling along all sizes 1, 2, 3, ...; the input law depends on the kernel only, so it is a shared one. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2062
open I01 S48 P1637

variable {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- **The input law of the pair of fans is shared**: by the extraction along the sizes 1, 2, 3, ... with the same kernel. -/
theorem shared_input (a1 : I01.FiniteFanRealization) (a2 : S48.FanMesh) (a3 : S48.TreeExists) (a5 : S48.FanTheorem) (a6 : I01.MosaicLimitsExist)
    (h9 : S08.P5_9) (hTD : TreeDetermines) (h : IsFan Φ) (h0 : Φ.start = none) {K : Kernel (Core Z) EmbeddedPart} (hK : IsEmbedding Φ K)
    (hX : P1816.MixedShown ((coreLaw Φ ⊗ₘ K).map Prod.snd)) (hE : K13.HasExploration (K13.builtLaw Φ K)) :
    IsSharedInput ((coreLaw Φ ⊗ₘ K).map fun w => (coreTree Φ w.1,w.2)) := by
  have hP : ∀ j : ℕ, 0 < (j : ℝ) + 1 := fun j => by positivity
  have hPl : Tendsto (fun j : ℕ => (j : ℝ) + 1) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  obtain ⟨Y, i1, i2, R, hp, hsc, hx, hq, hl, hy, hgeom⟩ := P1698.Gap1_of a2 Ω Z T Φ h h0 _ hP hPl
  obtain ⟨Ω₁, _, _, x, hb, e1, ⟨e2, e3⟩, e4, -⟩ := bare_with (Q := fun _ _ _ => True) a1 a2 a6 hTD (P1702.Gap5_of a2) h h0 hK hE hX hp
    (fun j => by rw [hsc]; exact hP j) (by rw [hsc]; exact hPl) (fun j => by rw [hsc]; exact hx j) hq hl
    (hy.mono fun y a => ⟨a.1, a.2.1, a.2.2.2⟩) hgeom (.of_forall fun _ => trivial)
  obtain ⟨c, hc⟩ := charts_with h9 hb
  obtain ⟨S, b1, b2, b3, b4⟩ := marks_with a6 hc
  have hlaw : inputLaw (P1704.fresh (P1703.withCharts x c) S) = (coreLaw Φ ⊗ₘ K).map fun w => (coreTree Φ w.1,w.2) := b1.trans e4
  refine ⟨⟨_, hlaw ▸ supply_of_all a3 a5 a6 b2 (e1.trans hsc) b3 b4⟩, e4 ▸ e2, e4 ▸ P1833.free_of_bare hb, e4 ▸ e3⟩

/-- **`P2011.Gap1`.** -/
theorem Gap1_of (h1 : CriticalFK.I01.FiniteFanRealization) (h2 : CriticalFK.S48.FanMesh) (h3 : CriticalFK.S48.TreeExists)
    (h5 : CriticalFK.S48.FanTheorem) (h6 : CriticalFK.I01.MosaicLimitsExist) (h7 : CriticalFK.S08.P5_9)
    (h8 : CriticalFK.S48.LengthAgreement) (h9 : CriticalFK.S02.CLE4SphereLaw) : CriticalFK.P2011.Gap1 := by
  intro Ω Z _ _ _ _ T Φ hΦ h0 hD K hK hX hEx P hP0 hP
  have hE := P1699.Gap2_of h7 h8 h9
  have hTD := treeDetermines_of hE (P1700.Gap3_of h2) (P1701.Gap4_of h2)
  obtain ⟨s, hs, Y, _, _, R, hp, hsc, hx, hq, hl, hy, hgeom, hrun⟩ := raw_of h2 hΦ h0 hD hP0 hP
  obtain ⟨Ω₁, _, _, x, hb, e1, -, e4, q, mq, lq, hH⟩ := bare_with
    (Q := fun x q H => ∃ E, P2011.Run Φ (P ∘ s) x q.2 E H) h1 h2 h6 hTD (P1702.Gap5_of h2) hΦ h0 hK hEx hX hp
    (fun j => by rw [hsc]; exact hP0 _) (by rw [hsc]; exact hP.comp hs.tendsto_atTop) hx hq hl hy hgeom hrun
  obtain ⟨c, hc⟩ := charts_with h7 hb
  obtain ⟨S, b1, b2, -, -⟩ := marks_with h6 hc
  have hprob : IsProbabilityMeasure x.primary.law := hb.primary.2.2.1.1
  let ξ := P1704.fresh (P1703.withCharts x c) S
  have hfst : MeasurePreserving (Prod.fst : Ω₁ × (Fin 3 → ℝ) → Ω₁) ξ.primary.law x.primary.law := measurePreserving_fst
  have hlaw : inputLaw ξ = (coreLaw Φ ⊗ₘ K).map fun w => (coreTree Φ w.1,w.2) := b1.trans e4
  -- one sample
  have key : ∀ᵐ y ∂ξ.primary.law, ∃ (E : Bool → ST1.Sphere ≃ₜ ST1.Sphere) (H : ∀ j, P2011.Place (ξ.primary.finite j y)),
      P2011.Run Φ (P ∘ s) (fun j => ξ.primary.finite j y) (q y.1).2 E H ∧
        ∃ g : ST1.Sphere ≃ₜ ST1.Sphere, ∀ ε > 0, ∀ᶠ j in atTop, ∀ p, dist (ξ.primary.placement y j p) (g (H j p)) < ε := by
    filter_upwards [hfst.quasiMeasurePreserving.ae (hH.and (near_charts h3 h5 hb.primary hc.primary))] with y hy
    obtain ⟨⟨H, ⟨E, hr⟩, g, hg⟩, hn⟩ := hy
    refine ⟨E, H, run_remark _ hr, g, fun ε hε => (hn ε hε).mono fun j hj p => ?_⟩
    have h1 := hj p
    have h2 : dist ((P1703.withCharts x c).primary.placement y.1 j p) (g (H j p)) < ε :=
      (congrArg (dist ((P1703.withCharts x c).primary.placement y.1 j p)) (hg j p)) ▸ h1
    exact h2
  have key' : ∀ y, ∃ (E : Bool → ST1.Sphere ≃ₜ ST1.Sphere) (H : ∀ j, P2011.Place (ξ.primary.finite j y)),
      (∃ (E : Bool → ST1.Sphere ≃ₜ ST1.Sphere) (H : ∀ j, P2011.Place (ξ.primary.finite j y)),
        P2011.Run Φ (P ∘ s) (fun j => ξ.primary.finite j y) (q y.1).2 E H ∧
        ∃ g : ST1.Sphere ≃ₜ ST1.Sphere, ∀ ε > 0, ∀ᶠ j in atTop, ∀ p, dist (ξ.primary.placement y j p) (g (H j p)) < ε) →
      P2011.Run Φ (P ∘ s) (fun j => ξ.primary.finite j y) (q y.1).2 E H ∧
        ∃ g : ST1.Sphere ≃ₜ ST1.Sphere, ∀ ε > 0, ∀ᶠ j in atTop, ∀ p, dist (ξ.primary.placement y j p) (g (H j p)) < ε := fun y => by
    by_cases hy : ∃ (E : Bool → ST1.Sphere ≃ₜ ST1.Sphere) (H : ∀ j, P2011.Place (ξ.primary.finite j y)),
        P2011.Run Φ (P ∘ s) (fun j => ξ.primary.finite j y) (q y.1).2 E H ∧
        ∃ g : ST1.Sphere ≃ₜ ST1.Sphere, ∀ ε > 0, ∀ᶠ j in atTop, ∀ p, dist (ξ.primary.placement y j p) (g (H j p)) < ε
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

end CriticalFK.P2062
#print axioms CriticalFK.P2062.Gap1_of
