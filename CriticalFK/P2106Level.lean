import CriticalFK.P2106Sliced
import CriticalFK.P2064
import CriticalFK.P2065

/-! P2106: `P1491.GapLevel` without `P2063.Gap1`. The event that the rings are balanced goes along with the coupling (`P2106Sliced.coupling_of`), so that
`P2063.Gap2_repaired` applies. Left are only the pieces `Gap2`, `Gap3`, `Gap4` of P2063. The assembly is the one of `P2011Plan`. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal ProbabilityTheory
namespace CriticalFK.P2106
open I01 P579 P1491 S48 P2011

/-- `P2011.Gap2` for scenes with balanced rings. -/
def Early : Prop :=
  ∀ (Ω Z : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] [StandardBorelSpace Z] (T : TreeSpace Ω) (Φ : FanSpace T Z),
    IsFan Φ → Φ.start = none → ∀ᵐ q ∂pairFanLaw Φ, ∀ S : Scene Φ q, Sliced S.P S.x → ∃ σ, S.EarlyAt σ

/-- `P2011.level_of_realized` with balanced rings in the scene: the pieces `P2011.Gap1`, `P2011.Gap2` are replaced by `Coupling`, `Early`. -/
theorem level_of_sliced (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem) (hR : CriticalFK.H18.RealizedExists) (h : CriticalFK.I01.C8_4b)
    (hg : CriticalFK.I01.L8_2_similarity_actual) (hc : CriticalFK.I01.FieldCompanionExtension)
    (g1 : Coupling) (g2 : Early) (g3 : CriticalFK.P2011.Gap3) (g4 : CriticalFK.P2011.Gap4) : CriticalFK.P1491.GapLevel := by
  intro hL red d e δ he hδ ρ hρ η hη B₀ hB₀
  -- the samples whose base is that of the design
  let B : ℕ → Set (PalmSample × TargetedSample) := fun n => B₀ n ∩ {w | w.2.base = ⌊(δ.time : ℝ) * ρ n⌋₊}
  have hB : ∀ n, (η : ℝ≥0∞) ≤ pairedLaw red e δ (ρ n) (unitPerimeter (ρ n)) (B n) := fun n =>
    (hB₀ n).trans (measure_mono_ae ((paired_base red e δ (ρ n) (unitPerimeter (ρ n))).mono fun w hw h => ⟨h, hw⟩))
  obtain ⟨Ω, Z, _, _, _, _, T, Φ, K, -, hΦ, h0, hK, hX, hE⟩ := hR
  -- the scales
  let P : ℕ → ℝ := fun n => (2:ℝ)^(S18.dyadicIndex (unitPerimeter (ρ n)))
  have hP0 : ∀ n, 0 < P n := fun n => by positivity
  have hP : Tendsto P atTop atTop := P1490.tendsto_dyadic.comp hρ
  obtain ⟨a, ha, φ₀, hφ₀, ha'⟩ : ∃ a ∈ Icc (1:ℝ) 2, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto ((fun n => unitPerimeter (ρ n) / P n) ∘ φ) atTop (𝓝 a) := by
    refine isCompact_Icc.tendsto_subseq' (Eventually.frequently ?_)
    filter_upwards [(unit_tendsto hρ).eventually_ge_atTop 1] with n hn
    obtain ⟨h1, h2⟩ := P1490.dyadic_bounds hn
    exact ⟨(one_le_div (hP0 n)).2 h1, (div_le_iff₀ (hP0 n)).2 h2.le⟩
  -- the coupling
  obtain ⟨s, hs, Y, _, ξ, q, E, H, hξ, hsh, hsc, hqm, hql, hrun⟩ := g1 Ω Z T Φ hΦ h0 (hL Ω Z T Φ hΦ h0) K hK hX hE (P ∘ φ₀) (fun j => hP0 _) (hP.comp hφ₀.tendsto_atTop)
  obtain ⟨φ₁, hφ₁, hset⟩ := chart_settles t f h hg hc hξ hsh
  have hprob : IsProbabilityMeasure ξ.primary.law := (P703.surface_basic (κ := .free) hξ).1
  obtain ⟨-, hfin, -⟩ := hξ.1.1.1
  let ψ : ℕ → ℕ := φ₀ ∘ s ∘ φ₁
  have hψ : StrictMono ψ := hφ₀.comp (hs.comp hφ₁)
  -- the events
  obtain ⟨η', hη', hev⟩ := g4 red d e δ he hδ η hη
  let κ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hκ : ∀ n, 0 < κ n := fun n => by positivity
  have key : ∀ n, ∃ S : Set PalmSample, S ⊆ {x | ∃ w ∈ B (ψ n), Seen (κ n) red x w} ∧ MeasurableSet S ∧
      ((∀ κ > 0, ∀ B : Set (PalmSample × TargetedSample), (η : ℝ≥0∞) ≤ pairedLaw red e δ (ρ (ψ n)) (unitPerimeter (ρ (ψ n))) B →
        ∃ S ⊆ {x | ∃ w ∈ B, Seen κ red x w}, MeasurableSet S ∧ (η' : ℝ≥0∞) ≤ pairLaw (P (ψ n)) S) → (η' : ℝ≥0∞) ≤ pairLaw (P (ψ n)) S) := fun n => by
    by_cases hh : ∀ κ > 0, ∀ B : Set (PalmSample × TargetedSample), (η : ℝ≥0∞) ≤ pairedLaw red e δ (ρ (ψ n)) (unitPerimeter (ρ (ψ n))) B →
        ∃ S ⊆ {x | ∃ w ∈ B, Seen κ red x w}, MeasurableSet S ∧ (η' : ℝ≥0∞) ≤ pairLaw (P (ψ n)) S
    · obtain ⟨S, h1, h2, h3⟩ := hh (κ n) (hκ n) (B (ψ n)) (hB _)
      exact ⟨S, h1, h2, fun _ => h3⟩
    · exact ⟨∅, empty_subset _, .empty, fun h => absurd h hh⟩
  choose S hS hSm hSl using key
  have hA : ∀ᶠ n in atTop, (η' : ℝ≥0∞) ≤ ξ.primary.law (ξ.primary.finite (φ₁ n) ⁻¹' S n) := by
    filter_upwards [(hρ.comp hψ.tendsto_atTop).eventually hev] with n hn
    rw [← Measure.map_apply (hfin (φ₁ n)).2.1 (hSm n), (hfin (φ₁ n)).2.2, hsc]
    exact hSl n hn
  -- one good sample
  have good : ∀ᵐ y ∂ξ.primary.law, ∀ side, StepGeometry (stepOf Φ (q y) side) := by
    refine ae_of_ae_map (p := fun q => ∀ side, StepGeometry (stepOf Φ q side)) hqm.aemeasurable ?_
    rw [hql]
    exact fan_ae hΦ (p := fun z => StepGeometry (T.step (Φ.node z []))) ((P660.fan_good hΦ).mono fun z hz => (hz []).1)
  have hq2 := ae_of_ae_map (p := fun q => ∀ S : Scene Φ q, Sliced S.P S.x → ∃ σ, S.EarlyAt σ) hqm.aemeasurable (by rw [hql]; exact g2 Ω Z T Φ hΦ h0)
  have hq3 := ae_of_ae_map (p := fun q => ∀ (S : Scene Φ q) (σ : ℕ → ℕ → ℕ), S.EarlyAt σ → S.RestAt σ) hqm.aemeasurable (by rw [hql]; exact g3 Ω Z T Φ hΦ h0)
  have hq4 := ae_of_ae_map (p := fun q => ∀ t : ℚ, 0 < t → ∀ b, ¬ S07.IsJump (stepOf Φ q red).path (Real.toNNReal ((t : ℝ) / (q.1 / a)), b)) hqm.aemeasurable
    (by rw [hql]; exact pair_quiet hΦ red a)
  obtain ⟨y, ⟨⟨⟨hr, hsl⟩, g, hgH⟩, ⟨m, hm⟩, hgood, hy2, hy3, hy4⟩, hoft⟩ := exists_often (fun n => (hfin (φ₁ n)).2.1 (hSm n)) (by exact_mod_cast hη') hA
    (hrun.and (hset.and (good.and (hq2.and (hq3.and hq4)))))
  obtain ⟨φ₂, hφ₂, hmem⟩ := extraction_of_frequently_atTop hoft
  have hw : ∀ n, ∃ w ∈ B (ψ (φ₂ n)), Seen (κ (φ₂ n)) red (ξ.primary.finite (φ₁ (φ₂ n)) y) w := fun n => hS _ (hmem n)
  choose w hwB hws using hw
  refine ⟨ψ ∘ φ₂, hψ.comp hφ₂, w, hwB, fun J hh hJ hch => ?_⟩
  have hφ : StrictMono (φ₁ ∘ φ₂) := hφ₁.comp hφ₂
  -- the chart in the frames
  have hset' : Settles (fun n => ξ.primary.finite (φ₁ (φ₂ n)) y) (fun n => H y (φ₁ (φ₂ n))) (g.trans m) := by
    intro ε hε
    obtain ⟨δ', hδ', hu⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous m.continuous) (ε / 2) (half_pos hε)
    filter_upwards [hφ₂.tendsto_atTop.eventually (hm (ε / 2) (half_pos hε)), hφ.tendsto_atTop.eventually (hgH δ' hδ')] with n h1 h2 p
    exact (dist_triangle _ (m (ξ.primary.placement y (φ₁ (φ₂ n)) p)) _).trans_lt ((add_lt_add (h1 p) (hu (h2 p))).trans_eq (add_halves ε))
  let Sc : Scene Φ (q y) :=
    { P := P ∘ ψ ∘ φ₂
      ρ := ρ ∘ ψ ∘ φ₂
      a := a
      pos := fun j => hP0 _
      a_pos := one_pos.trans_le ha.1
      scale := hP.comp (hψ.comp hφ₂).tendsto_atTop
      clock := hρ.comp (hψ.comp hφ₂).tendsto_atTop
      ratio := ha'.comp ((hs.comp hφ₁).comp hφ₂).tendsto_atTop
      x := fun n => ξ.primary.finite (φ₁ (φ₂ n)) y
      E := E y
      H := fun n => H y (φ₁ (φ₂ n))
      run := hr.sub hφ
      m := g.trans m
      settles := hset'
      κ := κ ∘ φ₂
      small := tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ₂.tendsto_atTop
      red := red
      w := w
      seen := hws
      J := J
      h := hh
      joined := hJ
      chart := hch }
  obtain ⟨σ, hσ⟩ := hy2 Sc fun ε hε => hφ.tendsto_atTop.eventually (hsl ε hε)
  exact ⟨_, _, _, σ, traced_of (hgood red) (div_pos hr.pos Sc.a_pos) hy4 hσ (hy3 Sc σ hσ)⟩

/-- **`P1491.GapLevel`** from named steps and the pieces `Gap2`, `Gap3`, `Gap4` of P2063; neither `P2063.Gap1` nor `P2011.Gap2` is needed. -/
theorem GapLevel_of (t : CriticalFK.S48.TreeExists) (f : CriticalFK.S48.FanTheorem) (h : CriticalFK.I01.C8_4b)
    (hg : CriticalFK.I01.L8_2_similarity_actual) (hc : CriticalFK.I01.FieldCompanionExtension)
    (r1 : CriticalFK.S44.P5_3) (r2 : CriticalFK.S44.TourUnique) (r3 : CriticalFK.S44.Q13_fresh) (r4 : CriticalFK.S44.Q17_return)
    (r5 : CriticalFK.S44.Q17_clock) (r6 : CriticalFK.S44.Q13_dense) (r7 : CriticalFK.S44.R_coupling) (r8 : CriticalFK.S44.R_marked)
    (r9 : CriticalFK.S44.P5_3_mixed) (r10 : CriticalFK.S44.Q13_grid) (r11 : CriticalFK.S09.LabelInput_critical) (r12 : CriticalFK.S44.Q16_source)
    (r13 : CriticalFK.S08.P5_9) (r14 : CriticalFK.S02.CLE4SphereLaw) (r15 : CriticalFK.S43.U6_1a_signs) (r16 : CriticalFK.S10.P6_1)
    (r17 : CriticalFK.S48.LengthAgreement) (r18 : CriticalFK.S10.U6_1h) (r19 : CriticalFK.S44.CritMap_exists) (r20 : CriticalFK.S44.R_jumpNodes)
    (r21 : CriticalFK.S44.Q13_fork) (r22 : CriticalFK.S44.R_lists) (r23 : CriticalFK.S44.Q13_target) (r24 : CriticalFK.S10.P5_7_line)
    (r25 : CriticalFK.S07.P5_7a)
    (a1 : CriticalFK.I01.FiniteFanRealization) (a2 : CriticalFK.S48.FanMesh) (a3 : CriticalFK.I01.MosaicLimitsExist)
    (g2 : CriticalFK.P2063.Gap2) (g3 : CriticalFK.P2063.Gap3) (g4 : CriticalFK.P2063.Gap4) : CriticalFK.P1491.GapLevel :=
  level_of_sliced t f (P1854.RealizedExists_of r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 r14 r15 r16 r17 r18 r19 r20 r21 r22 r23 r24 r25) h hg hc
    (coupling_of a1 a2 t f a3 r13 r17 r14) (P2063.Gap2_repaired a2 g2 g3 g4) P2064.Gap3_of P2065.Gap4_of

end CriticalFK.P2106
#print axioms CriticalFK.P2106.GapLevel_of
