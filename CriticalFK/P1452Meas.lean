import CriticalFK.P1452Fix

/-! P1452: measurability of the bad records, the model law on the sample space of P348, and the transfer of a rate. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1452
open I01 P568 S15

theorem radius_pos (c : GridCode) : 0 < (actualShell c).radius := by
  change 0 < ((2 : ℕ) : ℝ) ^ (-(c.1 : ℤ)); positivity

theorem zoom_measurable (c : GridCode) : Measurable (zoom c) := P519.zoomPair_measurable shellWindow _ (radius_pos c) _

theorem measurable_dec {A : Type*} [MeasurableSpace A] {p : A → Prop} [DecidablePred p] (hp : MeasurableSet {a | p a}) :
    Measurable fun a => decide (p a) := by
  refine measurable_to_bool ?_
  have : (fun a => decide (p a)) ⁻¹' {true} = {a | p a} := by ext a; simp
  rwa [this]

theorem coinRecord_measurable {Ψ : P568.Profile} (h : ∀ i, Measurable (Ψ i)) : Measurable (coinRecord Ψ) := by
  refine measurable_fst.prodMk (measurable_pi_iff.2 fun c => measurable_dec
    (p := fun v : FieldPair × Coins => safe c ∧ ENNReal.ofReal (v.2 c) < min (Ψ (actualShell c).label (zoom c v.1)) 1) ?_)
  refine (MeasurableSet.const (safe c)).inter ?_
  exact measurableSet_lt (ENNReal.measurable_ofReal.comp ((measurable_pi_apply c).comp measurable_snd))
    ((((h _).comp (zoom_measurable c)).comp measurable_fst).min measurable_const)

theorem circle_measurable (H : ℝ) (s : Shell) :
    MeasurableSet {F : FieldPair | Aligned wideGeometry (fun z r => quantumCircle F.1 z r) H s} := by
  have m1 : Measurable fun F : FieldPair => quantumCircle F.1 s.center (wideGeometry.outerCircle * s.radius) :=
    (P40.measurable_circle _ _ _).comp measurable_fst
  unfold Aligned
  exact (MeasurableSet.const _).inter (measurableSet_le ((m1.add_const _).add_const _).abs measurable_const)

theorem aligned_measurable (p : Parameters) (c : GridCode) : MeasurableSet (aligned p c) := by
  unfold aligned
  refine (MeasurableSet.const _).inter ((circle_measurable _ _).inter ?_)
  let P : GridCode → Prop := fun d => candidate p d ∧ (actualShell d).label = (actualShell c).label ∧
    d.1 + p.stride * p.delay < c.1 ∧ (enlargedDisk shellGeometry (actualShell d) ∩ enlargedDisk shellGeometry (actualShell c)).Nonempty
  have hm : MeasurableSet (⋂ d : GridCode, ⋂ _ : P d,
      {F : FieldPair | Aligned wideGeometry (fun z r => quantumCircle F.1 z r) p.height (actualShell d)}ᶜ) :=
    MeasurableSet.iInter fun d => MeasurableSet.iInter fun _ => (circle_measurable _ _).compl
  refine (congrArg MeasurableSet (Set.ext fun F => ?_)).mpr hm
  simp only [mem_iInter]
  exact ⟨fun h d hd => h d hd.1 hd.2.1 hd.2.2.1 hd.2.2.2, fun h d a1 a2 a3 a4 => h d ⟨a1, a2, a3, a4⟩⟩

theorem bad_measurable (p : Parameters) (K : Set ℂ) (N : ℕ) : MeasurableSet (bad p K N) := by
  refine MeasurableSet.compl (s := {v | covered p K N v}) ?_
  unfold covered
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun S => ?_
  refine MeasurableSet.inter ?_ (MeasurableSet.const _)
  have e : {v : Record | ∀ c ∈ S, admissible p N c ∧ v.1 ∈ aligned p c ∧ v.2 c = true} =
      ⋂ c ∈ S, {v : Record | admissible p N c ∧ v.1 ∈ aligned p c ∧ v.2 c = true} := by ext v; simp
  change MeasurableSet {v : Record | ∀ c ∈ S, admissible p N c ∧ v.1 ∈ aligned p c ∧ v.2 c = true}
  rw [e]
  refine Finset.measurableSet_biInter _ fun c _ => (MeasurableSet.const _).inter ((measurable_fst (aligned_measurable p c)).inter ?_)
  have m : Measurable fun v : Record => v.2 c := (measurable_pi_apply c).comp measurable_snd
  exact m (MeasurableSet.singleton true)

/-- The two fields and the first slot of every shell. -/
def toPair (ω : ShellSample) : FieldPair × Coins := ((gaugeField ω.1, ω.1.2), fun c => ω.2 c 0)

theorem coin_law : shellSeedLaw.map (fun u : GridCode → ℕ → ℝ => fun c => u c 0) = coinLaw := by
  unfold shellSeedLaw coinLaw
  have h := Measure.infinitePi_map_pi (μ := fun _ : GridCode => Measure.infinitePi fun _ : ℕ => S10.phaseLaw)
    (f := fun _ (v : ℕ → ℝ) => v 0) (fun _ => measurable_pi_apply 0)
  rw [h]
  congr 1
  funext c
  exact Measure.infinitePi_map_eval _ _

theorem toPair_measurable : Measurable toPair :=
  ((P342.measurable_gaugeField.comp measurable_fst).prodMk (measurable_snd.comp measurable_fst)).prodMk
    (measurable_pi_iff.2 fun c => (measurable_pi_apply 0).comp ((measurable_pi_apply c).comp measurable_snd))

theorem toPair_law (R : ℝ) : (shellLaw R).map toPair = (P568.gaugeLaw R).prod coinLaw := by
  have := P342.exterior_prob R
  have m1 : Measurable fun ω : GaugeSample => (gaugeField ω, ω.2) := P342.measurable_gaugeField.prodMk measurable_snd
  have m2 : Measurable fun u : GridCode → ℕ → ℝ => fun c => u c 0 :=
    measurable_pi_iff.2 fun c => (measurable_pi_apply 0).comp (measurable_pi_apply c)
  have h := Measure.map_prod_map (exteriorGauge R) shellSeedLaw m1 m2
  rw [coin_law] at h
  exact h.symm

theorem model_apply (R : ℝ) {Ψ : P568.Profile} (h : ∀ i, Measurable (Ψ i)) {B : Set Record} (hB : MeasurableSet B) :
    modelLaw (P568.gaugeLaw R) Ψ B = shellLaw R {ω | coinRecord Ψ (toPair ω) ∈ B} := by
  unfold modelLaw
  rw [← toPair_law, Measure.map_map (coinRecord_measurable h) toPair_measurable,
    Measure.map_apply ((coinRecord_measurable h).comp toPair_measurable) hB]
  rfl

/-- A rate for one law gives convergence for the other. -/
theorem to_zero {Ω Ω' X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Ω'} [IsProbabilityMeasure ν] {Φ : Ω → X} {Θ : Ω' → X} (mΦ : Measurable Φ) (mΘ : Measurable Θ) (hac : μ.map Φ ≪ ν.map Θ)
    {B : ℕ → Set X} {a ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0))
    (h : ∀ᶠ N in atTop, MeasurableSet (B N) ∧ ν (Θ ⁻¹' B N) ≤ ε N ∧ a N ≤ μ (Φ ⁻¹' B N)) : Tendsto a atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  obtain ⟨δ, hδ, H⟩ := P348.ac_eps hac hη.ne'
  filter_upwards [hε.eventually (gt_mem_nhds hδ), h] with N h1 ⟨h2, h3, h4⟩
  refine h4.trans ?_
  rw [← Measure.map_apply mΦ h2]
  refine (H _ h2 ?_).le
  rw [Measure.map_apply mΘ h2]
  exact h3.trans_lt h1

end CriticalFK.P1452
