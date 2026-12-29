import CriticalFK.P487Mobius
import CriticalFK.P487Sides
import CriticalFK.P189Length
import CriticalFK.P494Scale
import CriticalFK.P99Limit
import CriticalFK.S48StatementsStep
import CriticalFK.S48StatementsSphere
import MoT.Pf.S18_N7ma

/-! `S48.LengthAgreement`: lengths of the loops inside of a side, on the sphere and in the side disk. -/
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P487
open S04 S08 S09 S48 P484

/-- What is used of the loops of a disk. -/
def LoopsOk (Γ : ST3.LoopCollection) : Prop :=
  Γ.IsSimpleDisjoint ∧ ∀ i : ST3.Occurrence Γ, (ST3.occurrenceLoop i).trace ⊆ OnePoint.some '' Metric.ball (0 : ℂ) 1

/-- The loops of the critical disk are regular; read from the exploration, which has disks with this law. -/
theorem loops_ok (h : StepExists) :
    ∀ᵐ Γ ∂(ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection), LoopsOk Γ := by
  obtain ⟨Ω, _, _, μ, S, hμ, hm, -, -, -, hl, -, hg, -⟩ := h
  have : PolishSpace ST3.LoopCollection := ST3.collection_polish
  have hf : Measurable fun ω => (S ω).disk.2 := measurable_snd.comp hm
  have hν : μ.map (fun ω => (S ω).disk.2) = (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection) := by
    have e : (fun ω => (S ω).disk.2) = Prod.snd ∘ fun ω => (S ω).disk := rfl
    rw [e, ← Measure.map_map measurable_snd hm, hl, unitLaw]
    have hp : IsProbabilityMeasure ((S05.K 2 1).prod (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection)) := by
      rw [← unitLaw, ← hl]; exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 hμ
    have h1 := hp.measure_univ
    have hn : (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection) univ = 1 := measure_univ
    rw [← univ_prod_univ, Measure.prod_prod, hn, mul_one] at h1
    have : IsProbabilityMeasure (S05.K 2 1) := ⟨h1⟩
    exact Measure.snd_prod
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hg.mono fun ω h => h.1))
  let E : Set (ST3.LoopCollection × Ω) := {p | p.2 ∈ Nᶜ ∧ (S p.2).disk.2 = p.1}
  have hE : MeasurableSet E := (measurable_snd hNm.compl).inter
    (measurableSet_eq_fun (hf.comp measurable_snd) measurable_fst)
  rw [← hν]
  have : IsProbabilityMeasure (μ.map fun ω => (S ω).disk.2) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 hμ
  have h1 := MoT.Pf.S18_N7m.nullMeasurableSet_proj (μ.map fun ω => (S ω).disk.2) hE
  have h2 : ∀ᵐ Γ ∂(μ.map fun ω => (S ω).disk.2), ∃ ω, (Γ, ω) ∈ E := by
    refine ae_iff.2 ?_
    have h3 := Measure.map_apply₀ hf.aemeasurable h1.compl
    refine (show _ = _ from h3).trans (measure_mono_null (fun ω hω => ?_) hN0)
    by_contra hn
    exact hω ⟨ω, hn, rfl⟩
  filter_upwards [h2] with Γ hΓ
  obtain ⟨ω, hω, e⟩ := hΓ
  have e : (S ω).disk.2 = Γ := e
  rw [← e]
  have h4 : RegularDisk (S ω).disk := by
    by_contra hn; exact hω (hN hn)
  exact h4.2.2.2.2

/-- Almost every sphere has a proper record at each of its loops. -/
theorem all_long {J : Measure CutRecord} (j1 : J.map Prod.fst = decoratedLoopPalm (ST2.Pcrit : Measure ST2.State)
      (ST3.cle4Law : Measure ST3.LoopCollection)) (j4 : AEMeasurable Prod.fst J)
    (hc : CutIdentity 2 criticalPalmConstant (ST2.Pcrit : Measure ST2.State)
      (ST3.cle4Law : Measure ST3.LoopCollection) (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection)) :
    ∀ᵐ r ∂J, ∀ j : ST3.Occurrence r.1.2.1, 0 < intrinsicLength r.1.1 (ST3.occurrenceLoop j) := by
  have h1 := (P189.length_core hc P192.intrinsic_version_closed).2.2.2
  unfold P189.samplingOf at h1
  have h2 : ∀ᵐ x ∂((ST2.Pcrit : Measure ST2.State).prod (ST3.cle4Law : Measure ST3.LoopCollection)),
      ∀ j : ST3.Occurrence x.2, 0 < intrinsicLength x.1 (ST3.occurrenceLoop j) := by
    filter_upwards [Measure.ae_ae_of_ae_bind P189.sampling_measurable.aemeasurable h1] with x hx
    have m : Measurable fun p : Fin 3 → ST3.Sphere => (x, p) := measurable_prodMk_left
    have h3 := ae_of_ae_map m.aemeasurable hx
    have : IsProbabilityMeasure (ST2.threeAreaMarks (x.1.2 : Measure ST3.Sphere)) := by
      unfold ST2.threeAreaMarks
      exact (Measure.isProbabilityMeasure_map_iff P11.measurable_triple.aemeasurable).2 inferInstance
    obtain ⟨p, hp⟩ := h3.exists
    exact hp
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h2)
  have h3 : ∀ᵐ x ∂decoratedLoopPalm (ST2.Pcrit : Measure ST2.State) (ST3.cle4Law : Measure ST3.LoopCollection),
      (x.1, x.2.1) ∉ N := by
    have mN : MeasurableSet {x : DecoratedPalmPoint | (x.1, x.2.1) ∈ N} :=
      (measurable_fst.prodMk measurable_snd.fst) hNm
    unfold decoratedLoopPalm
    refine P189.ae_bind P170.decorated_measurable.aemeasurable mN (fun y hy => hy) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with x hx
    have m : Measurable fun y : ST3.Loop × Bool => (x.1, x.2, y.1, y.2) := by fun_prop
    rw [Measure.map_apply m mN]
    exact measure_eq_zero_iff_ae_notMem.2 (ae_of_all _ fun p hp => hx hp)
  rw [← j1] at h3
  filter_upwards [ae_of_ae_map j4 h3] with r hr
  by_contra hn
  exact hr (hN hn)

theorem scaled_field (d : DiskState) (ℓ : ℝ) :
    (scaleDisk (ℓ ^ 2)⁻¹ d).1 = shift d.1 (-Real.log ℓ) := by
  have e : Real.log (ℓ ^ 2)⁻¹ / 2 = -Real.log ℓ := by
    rw [Real.log_inv, Real.log_pow]; push_cast; ring
  change shift d.1 (Real.log (ℓ ^ 2)⁻¹ / 2) = _
  rw [e]

/-- The side disk is regular. -/
theorem side_regular {x : PalmPoint} {sd : Bool} {d : DiskState} {e : SphereClosureMap} {ℓ : ℝ} (hℓ : 0 < ℓ)
    (h : InteriorCut 2 x sd d e) (hc : CircleLength d.2.2 ℓ) (ha : 0 < diskArea d) {Γ : ST3.LoopCollection}
    (hΓ : LoopsOk Γ) (t : ℝ) :
    RegularDisk ((scaleDisk (ℓ ^ 2)⁻¹ d, boundaryLabel d.2.2 (-1) t), Γ) := by
  have hA : 0 < (ℓ ^ 2)⁻¹ := by positivity
  have hs : Real.sqrt (ℓ ^ 2)⁻¹ = ℓ⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hℓ.le]
  have hd : d = diskState 2 d.1 := by obtain ⟨M, φ, -, -, -, -, -, -, h0, -⟩ := h; exact h0
  have e2 : ((scaleDisk (ℓ ^ 2)⁻¹ d).2.2 : Measure ℂ) = ((ℓ⁻¹).toNNReal : ℝ≥0∞) • (d.2.2 : Measure ℂ) := by
    rw [P494.scaleDisk_eq hA, hs]; exact FiniteMeasure.toMeasure_smul _ _
  have e1 : ((scaleDisk (ℓ ^ 2)⁻¹ d).2.1 : Measure ℂ) = (((ℓ ^ 2)⁻¹).toNNReal : ℝ≥0∞) • (d.2.1 : Measure ℂ) := by
    rw [P494.scaleDisk_eq hA]; exact FiniteMeasure.toMeasure_smul _ _
  have hc0 : ((ℓ⁻¹).toNNReal : ℝ≥0∞) ≠ 0 := by simpa using hℓ
  refine ⟨mem_sphere_zero_iff_norm.2 (P91.label_mem _ (show ‖(-1 : ℂ)‖ = 1 by simp) t), ?_, ?_, ?_, hΓ.1, hΓ.2⟩
  · change CircleLength ((scaleDisk (ℓ ^ 2)⁻¹ d).2.2 : Measure ℂ) 1
    rw [e2]
    obtain ⟨c1, c2, c3, c4⟩ := hc
    refine ⟨by rw [Measure.smul_apply, c1, smul_zero], ?_, fun z => by rw [Measure.smul_apply, c3, smul_zero], fun O hO hO' => ?_⟩
    · rw [Measure.smul_apply, c2, smul_eq_mul]
      change ENNReal.ofReal ℓ⁻¹ * _ = _
      rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hℓ.ne']
    · rw [Measure.smul_apply, smul_eq_mul]
      exact ENNReal.mul_pos hc0 (c4 O hO hO').ne'
  · change ((scaleDisk (ℓ ^ 2)⁻¹ d).2.1 : Measure ℂ) (Metric.ball 0 1)ᶜ = 0
    rw [e1, Measure.smul_apply]
    have h0 : (d.2.1 : Measure ℂ) (Metric.ball 0 1)ᶜ = 0 := by
      rw [hd]
      change ((finiteVersion ((stripArea 2 d.1).map compactify) : FiniteMeasure ℂ) : Measure ℂ) _ = 0
      by_cases hf : IsFiniteMeasure ((stripArea 2 d.1).map compactify)
      · rw [show finiteVersion ((stripArea 2 d.1).map compactify) = ⟨_, hf⟩ from dite_eq_left hf]
        have := P99.area_off d.1
        rwa [show {z : ℂ | ‖z‖ < 1} = Metric.ball 0 1 by ext z; simp] at this
      · rw [show finiteVersion ((stripArea 2 d.1).map compactify) = 0 from dite_eq_right hf]
        rfl
    rw [h0, smul_zero]
  · change 0 < diskArea (scaleDisk (ℓ ^ 2)⁻¹ d)
    rw [P494.area_scale hA]; positivity

/-- One loop inside of a side. -/
theorem length_side {s : ST2.State} {η₀ : ST3.Loop} {b sd : Bool} {d : DiskState} {e : SphereClosureMap} {ℓ : ℝ}
    (hℓ : 0 < ℓ) (h : InteriorCut 2 (s, η₀, b) sd d e) {η ζ : ST3.Loop} (hη : η.IsSimple)
    (hηb : η.trace ⊆ OnePoint.some '' Metric.ball (0 : ℂ) 1)
    (hζ : ζ.trace = closureExtension e '' {z : ℂ | OnePoint.some z ∈ η.trace})
    (hl : 0 < intrinsicLength s ζ) :
    intrinsicLength s ζ = ℓ * cutLength (scaleDisk (ℓ ^ 2)⁻¹ d) η := by
  obtain ⟨M, φ, m1, m2, m3, -, m5, m6, -, -⟩ := h
  -- a proper record at the loop of the sphere
  have hex : ∃ (p : QuantumPair) (side : Bool) (e : Bool → SphereClosureMap),
      ActualPair 2 (s, ζ, side) p e ∧ ProperPair p := by
    by_contra hn
    unfold intrinsicLength at hl
    rw [dite_eq_right hn] at hl
    exact lt_irrefl _ hl
  obtain ⟨p, b', e', hp, hg⟩ := hex
  rw [P189.intrinsicLength_eq P192.intrinsic_version_closed _ _ _ _ _ hp hg]
  -- the chart of the interior of the loop of the disk
  obtain ⟨n, hn⟩ := exists_chartOk hη hηb
  obtain ⟨hi, -⟩ := inside_ball hη hηb
  set ψ := chartMap n η
  have cψ : Conf ψ dWin dWin := chartMap_conf n η
  have hψ : (fun z => (OnePoint.some (ψ z) : ST3.Sphere)) '' Metric.ball 0 1 = ST3.loopInterior η := by
    have e0 : ψ = S05M2.rmap (P39.complementWindow η) (TopologicalSpace.denseSeq ℂ n) := ite_eq_left hn
    rw [e0, ← P39.inside_eq_loopInterior hη hi,
      ← (P39.interiorMap_spec (P39.planeTrace_jordan hη hi) hn.1).1.2.image_eq, image_image]
  have dψ : DifferentiableOn ℂ ψ (Metric.ball 0 1) := by have := cψ.diff; rwa [P189.points_disk] at this
  have iψ : InjOn ψ (Metric.ball 0 1) := by have := cψ.inj; rwa [P189.points_disk] at this
  have bψ : MapsTo ψ (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz => by
    have := cψ.maps (show z ∈ points dWin by rwa [P189.points_disk])
    rwa [P189.points_disk] at this
  have dc : DifferentiableOn ℂ (φ ∘ ψ) (Metric.ball 0 1) := m2.comp dψ bψ
  have ic : InjOn (φ ∘ ψ) (Metric.ball 0 1) := m3.comp iψ bψ
  -- its image is one side of the loop of the sphere
  let F : ℂ → ST3.Sphere := fun z => M (OnePoint.some (φ z))
  have cF : ContinuousOn F (Metric.ball 0 1) :=
    M.continuous.comp_continuousOn (OnePoint.continuous_coe.comp_continuousOn m2.continuousOn)
  have iF : InjOn F (Metric.ball 0 1) := fun z hz w hw h => m3 hz hw (OnePoint.coe_injective (M.injective h))
  have hR : {z : ℂ | OnePoint.some z ∈ η.trace} ⊆ Metric.ball 0 1 := fun z hz => by
    obtain ⟨w, hw, e⟩ := hηb hz
    rwa [← OnePoint.coe_injective e]
  have hF : F '' (ψ '' Metric.ball 0 1) = (fun z => M (OnePoint.some ((φ ∘ ψ) z))) '' Metric.ball 0 1 := by
    rw [image_image]; rfl
  have hconn : IsPreconnected (ST3.loopInterior ζ) := by
    obtain ⟨M', φ', -, d', -, e2, -⟩ := pair_side hp hg false
    change IsPreconnected (sideDomain ζ false)
    rw [← e2]
    exact (convex_ball _ _).isPreconnected.image _
      (M'.continuous.comp_continuousOn (OnePoint.continuous_coe.comp_continuousOn d'.continuousOn))
  obtain ⟨sd', hsd⟩ := interior_image (ζ := ζ) hηb cF iF
    (hζ.trans (image_congr fun z hz => m5 z (hR hz))) (U := ψ '' Metric.ball 0 1) (image_subset_iff.2 bψ)
    (by rw [image_image]; exact hψ) ((convex_ball _ _).isPreconnected.image _ dψ.continuousOn)
    ⟨ψ 0, 0, Metric.mem_ball_self one_pos, rfl⟩ (by
      rw [hF]
      have : (fun z => M (OnePoint.some ((φ ∘ ψ) z))) '' Metric.ball 0 1 =
          M '' (OnePoint.some '' ((φ ∘ ψ) '' Metric.ball 0 1)) := by simp only [image_image]
      rw [this]
      exact M.isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap _ (P189.image_open dc ic))) hconn
  obtain ⟨M', φ', n1, n2, n3, n4, n5⟩ := pair_side hp hg sd'
  rw [← n5, ← mass_chart s m1 dc ic n1 n2 n3 (hF.symm.trans (hsd.trans n4.symm)),
    cutLength_eq _ cψ hψ, scaled_field d ℓ]
  have e1 : unitChart (shift d.1 (-Real.log ℓ)) = shift (chg 2 dWin φ (fieldAt s M)) (-Real.log ℓ) := by
    unfold unitChart
    rw [P65.chg_shift 2 P189.conf_logUncayley]
    congr 1
    rw [m6]; exact P189.unitChart_chg (conf_top m2 m3) _
  rw [e1, P65.chg_shift 2 cψ, mass_shift, chg_comp 2 (conf_top m2 m3) cψ, Real.exp_neg, Real.exp_log hℓ,
    ← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul]

theorem LengthAgreement_of (h : CriticalFK.S48.StepExists) : CriticalFK.S48.LengthAgreement := by
  intro J j1 j2 j4 j5 j3
  have hlong := all_long j1 j4 ⟨J, j1, j2, j3, j4, j5⟩
  have j2' : J.map (fun r => (r.2.1, r.2.2.2)) = (quantumPairLaw 2 criticalPalmConstant).prod
    (Measure.pi fun _ : Bool => (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection)) := j2
  have hsf := (P189.pair_facts P192.intrinsic_version_closed).1
  have hloops : ∀ᵐ r ∂J, ∀ side, LoopsOk (r.2.2.2 side) := by
    refine ae_of_ae_map (p := fun q : PairSample => ∀ side, LoopsOk (q.2 side)) j5 ?_
    rw [j2']
    have h0 : ∀ᵐ q ∂(Measure.pi fun _ : Bool =>
        (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection)), ∀ side, LoopsOk (q side) :=
      ae_all_iff.2 fun side => (measurePreserving_eval (fun _ : Bool =>
        (ST3.nestedDiskLaw 1 zero_lt_one : Measure ST3.LoopCollection)) side).quasiMeasurePreserving.ae (loops_ok h)
    exact Measure.quasiMeasurePreserving_snd.ae h0
  have harea : ∀ᵐ r ∂J, 0 < diskArea r.2.1.2.1.1 ∧ 0 < diskArea r.2.1.2.1.2 := by
    refine ae_of_ae_map (p := fun q : PairSample => 0 < diskArea q.1.2.1.1 ∧ 0 < diskArea q.1.2.1.2) j5 ?_
    rw [j2']
    refine Measure.quasiMeasurePreserving_fst.ae (p := fun q : QuantumPair => 0 < diskArea q.2.1.1 ∧ 0 < diskArea q.2.1.2) ?_
    by_cases hex : ∃ K, IsDiskAreaKernel 2 K
    · have hK : IsDiskAreaKernel 2 (diskAreaKernel 2) := by
        rw [show diskAreaKernel 2 = hex.choose from dite_eq_left hex]; exact hex.choose_spec
      filter_upwards [(P170.quantumPair_ae (C := criticalPalmConstant) (by rw [P189.shape_two]; exact one_pos) hK).2] with p hp
      obtain ⟨⟨-, a1, a2⟩, a3, a4⟩ := hp
      exact ⟨a3 ▸ a1, by rw [a4]; linarith⟩
    · have e0 : quantumPairLaw 2 criticalPalmConstant = 0 := by
        unfold quantumPairLaw matchedPairLaw
        rw [show diskAreaKernel 2 = fun _ _ => 0 from dite_eq_right hex]
        simp
      rw [e0]; simp
  filter_upwards [hlong, hloops, harea, j3] with r h1 h2 h3 h4
  obtain ⟨⟨hℓ, -, -, -, -, c1, c2, -, -, l1, l2, -⟩, -, -⟩ := h4
  refine ⟨?_, ?_⟩
  · rintro (_ | _)
    · exact side_regular hℓ c1 l1 h3.1 (h2 false) 0
    · exact side_regular hℓ c2 l2 h3.2 (h2 true) 0
  · rintro (_ | _) i j hij
    · exact length_side hℓ c1 ((h2 false).1.1 i) ((h2 false).2 i) hij (h1 j)
    · exact length_side hℓ c2 ((h2 true).1.1 i) ((h2 true).2 i) hij (h1 j)

#print axioms LengthAgreement_of
end CriticalFK.P487
