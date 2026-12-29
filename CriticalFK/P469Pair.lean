import CriticalFK.P469Mix
import CriticalFK.S44StatementsNest

/-! The Q12 path, including the all-threshold clock, on the surface sample space. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S07

private theorem measurable_marked_corner : Measurable
    (fun z : Side → ℝ => (cornerLaw (z .left, z .right)).map (Prod.mk z)) := by
  have hc : Measurable fun z : Side → ℝ => cornerLaw (z .left, z .right) :=
    (P165.measurable_cornerLaw P149.L5_1_of).comp
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  let κ : Kernel (Side → ℝ) CornerPath := ⟨_, hc⟩
  have : IsFiniteKernel κ :=
    ⟨⟨1, ENNReal.one_lt_top, fun z => P165.cornerLaw_mass P149.L5_1_of _⟩⟩
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have e : (fun z : Side → ℝ => ((cornerLaw (z .left, z .right)).map (Prod.mk z)) s) =
      fun z => κ z (Prod.mk z ⁻¹' s) :=
    funext fun z => Measure.map_apply measurable_prodMk_left hs
  rw [e]
  exact Kernel.measurable_kernel_prodMk_left hs

theorem cornerMix_snd : S42.cornerMix.map Prod.snd =
    ((volume.restrict (univ.pi fun _ : Side => Ioi (0 : ℝ))).withDensity
      fun z => ENNReal.ofReal ((z .left + z .right) ^ (-2 : ℝ))).bind
        (fun z => cornerLaw (z .left, z .right)) := by
  have hc : Measurable fun z : Side → ℝ => cornerLaw (z .left, z .right) :=
    (P165.measurable_cornerLaw P149.L5_1_of).comp
      ((measurable_pi_apply _).prodMk (measurable_pi_apply _))
  ext s hs
  rw [Measure.map_apply measurable_snd hs, S42.cornerMix,
    Measure.bind_apply (measurable_snd hs) measurable_marked_corner.aemeasurable,
    Measure.bind_apply hs hc.aemeasurable]
  apply lintegral_congr
  intro z
  rw [Measure.map_apply measurable_prodMk_left (measurable_snd hs)]
  rfl

theorem cornerMix_clock : ∀ᵐ q ∂S42.cornerMix,
    ∀ T : ℝ≥0, (T : ℝ≥0∞) < q.2.1 → ∀ a, P229.SideClock (sidePath q.2 a) T := by
  have hp : ∀ᵐ z ∂((volume.restrict (univ.pi fun _ : Side => Ioi (0 : ℝ))).withDensity
      fun z => ENNReal.ofReal ((z .left + z .right) ^ (-2 : ℝ))),
      (z .left, z .right) ∈ F04.positiveQuadrant := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ioi)] with z hz
    exact ⟨hz .left trivial, hz .right trivial⟩
  have h := sfinite_mix_clock
    ((measurable_pi_apply Side.left).prodMk (measurable_pi_apply Side.right)) hp
  rw [← cornerMix_snd] at h
  exact ae_of_ae_map measurable_snd.aemeasurable h

theorem nest_pair_clock (hF : S44.Q14_family) (h12 : S42.Q12_pair) :
    ∃ V : S44.Duo → CornerPath,
      AEMeasurable (fun x => ((fun s => (S41.len 2 (S44.ofSide7 s) x.1).toReal), V x))
        S44.duoLaw ∧
      ∀ᵐ x ∂S44.duoLaw,
        0 < (S44.trunkLen .left x).toReal ∧
        (V x).1 = ENNReal.ofReal (2 / Real.pi * (S44.trunkLen .left x).toReal) ∧
        (∀ s, S42.Fills (S44.nestLens (S44.ofSide7 s) x) ∧
          S42.Shrinks (S44.nestLens (S44.ofSide7 s) x) ∧
          S42.Traces (S44.nestLens (S44.ofSide7 s) x) (S42.trunkPath (V x) s)) ∧
        (∀ t : ℝ≥0, (V x).1 ≤ (t : ℝ≥0∞) → (V x).2.val t = 0) ∧
        ∀ T : ℝ≥0, (T : ℝ≥0∞) < (V x).1 → ∀ a, P229.SideClock (sidePath (V x) a) T := by
  obtain ⟨c, Q, B, hm, hQ, hB, hFam, -⟩ := hF
  obtain ⟨V, hVm, ⟨k, -, -, hlaw⟩, hV⟩ :=
    h12 S44.Duo _ _ _ c Q B S44.duoLaw _ _ _ hm hQ hB hFam
  have hg : ∀ᵐ q ∂S42.cornerMix,
      (∀ t : ℝ≥0, q.2.1 ≤ (t : ℝ≥0∞) → q.2.2.val t = 0) ∧
      ∀ T : ℝ≥0, (T : ℝ≥0∞) < q.2.1 → ∀ a, P229.SideClock (sidePath q.2 a) T :=
    P459.cornerMix_zero.and cornerMix_clock
  have h := Measure.ae_smul_measure hg k
  rw [← hlaw] at h
  have h' := ae_of_ae_map hVm h
  exact ⟨V, hVm, hV.and h' |>.mono fun x hx =>
    ⟨hx.1.1, hx.1.2.1, hx.1.2.2, hx.2.1, hx.2.2⟩⟩

end CriticalFK.P469

#print axioms CriticalFK.P469.cornerMix_clock
#print axioms CriticalFK.P469.nest_pair_clock
