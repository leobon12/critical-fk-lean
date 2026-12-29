import CriticalFK.P229Laws
import CriticalFK.P31PathConstruction
import CriticalFK.P31SignedAtoms
import CriticalFK.P31TailCharacteristic
import CriticalFK.P31CriticalExponent
import CriticalFK.P31CountClock
import CriticalFK.F04RawUniqueness
import CriticalFK.F04CadlagLaw
import MoT.S04J0

/-! P229: the raw Cauchy pair is realized by two explicit Poisson samples of
jumps, so the strong law for small jumps holds for its law. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace CriticalFK.P229
open P31

/-- Number of jumps larger than `δ` up to time `t`. -/
def bigJumps (f : ℝ≥0 → ℝ) (δ : ℝ) (t : ℝ≥0) : Set ℝ≥0 := {u | u ∈ Ioc 0 t ∧ δ < MoT.Lev.jump f u}

/-- The clock of the positive jumps of one coordinate up to time `T`. -/
def SideClock (f : ℝ≥0 → ℝ) (T : ℝ≥0) : Prop :=
  TendstoUniformlyOn (fun (δ : ℝ) t => 2 * δ * ((bigJumps f δ t).ncard : ℝ))
    (fun t : ℝ≥0 => (t : ℝ)) (𝓝[>] 0) (Iic T)

abbrev JumpList := ℕ → Option JumpSpace
def jumpLaw : Measure JumpList := MoT.poissonSeq (intensity (1 / 2) 1 false)

instance : IsProbabilityMeasure jumpLaw := by unfold jumpLaw; infer_instance

lemma jumpLaw_poisson : MoT.Lev.IsPoisson MoT.pointMeasure
    (intensity (1 / 2) (criticalIndex : ℝ) false) jumpLaw :=
  MoT.S04J0.isPoisson_poissonSeq _

def scalarRun (t : ℝ≥0) (j : JumpList) : ℝ :=
  signedLimit (1 / 2) (criticalIndex : ℝ) false (MoT.pointMeasure j) t

lemma measurable_scalarRun (t : ℝ≥0) : Measurable (scalarRun t) :=
  (measurable_signedLimit _ _ _ t).comp MoT.S04J0.measurable_pointMeasure

lemma scalarRun_levy : MoT.Lev.IsLevy scalarRun jumpLaw :=
  signed_levy jumpLaw_poisson MoT.S04J0.measurable_pointMeasure (by norm_num)

lemma markMeasure_real (J : Set ℝ≥0) (m : ℝ≥0 → ℝ) {A : Set JumpSpace} (hA : MeasurableSet A) :
    (MoT.Lev.markMeasure J m A).toReal = ({u | u ∈ J ∧ (u, m u) ∈ A}.ncard : ℝ) := by
  rw [MoT.Lev.markMeasure, Measure.sum_apply _ hA]
  simp_rw [Measure.dirac_apply' _ hA]
  have h1 : (∑' v : J, A.indicator (1 : JumpSpace → ℝ≥0∞) ((v : ℝ≥0), m v)) =
      ∑' v : ℝ≥0, ({u | u ∈ J ∧ (u, m u) ∈ A}).indicator (1 : ℝ≥0 → ℝ≥0∞) v := by
    rw [tsum_subtype J (fun v => A.indicator (1 : JumpSpace → ℝ≥0∞) (v, m v))]
    refine tsum_congr fun v => ?_
    by_cases h1 : v ∈ J <;> by_cases h2 : (v, m v) ∈ A <;> simp [h1, h2]
  rw [h1, ← tsum_subtype, Set.ncard_def]
  simp only [Pi.one_apply, ENNReal.tsum_set_one]
  cases h : ({u | u ∈ J ∧ (u, m u) ∈ A}).encard <;> simp

lemma scalarRun_clock : ∀ᵐ j ∂jumpLaw, ∀ T, SideClock (fun t => scalarRun t j) T := by
  filter_upwards [count_clock_uniform (c := 1 / 2) (by norm_num) criticalIndex false
      jumpLaw_poisson MoT.S04J0.measurable_pointMeasure,
    signed_atoms (c := 1 / 2) (by norm_num) criticalIndex false
      jumpLaw_poisson MoT.S04J0.measurable_pointMeasure] with j h1 h2 T
  refine (h1 T).congr ?_
  filter_upwards [self_mem_nhdsWithin] with δ hδ t _
  have hδ : (0 : ℝ) < δ := hδ
  have hc : (criticalIndex : ℝ) = 1 := rfl
  have he : positiveCount (MoT.pointMeasure j) δ t =
      ((bigJumps (fun t => scalarRun t j) δ t).ncard : ℝ) := by
    unfold positiveCount
    rw [h2, markMeasure_real _ _ (measurableSet_Ioc.prod measurableSet_Ioi)]
    congr 2
    ext u
    constructor
    · rintro ⟨-, h3⟩; exact h3
    · rintro h3; exact ⟨(hδ.trans h3.2).ne', h3⟩
  dsimp only
  rw [he, hc]
  simp only [Real.rpow_one, positiveWeight_false]
  ring

lemma scalarRun_law (t : ℝ≥0) :
    HasLaw (scalarRun t) (cauchyMeasure 0 (F04.cauchyTimeScale t)) jumpLaw := by
  refine ⟨(measurable_scalarRun t).aemeasurable, ?_⟩
  have : IsProbabilityMeasure (jumpLaw.map (scalarRun t)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_scalarRun t).aemeasurable).mpr inferInstance
  apply Measure.ext_of_charFun
  funext ξ
  rw [F04.cauchy_characteristic, charFun_apply_real,
    integral_map (measurable_scalarRun t).aemeasurable (by fun_prop)]
  -- limits of the truncated sums
  have hcrit : ((criticalIndex : ℝ)) = 1 := rfl
  have hc0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hm := MoT.S04J0.measurable_pointMeasure (X := JumpSpace)
  have hL : Tendsto (fun n => ∫ j, Complex.exp (((ξ * cutoffSum (MoT.pointMeasure j)
      (cutoff n) t : ℝ) : ℂ) * Complex.I) ∂jumpLaw) atTop
      (𝓝 (∫ j, Complex.exp (((ξ * scalarRun t j : ℝ) : ℂ) * Complex.I) ∂jumpLaw)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ fun j => ?_) ?_
    · have h1 := (measurable_compensatedSum (1 / 2) (criticalIndex : ℝ) (cutoff n) false t).comp hm
      have h2 : (fun j : JumpList => cutoffSum (MoT.pointMeasure j) (cutoff n) t) =
          (fun ν => compensatedSum (1 / 2) (criticalIndex : ℝ) false ν (cutoff n) t) ∘
            MoT.pointMeasure := by
        funext j; simp [compensatedSum]
      have h3 : Measurable (fun j : JumpList => cutoffSum (MoT.pointMeasure j) (cutoff n) t) :=
        h2 ▸ h1
      exact (by fun_prop : Measurable _).aestronglyMeasurable
    · rw [Complex.norm_exp_ofReal_mul_I]
    · filter_upwards [signed_compensated jumpLaw_poisson hm hc0] with j hj
      have h := (hj t).tendsto_at (mem_Iic.mpr le_rfl)
      simp only [compensatedSum, cutoffDrift_symmetric, mul_zero, add_zero] at h
      have hcont : Continuous fun x : ℝ => Complex.exp (((ξ * x : ℝ) : ℂ) * Complex.I) := by
        fun_prop
      exact (hcont.tendsto _).comp h
  have hR : Tendsto (fun n => ∫ j, Complex.exp (((ξ * cutoffSum (MoT.pointMeasure j)
      (cutoff n) t : ℝ) : ℂ) * Complex.I) ∂jumpLaw) atTop
      (𝓝 (Complex.exp (-((t : ℝ) : ℂ) * ((Real.pi * (1 / 2) * |ξ| : ℝ) : ℂ)))) := by
    have h1 := fun n => cutoff_characteristic hc0 criticalIndex (cutoff_pos n)
      jumpLaw_poisson hm t ξ
    simp_rw [h1]
    have h2 : Tendsto (fun n => ∫ x in {x : ℝ | cutoff n < |x|}, 1 - Real.cos (ξ * x)
        ∂levyMeasure (1 / 2) (criticalIndex : ℝ) false) atTop
        (𝓝 (Real.pi * (1 / 2) * |ξ|)) := by
      rw [hcrit, ← critical_cos_integral hc0 ξ]
      have hi := critical_cos_integrable hc0 ξ
      have hmono : Monotone fun n => {x : ℝ | cutoff n < |x|} := fun a b hab x hx =>
        lt_of_le_of_lt (show cutoff b ≤ cutoff a from
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hab) hx
      have h3 := tendsto_setIntegral_of_monotone
        (μ := levyMeasure (1 / 2) 1 false) (f := fun x => 1 - Real.cos (ξ * x))
        (fun n => measurableSet_lt measurable_const measurable_abs) hmono hi.integrableOn
      have hU : (⋃ n, {x : ℝ | cutoff n < |x|}) = {0}ᶜ := by
        ext x
        simp only [mem_iUnion, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff]
        constructor
        · rintro ⟨n, hn⟩ rfl
          rw [abs_zero] at hn; exact absurd hn (cutoff_pos n).le.not_gt
        · intro hx
          exact (cutoff_tendsto.eventually_lt_const (abs_pos.mpr hx)).exists
      have h4 : (∫ x in {0}ᶜ, 1 - Real.cos (ξ * x) ∂levyMeasure (1 / 2) 1 false) =
          ∫ x, 1 - Real.cos (ξ * x) ∂levyMeasure (1 / 2) 1 false := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro x hx
        have : x = 0 := by simpa using hx
        simp [this]
      rwa [hU, h4] at h3
    exact ((Complex.continuous_exp.tendsto _).comp
      (((Complex.continuous_ofReal.tendsto _).comp h2).const_mul (-((t : ℝ) : ℂ))))
  have h5 := tendsto_nhds_unique hL hR
  have h6 : (fun x => Complex.exp ((ξ : ℂ) * ((scalarRun t x : ℝ) : ℂ) * Complex.I)) =
      fun j => Complex.exp (((ξ * scalarRun t j : ℝ) : ℂ) * Complex.I) := by
    funext j; push_cast; ring_nf
  rw [h6, h5]
  congr 1
  have h7 : ((F04.cauchyTimeScale t : ℝ≥0) : ℝ) = Real.pi / 2 * t := rfl
  rw [h7]
  push_cast
  ring

/-- Both coordinates of the raw Cauchy pair have the clock, at all times. -/
theorem raw_clock : ∀ᵐ w ∂S07.rawCauchyLaw, ∀ a T,
    SideClock (fun t => S07.coordinate a (w.val t)) T := by
  have : StandardBorelSpace (Option JumpSpace) := IGBlueprint.Lib.N79_1Std.option_standard
  let ρ : Measure (JumpList × JumpList) := jumpLaw.prod jumpLaw
  let X : ℝ≥0 → JumpList × JumpList → ℝ × ℝ := fun t p => (scalarRun t p.1, scalarRun t p.2)
  have hmX : ∀ t, Measurable (X t) := fun t =>
    ((measurable_scalarRun t).comp measurable_fst).prodMk
      ((measurable_scalarRun t).comp measurable_snd)
  have hL : MoT.Lev.IsLevy (fun t p => (X t p).1) ρ :=
    F04.Transfer.levy_pullback scalarRun_levy measurable_scalarRun measurePreserving_fst
  have hR : MoT.Lev.IsLevy (fun t p => (X t p).2) ρ :=
    F04.Transfer.levy_pullback scalarRun_levy measurable_scalarRun measurePreserving_snd
  have hc : ∀ᵐ p ∂ρ, IsCadlag fun t => X t p := by
    filter_upwards [hL.cadlag, hR.cadlag] with p h1 h2
    exact h1.continuous_comp₂ h2 (φ := fun x y : ℝ => (x, y)) continuous_id
  obtain ⟨φ, hφ, he⟩ := F04.CanonicalLaw.cadlag_version (Measurable.of_eval hmX) hc
  have hmL : ∀ t, Measurable (fun w : F04.CadlagPath => (w.val t).1) := fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).fst
  have hmR : ∀ t, Measurable (fun w : F04.CadlagPath => (w.val t).2) := fun t =>
    ((measurable_pi_apply t).comp measurable_subtype_coe).snd
  have heL : ∀ᵐ p ∂ρ, ∀ t, (X t p).1 = ((φ p).val t).1 := by
    filter_upwards [he] with p hp t
    exact (congrArg (fun w : F04.CoordinatePath => (w t).1) hp).symm
  have heR : ∀ᵐ p ∂ρ, ∀ t, (X t p).2 = ((φ p).val t).2 := by
    filter_upwards [he] with p hp t
    exact (congrArg (fun w : F04.CoordinatePath => (w t).2) hp).symm
  have hi : IndepFun (fun p t => (X t p).1) (fun p t => (X t p).2) ρ :=
    indepFun_prod (Measurable.of_eval measurable_scalarRun) (Measurable.of_eval measurable_scalarRun)
  have hP : F04.IsCauchyPairLaw (ρ.map φ) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
    · exact F04.Transfer.levy_map hmL
        (fun w => w.property.continuous_comp continuous_fst) hφ (F04.Transfer.levy_congr hL heL)
    · exact F04.Transfer.levy_map hmR
        (fun w => w.property.continuous_comp continuous_snd) hφ (F04.Transfer.levy_congr hR heR)
    · apply (F04.Transfer.independent_pair_map_iff hφ
        (Measurable.of_eval hmL) (Measurable.of_eval hmR)).mpr
      exact hi.congr (heL.mono fun p hp => funext hp) (heR.mono fun p hp => funext hp)
    · intro t
      exact F04.CanonicalLaw.law_map hφ (hmL t)
        (((scalarRun_law t).comp measurePreserving_fst.hasLaw).congr
          (heL.mono fun p hp => (hp t).symm))
    · intro t
      exact F04.CanonicalLaw.law_map hφ (hmR t)
        (((scalarRun_law t).comp measurePreserving_snd.hasLaw).congr
          (heR.mono fun p hp => (hp t).symm))
  rw [F04.raw_cauchy_unique P164.rawCauchyLaw_spec hP]
  apply ThickPoints.Ha.ae_map_of_ae hφ
  filter_upwards [he, measurePreserving_fst.quasiMeasurePreserving.ae scalarRun_clock,
    measurePreserving_snd.quasiMeasurePreserving.ae scalarRun_clock] with p h1 h2 h3 a T
  rw [h1]
  cases a
  · exact h2 T
  · exact h3 T

end CriticalFK.P229
