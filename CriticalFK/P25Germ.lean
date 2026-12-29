import InteractingSLE.GFF.LocalSets.UnionLaw
import InteractingSLE.GFF.LocalSets.SubdomainLaw
import InteractingSLE.GFF.LocalSets.Prop38Moment
import InteractingSLE.Spec.Sec5.Aux61OldBTriv

/-! P25: the mean given any record of a local set, if it is harmonic off the set, is the mean given
the germs of the set, in every pairing. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal
open QuantumZipper (H zeroGFFTestCov)
open LQGMetric (DistOn TestOn IsZeroBoundaryGFF measurable_distOn_apply)
open InteractingSLE InteractingSLE.LocalSets
namespace CriticalFK.P25
universe u
variable {Ω : Type u} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem sq_integral_mul_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ x, f x * g x ∂P) ^ 2 ≤ (∫ x, f x ^ 2 ∂P) * ∫ x, g x ^ 2 ∂P := by
  have hff := hf.integrable_sq
  have hgg := hg.integrable_sq
  have hfg : Integrable (fun x => f x * g x) P := hf.integrable_mul hg
  have hq : ∀ t : ℝ, 0 ≤ (∫ x, g x ^ 2 ∂P) * (t * t) + 2 * (∫ x, f x * g x ∂P) * t +
      ∫ x, f x ^ 2 ∂P := by
    intro t
    have h0 : 0 ≤ ∫ x, (f x + t * g x) ^ 2 ∂P := integral_nonneg fun x => sq_nonneg _
    have e : ∀ x, (f x + t * g x) ^ 2 = f x ^ 2 + (2 * t) * (f x * g x) + (t * t) * g x ^ 2 :=
      fun x => by ring
    simp_rw [e] at h0
    have j1 : Integrable (fun x => (2 * t) * (f x * g x)) P := hfg.const_mul _
    have j2 : Integrable (fun x => (t * t) * g x ^ 2) P := hgg.const_mul _
    have j3 : Integrable (fun x => f x ^ 2 + (2 * t) * (f x * g x)) P := hff.add j1
    rw [integral_add j3 j2, integral_add hff j1, integral_const_mul, integral_const_mul] at h0
    linarith
  have hd := discrim_le_zero hq
  rw [discrim] at hd
  nlinarith [hd]

omit [IsProbabilityMeasure P] in
theorem abs_integral_mul_le {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    |∫ x, f x * g x ∂P| ≤ Real.sqrt (∫ x, f x ^ 2 ∂P) * Real.sqrt (∫ x, g x ^ 2 ∂P) := by
  rw [← Real.sqrt_mul (integral_nonneg fun x => sq_nonneg _)]
  exact Real.abs_le_sqrt (sq_integral_mul_le hf hg)

/-- Equal characteristic functions give equal second moments. -/
theorem sq_eq_of_char {Y Y' : Ω → ℝ} (hY : Measurable Y) (hY' : Measurable Y')
    (h : ∀ t : ℝ, ∫ ω, Complex.exp (Complex.I * ((t * Y ω : ℝ) : ℂ)) ∂P =
      ∫ ω, Complex.exp (Complex.I * ((t * Y' ω : ℝ) : ℂ)) ∂P) :
    ∫ ω, Y ω ^ 2 ∂P = ∫ ω, Y' ω ^ 2 ∂P := by
  have : IsProbabilityMeasure (P.map Y) := ⟨by rw [Measure.map_apply hY .univ]; simp⟩
  have : IsProbabilityMeasure (P.map Y') := ⟨by rw [Measure.map_apply hY' .univ]; simp⟩
  have e : P.map Y = P.map Y' := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    have k : ∀ {Z : Ω → ℝ}, Measurable Z → charFun (P.map Z) t =
        ∫ ω, Complex.exp (Complex.I * ((t * Z ω : ℝ) : ℂ)) ∂P := fun {Z} hZ => by
      rw [charFun_apply_real, integral_map hZ.aemeasurable (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only; congr 1; push_cast; ring
    rw [k hY, k hY', h t]
  have k2 : ∀ {Z : Ω → ℝ}, Measurable Z → ∫ ω, Z ω ^ 2 ∂P = ∫ x, x ^ 2 ∂(P.map Z) :=
    fun hZ => by rw [integral_map hZ.aemeasurable (by fun_prop)]
  rw [k2 hY, k2 hY', e]

theorem germ_eq {h : Ω → DistOn upperHalfPlaneOpens} {B : Ω → Set ℂ}
    (hh : IsZeroBoundaryGFF upperHalfPlaneOpens h P) (hB : Measurable[_, hittingSigma] B)
    (hBc : ∀ ω, B ω ⊆ H ∧ IsOpen (H \ B ω)) (hl : IsLocalSet B h P) (h𝒢 : 𝒢 ≤ mΩ)
    (hB𝒢 : Measurable[𝒢, hittingSigma] B) {M g : Ω → DistOn upperHalfPlaneOpens}
    (hM : Measurable[𝒢] M) (hMh : ∀ᵐ ω ∂P, IsHarmonicDistOn (M ω) (H \ B ω))
    (hc : IsCondZeroBoundaryGFF P 𝒢 (fun ω => H \ B ω) fun ω => h ω - M ω)
    (hg : IsLocalSetMean B h P g) (ψ : TestOn upperHalfPlaneOpens) :
    ∀ᵐ ω ∂P, g ω ψ = M ω ψ := by
  have hhm := hh.measurable
  have hgle : germSigma B h ≤ mΩ := germSigma_le hB hhm
  have hopen : ∀ᵐ ω ∂P, IsOpen (H \ B ω) ∧ H \ B ω ⊆ H :=
    Eventually.of_forall fun ω => ⟨(hBc ω).2, sdiff_subset⟩
  have hX2 : ∀ φ, MemLp (fun ω => h ω φ) 2 P := fun φ =>
    (hh.process.gaussian.hasGaussianLaw_eval φ).memLp_two
  have hXi : ∀ φ, Integrable (fun ω => h ω φ) P := fun φ => (hX2 φ).integrable one_le_two
  have hMe : ∀ φ, (fun ω => M ω φ) =ᵐ[P] P[fun ω => h ω φ | 𝒢] := fun φ =>
    Sec5.Aux61OldB.ae_eq_condExp_of_isCondZeroBoundaryGFF h𝒢 hopen hhm hM hc φ (hXi φ)
  have hge : (fun ω => g ω ψ) =ᵐ[P] P[fun ω => h ω ψ | germSigma B h] :=
    Sec5.Aux61OldB.ae_eq_condExp_of_isCondZeroBoundaryGFF hgle hopen hhm hg.1 hg.2.2 ψ (hXi ψ)
  have hMm : ∀ φ, Measurable fun ω => M ω φ := fun φ =>
    (measurable_distOn_apply φ).comp (hM.mono h𝒢 le_rfl)
  have hgm : Measurable fun ω => g ω ψ := (measurable_distOn_apply ψ).comp (hg.1.mono hgle le_rfl)
  have hM2 : ∀ φ, MemLp (fun ω => M ω φ) 2 P := fun φ =>
    ((hX2 φ).condExp one_le_two).ae_eq (hMe φ).symm
  have hg2 : MemLp (fun ω => g ω ψ) 2 P :=
    ((hX2 ψ).condExp one_le_two).ae_eq hge.symm
  -- pairing with functions of the record
  have pair : ∀ {𝒦 : MeasurableSpace Ω} (h𝒦 : 𝒦 ≤ mΩ) (φ : TestOn upperHalfPlaneOpens)
      {N W : Ω → ℝ}, (N =ᵐ[P] P[fun ω => h ω φ | 𝒦]) → Measurable[𝒦] W → MemLp W 2 P →
      ∫ ω, W ω * h ω φ ∂P = ∫ ω, W ω * N ω ∂P := by
    intro 𝒦 h𝒦 φ N W hN hW hW2
    have hi : Integrable (fun ω => W ω * h ω φ) P := hW2.integrable_mul (hX2 φ)
    have := condExp_mul_of_stronglyMeasurable_left (m := 𝒦) hW.stronglyMeasurable hi (hXi φ)
    rw [← integral_condExp h𝒦]
    refine integral_congr_ae ?_
    filter_upwards [this, hN] with ω h1 h2
    rw [h2]; exact h1
  -- equal second moments
  have hsq : ∫ ω, g ω ψ ^ 2 ∂P = ∫ ω, M ω ψ ^ 2 ∂P := by
    have hres : ∫ ω, (h ω ψ - g ω ψ) ^ 2 ∂P = ∫ ω, (h ω ψ - M ω ψ) ^ 2 ∂P := by
      have hhψ : Measurable fun ω => h ω ψ := (measurable_distOn_apply ψ).comp hhm
      refine sq_eq_of_char (hhψ.sub hgm) (hhψ.sub (hMm ψ)) fun t => ?_
      have c1 := condCharFun_of_isCondZeroBoundaryGFF hg.2.2 hopen ψ
        (Eventually.of_forall fun ω => rfl) t
      have c2 := condCharFun_of_isCondZeroBoundaryGFF hc hopen ψ
        (Eventually.of_forall fun ω => rfl) t
      rw [← integral_condExp hgle, integral_congr_ae c1, ← integral_congr_ae c2,
        integral_condExp h𝒢]
    have ex : ∀ {𝒦 : MeasurableSpace Ω} (h𝒦 : 𝒦 ≤ mΩ) {N : Ω → ℝ},
        (N =ᵐ[P] P[fun ω => h ω ψ | 𝒦]) → Measurable[𝒦] N → MemLp N 2 P →
        ∫ ω, (h ω ψ - N ω) ^ 2 ∂P = ∫ ω, h ω ψ ^ 2 ∂P - ∫ ω, N ω ^ 2 ∂P := by
      intro 𝒦 h𝒦 N hN hNm hN2
      have p := pair h𝒦 ψ hN hNm hN2
      have i1 := (hX2 ψ).integrable_sq
      have i2 := hN2.integrable_sq
      have i3 : Integrable (fun ω => N ω * h ω ψ) P := hN2.integrable_mul (hX2 ψ)
      have e : ∀ ω, (h ω ψ - N ω) ^ 2 = h ω ψ ^ 2 - 2 * (N ω * h ω ψ) + N ω ^ 2 := fun ω => by ring
      have e2 : ∫ ω, N ω * N ω ∂P = ∫ ω, N ω ^ 2 ∂P := by simp only [pow_two]
      simp_rw [e]
      have i4 : Integrable (fun ω => h ω ψ ^ 2 - 2 * (N ω * h ω ψ)) P := i1.sub (i3.const_mul 2)
      rw [integral_add i4 i2, integral_sub i1 (i3.const_mul 2),
        integral_const_mul, p, e2]
      ring
    have e1 := ex hgle hge ((measurable_distOn_apply ψ).comp hg.1) hg2
    have e2 := ex h𝒢 (hMe ψ) ((measurable_distOn_apply ψ).comp hM) (hM2 ψ)
    linarith
  -- the mixed moment
  obtain ⟨N, g', hN, hNlim, hg'm, hg'e⟩ := exists_germVersion hh hB
    ((IsLocalSet.isMarkedAvoidanceLocal hhm hB hl).isAvoidanceLocal hB hhm)
    (Eventually.of_forall hBc)
  have hNg : N ψ =ᵐ[P] fun ω => g ω ψ := (hN ψ).2.1.trans hge.symm
  have hzero : ∀ j, ∫ ω, (h ω ψ - coverProj j B h ω ψ) * M ω ψ ∂P = 0 := by
    intro j
    classical
    set F : Finset (ℕ × ℂ) → Set Ω := fun T => {ω | removedIdx j (B ω) = T} with hF
    have hF𝒢 : ∀ T, MeasurableSet[𝒢] (F T) := fun T => hB𝒢 (measurableSet_removedIdx_eq j T)
    have hterm : ∀ T, Integrable (fun ω => (F T).indicator (fun ω => M ω ψ) ω *
        coverMarkov.{u} T (h ω) ψ) P ∧ ∫ ω, (F T).indicator (fun ω => M ω ψ) ω *
        coverMarkov.{u} T (h ω) ψ ∂P = 0 := by
      intro T
      have hd := isMarkovDecomposition_coverMarkov hh T
      have hU : markovOpen T ≤ upperHalfPlaneOpens := markovOpen_subset_H T
      obtain ⟨f, -, hf⟩ := exists_tendsto_integral_sq_of_isMarkovDecomposition hU hd ψ
      have hW2 : MemLp ((F T).indicator fun ω => M ω ψ) 2 P := (hM2 ψ).indicator (h𝒢 _ (hF𝒢 T))
      have hWm : Measurable[𝒢] ((F T).indicator fun ω => M ω ψ) :=
        ((measurable_distOn_apply ψ).comp hM).indicator (hF𝒢 T)
      have hGm : Measurable fun ω => coverMarkov.{u} T (h ω) ψ :=
        (measurable_distOn_apply ψ).comp ((measurable_coverMarkov T).comp hhm)
      have hdiff : ∀ n, MemLp (fun ω => coverMarkov.{u} T (h ω) ψ - h ω (lapTest (markovOpen T) (f n)))
          2 P := fun n => by
        have := memLp_markov_sub_lapTest hU hd ψ (f n)
        exact this
      have hG2 : MemLp (fun ω => coverMarkov.{u} T (h ω) ψ) 2 P := by
        have := (hdiff 0).add (hX2 (lapTest (markovOpen T) (f 0)))
        refine this.ae_eq (Eventually.of_forall fun ω => ?_)
        simp
      refine ⟨hW2.integrable_mul hG2, ?_⟩
      have hz : ∀ n, ∫ ω, (F T).indicator (fun ω => M ω ψ) ω *
          h ω (lapTest (markovOpen T) (f n)) ∂P = 0 := fun n => by
        rw [pair h𝒢 _ (hMe _) hWm hW2]
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hMh] with ω hω
        by_cases hT : ω ∈ F T
        · have hsub : (markovOpen T : Set ℂ) ⊆ H \ B ω := by
            intro x hx
            refine ⟨hx.2, fun hxB => ?_⟩
            have hT' : removedIdx j (B ω) = T := hT
            obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx.1
            rw [← hT'] at hi
            exact (mem_removedIdx.1 hi).2.le_bot
              ⟨coverBall_subset_thickening (coverRad_pos j) i hxi, hxB⟩
          rw [IsHarmonicDistOn.apply_lapTest_eq_zero (hBc ω).2 hω hU hsub (f n), mul_zero]; rfl
        · rw [indicator_of_notMem hT, zero_mul]; rfl
      have hle : ∀ n, |∫ ω, (F T).indicator (fun ω => M ω ψ) ω * coverMarkov.{u} T (h ω) ψ ∂P| ≤
          Real.sqrt (∫ ω, ((F T).indicator (fun ω => M ω ψ) ω) ^ 2 ∂P) *
          Real.sqrt (∫ ω, (coverMarkov.{u} T (h ω) ψ - h ω (lapTest (markovOpen T) (f n))) ^ 2 ∂P) := by
        intro n
        have e : ∫ ω, (F T).indicator (fun ω => M ω ψ) ω * coverMarkov.{u} T (h ω) ψ ∂P =
            ∫ ω, (F T).indicator (fun ω => M ω ψ) ω *
              (coverMarkov.{u} T (h ω) ψ - h ω (lapTest (markovOpen T) (f n))) ∂P := by
          simp only [mul_sub]
          have j1 : Integrable (fun ω => (F T).indicator (fun ω => M ω ψ) ω *
            coverMarkov.{u} T (h ω) ψ) P := hW2.integrable_mul hG2
          have j2 : Integrable (fun ω => (F T).indicator (fun ω => M ω ψ) ω *
            h ω (lapTest (markovOpen T) (f n))) P := hW2.integrable_mul (hX2 _)
          rw [integral_sub j1 j2, hz n, sub_zero]
        rw [e]
        exact abs_integral_mul_le hW2 (hdiff n)
      have hlim := (((Real.continuous_sqrt.tendsto _).comp hf).const_mul
        (Real.sqrt (∫ ω, ((F T).indicator (fun ω => M ω ψ) ω) ^ 2 ∂P)))
      rw [Real.sqrt_zero, mul_zero] at hlim
      exact abs_nonpos_iff.1 (ge_of_tendsto' hlim hle)
    have hsum : ∀ ω, (h ω ψ - coverProj j B h ω ψ) * M ω ψ =
        ∑ T ∈ (coverIdx j).powerset, (F T).indicator (fun ω => M ω ψ) ω *
          coverMarkov.{u} T (h ω) ψ := by
      intro ω
      rw [Finset.sum_eq_single_of_mem (removedIdx j (B ω))
        (Finset.mem_powerset.2 (removedIdx_subset j _))]
      · rw [indicator_of_mem (show ω ∈ F (removedIdx j (B ω)) from rfl)]
        simp only [coverProj, markovCompl]
        rw [show (h ω - coverMarkov.{u} (removedIdx j (B ω)) (h ω)) ψ =
          h ω ψ - coverMarkov.{u} (removedIdx j (B ω)) (h ω) ψ from rfl]
        ring
      · intro T _ hT
        rw [indicator_of_notMem (show ω ∉ F T from fun h => hT h.symm), zero_mul]
    simp_rw [hsum]
    rw [integral_finsetSum _ fun T _ => (hterm T).1]
    exact Finset.sum_eq_zero fun T _ => (hterm T).2
  have hQ2 : ∀ j, MemLp (fun ω => coverProj j B h ω ψ) 2 P := fun j =>
    ((hX2 ψ).condExp (m := coverSigma j B h) one_le_two).ae_eq (coverProj_ae_eq_condExp hh hB
      ((IsLocalSet.isMarkedAvoidanceLocal hhm hB hl).isAvoidanceLocal hB hhm) j ψ).symm
  have hgcov : ∫ ω, g ω ψ * M ω ψ ∂P = ∫ ω, M ω ψ ^ 2 ∂P := by
    have hcp : ∀ j, MemLp (fun ω => coverProj j B h ω ψ - g ω ψ) 2 P := fun j =>
      (hQ2 j).sub hg2
    have e1 : ∀ j, ∫ ω, (coverProj j B h ω ψ - g ω ψ) * M ω ψ ∂P =
        ∫ ω, M ω ψ ^ 2 ∂P - ∫ ω, g ω ψ * M ω ψ ∂P := by
      intro j
      have p := pair h𝒢 ψ (hMe ψ) ((measurable_distOn_apply ψ).comp hM) (hM2 ψ)
      have i1 : Integrable (fun ω => M ω ψ * h ω ψ) P := (hM2 ψ).integrable_mul (hX2 ψ)
      have i2 : Integrable (fun ω => g ω ψ * M ω ψ) P := hg2.integrable_mul (hM2 ψ)
      have i3 : Integrable (fun ω => (h ω ψ - coverProj j B h ω ψ) * M ω ψ) P :=
        ((hX2 ψ).sub (hQ2 j)).integrable_mul (hM2 ψ)
      have i4 : Integrable (fun ω => M ω ψ * h ω ψ -
        (h ω ψ - coverProj j B h ω ψ) * M ω ψ) P := i1.sub i3
      have e : ∀ ω, (coverProj j B h ω ψ - g ω ψ) * M ω ψ = M ω ψ * h ω ψ -
        (h ω ψ - coverProj j B h ω ψ) * M ω ψ - g ω ψ * M ω ψ := fun ω => by ring
      simp_rw [e]
      have p' : ∫ ω, M ω ψ * h ω ψ ∂P = ∫ ω, M ω ψ * M ω ψ ∂P := p
      rw [integral_sub i4 i2, integral_sub i1 i3, hzero j, p']
      simp only [pow_two, sub_zero]
    have hle : ∀ j, |∫ ω, M ω ψ ^ 2 ∂P - ∫ ω, g ω ψ * M ω ψ ∂P| ≤
        Real.sqrt (∫ ω, (coverProj j B h ω ψ - N ψ ω) ^ 2 ∂P) *
        Real.sqrt (∫ ω, M ω ψ ^ 2 ∂P) := fun j => by
      rw [← e1 j]
      refine (abs_integral_mul_le (hcp j) (hM2 ψ)).trans_eq ?_
      congr 2
      refine integral_congr_ae ?_
      filter_upwards [hNg] with ω h1
      rw [h1]
    have hlim := ((Real.continuous_sqrt.tendsto _).comp (hNlim ψ)).mul_const
        (Real.sqrt (∫ ω, M ω ψ ^ 2 ∂P))
    rw [Real.sqrt_zero, zero_mul] at hlim
    linarith [abs_nonpos_iff.1 (ge_of_tendsto' hlim hle)]
  have hz : ∫ ω, (g ω ψ - M ω ψ) ^ 2 ∂P = 0 := by
    have i1 := hg2.integrable_sq
    have i2 := (hM2 ψ).integrable_sq
    have i3 : Integrable (fun ω => g ω ψ * M ω ψ) P := hg2.integrable_mul (hM2 ψ)
    have i4 : Integrable (fun ω => g ω ψ ^ 2 - 2 * (g ω ψ * M ω ψ)) P := i1.sub (i3.const_mul 2)
    have e : ∀ ω, (g ω ψ - M ω ψ) ^ 2 = g ω ψ ^ 2 - 2 * (g ω ψ * M ω ψ) + M ω ψ ^ 2 :=
      fun ω => by ring
    simp_rw [e]
    rw [integral_add i4 i2, integral_sub i1 (i3.const_mul 2), integral_const_mul, hgcov, hsq]
    ring
  have := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg _)
    (hg2.sub (hM2 ψ)).integrable_sq).1 hz
  filter_upwards [this] with ω h1
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h1)

end CriticalFK.P25
