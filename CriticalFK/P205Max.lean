import CriticalFK.S10DefsTraces
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.Poisson
import IGBlueprint.Lib.N80_5FinJnDsk1

/-! P205: a maximum principle on an open set of any shape, and the Poisson integral of
continuous data on the circle as a positive linear operation. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric InnerProductSpace IGBlueprint
namespace CriticalFK.P205

/-- **Maximum principle.** The set may be unbounded and disconnected; "nonpositive at the
boundary" says that each set `{e ≤ f}`, `e > 0`, lies in a compact part of the set. -/
theorem harmonic_le_zero {O : Set ℂ} (hO : IsOpen O) {f : ℂ → ℝ} (hf : HarmonicOnNhd f O)
    (hb : ∀ e > 0, ∃ K, IsCompact K ∧ K ⊆ O ∧ ∀ z ∈ O, e ≤ f z → z ∈ K) :
    ∀ z ∈ O, f z ≤ 0 := by
  intro z₀ hz₀
  by_contra hpos
  push Not at hpos
  obtain ⟨K, hK, hKO, hKf⟩ := hb _ hpos
  have hfc : ContinuousOn f O := fun z hz => (hf z hz).1.continuousAt.continuousWithinAt
  obtain ⟨m, hmK, hm⟩ := hK.exists_isMaxOn ⟨z₀, hKf z₀ hz₀ le_rfl⟩ (hfc.mono hKO)
  have h0m : f z₀ ≤ f m := hm (hKf z₀ hz₀ le_rfl)
  have hmax : ∀ z ∈ O, f z ≤ f m := fun z hz => by
    rcases le_total (f z₀) (f z) with h | h
    · exact hm (hKf z hz h)
    · exact h.trans h0m
  set S := {z | z ∈ O ∧ f z = f m} with hS
  have hSK : S ⊆ K := fun z hz => hKf z hz.1 (hz.2 ▸ h0m)
  have hSc : IsClosed S := by
    have : S = K ∩ f ⁻¹' {f m} := by
      ext z
      exact ⟨fun h => ⟨hSK h, h.2⟩, fun h => ⟨hKO h.1, h.2⟩⟩
    rw [this]
    exact (hfc.mono hKO).preimage_isClosed_of_isClosed hK.isClosed isClosed_singleton
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.1 hO z hz.1
    obtain ⟨F, hF, hFf⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (hf.mono hrO)
    have h1 : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ (fun w => Complex.exp (F w)) w := by
      filter_upwards [ball_mem_nhds z hr] with w hw
      exact (hF w hw).differentiableAt.cexp
    have hre : ∀ w ∈ ball z r, (F w).re = f w := fun w hw => hFf hw
    have h2 : IsLocalMax (norm ∘ fun w => Complex.exp (F w)) z := by
      filter_upwards [ball_mem_nhds z hr] with w hw
      simp only [Function.comp_apply, Complex.norm_exp]
      rw [hre w hw, hre z (mem_ball_self hr), hz.2]
      exact Real.exp_le_exp.2 (hmax w (hrO hw))
    filter_upwards [Complex.eventually_eq_of_isLocalMax_norm h1 h2, ball_mem_nhds z hr] with w h3 hw
    refine ⟨hrO hw, ?_⟩
    have h4 := congrArg norm h3
    simp only [Complex.norm_exp] at h4
    rw [hre w hw, hre z (mem_ball_self hr), hz.2] at h4
    exact Real.exp_injective h4
  have hSu : S = univ := IsClopen.eq_univ ⟨hSc, hSo⟩ ⟨m, hKO hmK, rfl⟩
  exact noncompact_univ ℂ (hK.of_isClosed_subset isClosed_univ (hSu ▸ hSK))

/-- The maximum principle on a bounded open set, with an upper limit at the boundary. -/
theorem harmonic_le_zero_of_frontier {O : Set ℂ} (hO : IsOpen O) (hb : Bornology.IsBounded O)
    {f : ℂ → ℝ} (hf : HarmonicOnNhd f O)
    (h0 : ∀ ζ ∈ closure O, ζ ∉ O → ∀ e > 0, ∀ᶠ w in 𝓝[O] ζ, f w < e) : ∀ z ∈ O, f z ≤ 0 := by
  refine harmonic_le_zero hO hf fun e he => ⟨{w | w ∈ O ∧ e ≤ f w}, ?_, fun w hw => hw.1,
    fun w hw h => ⟨hw, h⟩⟩
  have hsub : {w | w ∈ O ∧ e ≤ f w} ⊆ closure O := fun w hw => subset_closure hw.1
  refine hb.isCompact_closure.of_isClosed_subset (isClosed_of_closure_subset fun w hw => ?_) hsub
  have hwc : w ∈ closure O := closure_minimal hsub isClosed_closure hw
  have hne : (𝓝[{w | w ∈ O ∧ e ≤ f w}] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hw
  have hin : ∀ᶠ x in 𝓝[{w | w ∈ O ∧ e ≤ f w}] w, e ≤ f x := by
    filter_upwards [self_mem_nhdsWithin] with x hx using hx.2
  by_cases hwO : w ∈ O
  · exact ⟨hwO, ge_of_tendsto ((hf w hwO).1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hin⟩
  · obtain ⟨x, h1, h2⟩ := (hin.and ((h0 w hwc hwO e he).filter_mono
      (nhdsWithin_mono _ fun x hx => hx.1))).exists
    exact absurd h2 (not_lt.2 h1)

/-- Continuous data on the circle. -/
def Data (G : ℂ → ℝ) : Prop := ContinuousOn G (sphere 0 1)

theorem Data.add {G K : ℂ → ℝ} (hG : Data G) (hK : Data K) : Data fun w => G w + K w :=
  ContinuousOn.add hG hK

theorem Data.mul (c : ℝ) {G : ℂ → ℝ} (hG : Data G) : Data fun w => c * G w :=
  ContinuousOn.mul continuousOn_const hG

theorem data_const (c : ℝ) : Data fun _ => c := continuousOn_const

/-- The Poisson integral. -/
def pois (G : ℂ → ℝ) (z : ℂ) : ℝ := Real.circleAverage (poissonKernel 0 z • G) 0 1

theorem harmonicContOnCl_eq {h G : ℂ → ℝ} (hh : HarmonicContOnCl h (ball 0 1))
    (hG : EqOn h G (sphere 0 1)) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : h z = pois G z := by
  rw [← hh.circleAverage_poissonKernel_smul hz]
  refine Real.circleAverage_congr_sphere fun w hw => ?_
  rw [abs_one] at hw
  simp [hG hw]

/-- The Poisson integral of continuous data solves the Dirichlet problem. -/
theorem exists_harmonicContOnCl {G : ℂ → ℝ} (hG : Data G) :
    ∃ h, HarmonicContOnCl h (ball 0 1) ∧ EqOn h G (sphere 0 1) := by
  classical
  have hcis : Continuous fun s : ℝ => Complex.exp (s * Complex.I) := by fun_prop
  have hs : ∀ s : ℝ, Complex.exp (s * Complex.I) ∈ sphere (0:ℂ) 1 := fun s => by
    simp [Complex.norm_exp_ofReal_mul_I]
  set g : ℝ → ℝ := fun s => G (Complex.exp (s * Complex.I)) with hg
  have hgc : Continuous g := hG.comp_continuous hcis hs
  obtain ⟨C, hC⟩ := (isCompact_sphere (0:ℂ) 1).exists_bound_of_continuousOn hG
  have hper : Function.Periodic g (2 * Real.pi) := fun s => by
    simp only [hg]
    congr 1
    push_cast
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨h, hh, -, hb⟩ := Root80_5.exists_disk_poisson g hgc.measurable hper
    (fun s => by simpa using hC _ (hs s))
  refine ⟨fun z => if z ∈ ball (0:ℂ) 1 then h z else G z, ⟨?_, ?_⟩, ?_⟩
  · intro z hz
    refine (harmonicAt_congr_nhds ?_).1 (hh z hz)
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact (ite_eq_left hw).symm
  · have hcl : closure (ball (0:ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
    rw [hcl]
    intro z hz
    by_cases hzb : z ∈ ball (0:ℂ) 1
    · refine ContinuousAt.continuousWithinAt ?_
      refine ((hh z hzb).1.continuousAt).congr ?_
      filter_upwards [isOpen_ball.mem_nhds hzb] with w hw
      exact (ite_eq_left hw).symm
    · have hzs : z ∈ sphere (0:ℂ) 1 := by
        rw [mem_sphere]
        exact le_antisymm hz (not_lt.1 hzb)
      have hz1 : ‖z‖ = 1 := by simpa using hzs
      have he : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
        have := Complex.norm_mul_exp_arg_mul_I z
        rwa [hz1, Complex.ofReal_one, one_mul] at this
      have h1 := hb z.arg hgc.continuousAt
      simp only [hg, he] at h1
      have hun : closedBall (0:ℂ) 1 = ball 0 1 ∪ sphere 0 1 := ball_union_sphere.symm
      rw [ContinuousWithinAt, hun, nhdsWithin_union]
      simp only [ite_eq_right hzb]
      refine Tendsto.sup ?_ ?_
      · refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        exact (ite_eq_left hw).symm
      · refine (hG z hzs).tendsto.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        have : w ∉ ball (0:ℂ) 1 := fun h => by
          rw [mem_sphere] at hw; rw [mem_ball, hw] at h; exact lt_irrefl _ h
        exact (ite_eq_right this).symm
  · intro w hw
    have : w ∉ ball (0:ℂ) 1 := fun h => by
      rw [mem_sphere] at hw; rw [mem_ball, hw] at h; exact lt_irrefl _ h
    exact ite_eq_right this

theorem pois_harmonic {G : ℂ → ℝ} (hG : Data G) : HarmonicOnNhd (pois G) (ball 0 1) := by
  obtain ⟨h, h1, h2⟩ := exists_harmonicContOnCl hG
  intro z hz
  refine (harmonicAt_congr_nhds ?_).1 (h1.1 z hz)
  filter_upwards [isOpen_ball.mem_nhds hz] with w hw
  exact harmonicContOnCl_eq h1 h2 hw

theorem pois_tendsto {G : ℂ → ℝ} (hG : Data G) {ζ : ℂ} (hζ : ζ ∈ sphere (0:ℂ) 1) :
    Tendsto (pois G) (𝓝[ball 0 1] ζ) (𝓝 (G ζ)) := by
  obtain ⟨h, h1, h2⟩ := exists_harmonicContOnCl hG
  have hcl : closure (ball (0:ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have h3 := (h1.2 ζ (hcl ▸ sphere_subset_closedBall hζ)).mono_left (nhdsWithin_mono _ subset_closure)
  rw [h2 hζ] at h3
  refine h3.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact harmonicContOnCl_eq h1 h2 hw

theorem kernel_integrable {G : ℂ → ℝ} (hG : Data G) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    CircleIntegrable (poissonKernel 0 z • G) 0 1 := by
  refine ContinuousOn.circleIntegrable zero_le_one ?_
  refine ContinuousOn.smul ?_ hG
  have h1 : ContinuousOn (fun w => (Complex.re (herglotzRieszKernel 0 z w))) (sphere 0 1) := by
    refine Complex.continuous_re.comp_continuousOn ?_
    have := continuousOn_herglotzRieszKernel_sphere (c := (0:ℂ)) (R := 1) (w := z)
      (by rw [abs_one]; intro h; rw [mem_sphere] at h; rw [mem_ball, h] at hz; exact lt_irrefl _ hz)
    simpa using this
  refine h1.congr fun w hw => ?_
  exact congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := (0:ℂ)) (w := z)) w

theorem pois_add {G K : ℂ → ℝ} (hG : Data G) (hK : Data K) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    pois (fun w => G w + K w) z = pois G z + pois K z := by
  unfold pois
  rw [← Real.circleAverage_add (kernel_integrable hG hz) (kernel_integrable hK hz)]
  congr 1
  ext w
  simp [mul_add]

theorem pois_smul (c : ℝ) (G : ℂ → ℝ) (z : ℂ) : pois (fun w => c * G w) z = c * pois G z := by
  unfold pois
  rw [← smul_eq_mul, ← Real.circleAverage_smul]
  congr 1
  ext w
  simp only [Pi.smul_apply', Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  ring

theorem pois_const (c : ℝ) {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : pois (fun _ => c) z = c :=
  (harmonicContOnCl_eq (h := fun _ => c) ⟨fun _ _ => harmonicAt_const c, continuousOn_const⟩
    (fun _ _ => rfl) hz).symm

theorem pois_congr {G K : ℂ → ℝ} (h : EqOn G K (sphere 0 1)) (z : ℂ) : pois G z = pois K z :=
  Real.circleAverage_congr_sphere fun w hw => by
    rw [abs_one] at hw
    simp [h hw]

theorem pois_nonneg {G : ℂ → ℝ} (hG : Data G) (h0 : ∀ w ∈ sphere (0:ℂ) 1, 0 ≤ G w) {z : ℂ}
    (hz : z ∈ ball (0:ℂ) 1) : 0 ≤ pois G z := by
  have hcl : closure (ball (0:ℂ) 1) = closedBall 0 1 := closure_ball _ one_ne_zero
  have := harmonic_le_zero_of_frontier (O := ball (0:ℂ) 1) isOpen_ball isBounded_ball
    (f := fun w => -pois G w) (fun w hw => (pois_harmonic hG w hw).neg) (fun ζ hζ hζ' e he => ?_) z hz
  · linarith
  have hws : ζ ∈ sphere (0:ℂ) 1 := by
    rw [hcl] at hζ
    rw [mem_sphere]; exact le_antisymm hζ (not_lt.1 hζ')
  have h1 := h0 ζ hws
  exact (pois_tendsto hG hws).neg.eventually_lt_const (by linarith)

theorem pois_mono {G K : ℂ → ℝ} (hG : Data G) (hK : Data K) (h0 : ∀ w ∈ sphere (0:ℂ) 1, G w ≤ K w)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : pois G z ≤ pois K z := by
  have h1 := pois_nonneg (G := fun w => K w + (-1) * G w) (hK.add (hG.mul (-1)))
    (fun w hw => by have := h0 w hw; linarith) hz
  rw [pois_add hK (hG.mul (-1)) hz, pois_smul] at h1
  linarith

theorem pois_bound {G : ℂ → ℝ} (hG : Data G) {C : ℝ} (h0 : ∀ w ∈ sphere (0:ℂ) 1, |G w| ≤ C)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : |pois G z| ≤ C := by
  rw [abs_le]
  have h1 := pois_mono (K := fun _ => C) hG continuousOn_const (fun w hw => (abs_le.1 (h0 w hw)).2) hz
  have h2 := pois_mono (G := fun _ => -C) continuousOn_const hG (fun w hw => (abs_le.1 (h0 w hw)).1) hz
  rw [pois_const _ hz] at h1 h2
  exact ⟨h2, h1⟩

end CriticalFK.P205
