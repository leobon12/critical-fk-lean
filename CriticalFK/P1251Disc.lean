import CriticalFK.P25Mean
import IGBlueprint.Lib.N80_5FinJnDsk1
import IGBlueprint.Lib.N79_2LocalZero

/-! P1251: the Dirichlet problem on a disc with continuous data, the maximum principle on the
common part of two chart discs, and one circle with a small mean. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric Complex Real MeasureTheory
open scoped ENNReal
namespace CriticalFK.P1251
open InnerProductSpace P25.Disc

/-- A harmonic function on a disc with given continuous boundary values. -/
theorem dirichlet {r : ℝ} (hr : 0 < r) {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 r))
    (h0 : ∀ z ∈ sphere (0 : ℂ) r, 0 ≤ g z) :
    ∃ h : ℂ → ℝ, HarmonicOnNhd h (ball 0 r) ∧ ContinuousOn h (closedBall 0 r) ∧
      (∀ z ∈ sphere (0 : ℂ) r, h z = g z) ∧ h 0 = circleAverage g 0 r ∧
      ∀ z ∈ closedBall (0 : ℂ) r, 0 ≤ h z := by
  have hcs : ∀ θ : ℝ, circleMap 0 r θ ∈ sphere (0 : ℂ) r := circleMap_mem_sphere 0 hr.le
  have hGc : Continuous fun θ : ℝ => g (circleMap 0 r θ) :=
    hg.comp_continuous (continuous_circleMap 0 r) hcs
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn hg
  obtain ⟨h₁, a1, -, a3⟩ := IGBlueprint.Root80_5.exists_disk_poisson
    (fun θ => g (circleMap 0 r θ)) hGc.measurable
    (fun θ => by simp only [periodic_circleMap 0 r θ]) (C := C) fun s => hC _ (hcs s)
  set k : ℂ → ℂ := fun x => (r : ℂ)⁻¹ * x with hk
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hkn : ∀ x, ‖k x‖ = r⁻¹ * ‖x‖ := fun x => by simp [hk, abs_of_pos hr]
  have hkm : MapsTo k (ball 0 r) (ball 0 1) := fun x hx => by
    rw [mem_ball_zero_iff] at hx ⊢
    rw [hkn, inv_mul_lt_iff₀ hr]; simpa using hx
  set h₂ : ℂ → ℝ := fun x => h₁ (k x) with hh₂
  have b1 : HarmonicOnNhd h₂ (ball 0 r) :=
    LQGMetric.harmonicOnNhd_comp_holo isOpen_ball isOpen_ball a1
      (by simp only [hk]; fun_prop) hkm
  have b3 : ∀ z ∈ sphere (0 : ℂ) r, Tendsto h₂ (𝓝[ball 0 r] z) (𝓝 (g z)) := by
    intro z hz
    have hz' : ‖z‖ = r := by simpa using hz
    have e1 : circleMap 0 r z.arg = z := by
      rw [circleMap, zero_add, ← hz', Complex.norm_mul_exp_arg_mul_I]
    have e2 : k z = cexp (z.arg * I) := by
      simp only [hk]
      conv_lhs => rw [← e1, circleMap, zero_add]
      rw [← mul_assoc, inv_mul_cancel₀ hrc, one_mul]
    have h3 := a3 z.arg hGc.continuousAt
    rw [e1, ← e2] at h3
    refine h3.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((show Continuous k by simp only [hk]; fun_prop).tendsto z).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy using hkm hy
  have hcl : closure (ball (0 : ℂ) r) = closedBall 0 r := closure_ball 0 hr.ne'
  set h := extendFrom (ball (0 : ℂ) r) h₂ with hh
  have c1 : ∀ x ∈ ball (0 : ℂ) r, h x = h₂ x := extendFrom_extends fun x hx =>
    (b1 x hx).1.continuousAt.continuousWithinAt
  have c2 : ∀ z ∈ sphere (0 : ℂ) r, h z = g z := fun z hz =>
    extendFrom_eq (hcl ▸ sphere_subset_closedBall hz) (b3 z hz)
  have c3 : ContinuousOn h (closedBall 0 r) := by
    refine continuousOn_extendFrom hcl.ge fun x hx => ?_
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
    · exact ⟨_, (b1 x (by simpa using h)).1.continuousAt.continuousWithinAt⟩
    · exact ⟨_, b3 x (by simpa using h)⟩
  have c4 : HarmonicOnNhd h (ball 0 r) := fun x hx =>
    (harmonicAt_congr_nhds (by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy using c1 y hy)).2 (b1 x hx)
  refine ⟨h, c4, c3, c2, ?_, ?_⟩
  · have : HarmonicContOnCl h (ball 0 |r|) := by
      rw [abs_of_pos hr]; exact ⟨c4, hcl ▸ c3⟩
    rw [← this.circleAverage_eq]
    exact circleAverage_congr_sphere fun z hz => c2 z (by rwa [abs_of_pos hr] at hz)
  · intro z hz
    rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with h' | h'
    swap
    · have : z ∈ sphere (0 : ℂ) r := by simpa using h'
      rw [c2 z this]; exact h0 z this
    have := IGBlueprint.Lib.N79_2.harmonic_nonpos (f := fun x => -h x) (U := ball (0 : ℂ) r) isOpen_ball
      (convex_ball 0 r).isPreconnected isBounded_ball
      (fun e => by
        have : (r : ℂ) ∈ ball (0 : ℂ) r := e ▸ mem_univ _
        simp [abs_of_pos hr] at this)
      (fun x hx => (c4 x hx).neg) (fun ζ hζ hζU ε hε => by
        rw [hcl] at hζ
        have hs : ζ ∈ sphere (0 : ℂ) r := by
          simp only [mem_closedBall, mem_ball, mem_sphere, not_lt] at *; exact le_antisymm hζ hζU
        have h4 : Tendsto (fun x => -h x) (𝓝[ball 0 r] ζ) (𝓝 (-h ζ)) :=
          ((c3 ζ hζ).mono ball_subset_closedBall).neg
        have h5 : -h ζ < ε := by rw [c2 ζ hs]; linarith [h0 ζ hs]
        exact h4.eventually (gt_mem_nhds h5)) z (by simpa using h')
    linarith

/-- **Maximum principle for two charts**: `u - b` is bounded at the common centre by the two circle
means. -/
theorem max_two {O : Set ℂ} (hO : IsOpen O) (hOb : Bornology.IsBounded O) {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u O) {F₁ F₂ : ℂ → ℂ} (d₁ : DifferentiableOn ℂ F₁ O)
    (d₂ : DifferentiableOn ℂ F₂ O) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂) {g₁ g₂ : ℂ → ℝ}
    (c₁ : ContinuousOn g₁ (sphere 0 r₁)) (c₂ : ContinuousOn g₂ (sphere 0 r₂))
    (n₁ : ∀ x, 0 ≤ g₁ x) (n₂ : ∀ x, 0 ≤ g₂ x) {b : ℝ}
    (hK : IsCompact {y | y ∈ O ∧ ‖F₁ y‖ ≤ r₁ ∧ ‖F₂ y‖ ≤ r₂})
    (b₁ : ∀ y ∈ O, ‖F₁ y‖ = r₁ → u y - b ≤ g₁ (F₁ y))
    (b₂ : ∀ y ∈ O, ‖F₂ y‖ = r₂ → u y - b ≤ g₂ (F₂ y)) {z : ℂ} (hz : z ∈ O)
    (z₁ : F₁ z = 0) (z₂ : F₂ z = 0) :
    u z ≤ b + circleAverage g₁ 0 r₁ + circleAverage g₂ 0 r₂ := by
  obtain ⟨H₁, i1, i2, i3, i4, i5⟩ := dirichlet h₁ c₁ fun x _ => n₁ x
  obtain ⟨H₂, j1, j2, j3, j4, j5⟩ := dirichlet h₂ c₂ fun x _ => n₂ x
  set K := {y | y ∈ O ∧ ‖F₁ y‖ ≤ r₁ ∧ ‖F₂ y‖ ≤ r₂} with hKd
  set U : Set ℂ := (O ∩ F₁ ⁻¹' ball 0 r₁) ∩ (O ∩ F₂ ⁻¹' ball 0 r₂) with hU
  have hUo : IsOpen U := (d₁.continuousOn.isOpen_inter_preimage hO isOpen_ball).inter
    (d₂.continuousOn.isOpen_inter_preimage hO isOpen_ball)
  have hzU : z ∈ U := ⟨⟨hz, by simp [z₁, h₁]⟩, hz, by simp [z₂, h₂]⟩
  set V := connectedComponentIn U z with hV
  have hVU : V ⊆ U := connectedComponentIn_subset _ _
  have hUK : U ⊆ K := fun y hy => ⟨hy.1.1, (by simpa using hy.1.2 : ‖F₁ y‖ < r₁).le,
    (by simpa using hy.2.2 : ‖F₂ y‖ < r₂).le⟩
  set f : ℂ → ℝ := fun y => u y - b - H₁ (F₁ y) - H₂ (F₂ y) with hf
  have hKO : K ⊆ O := fun y hy => hy.1
  have hfc : ContinuousOn f K := by
    refine ((ContinuousOn.sub (fun y hy => (hu y hy.1).1.continuousAt.continuousWithinAt)
      continuousOn_const).sub (i2.comp (d₁.continuousOn.mono hKO) fun y hy => ?_)).sub
        (j2.comp (d₂.continuousOn.mono hKO) fun y hy => ?_)
    · simpa using hy.2.1
    · simpa using hy.2.2
  have k1 : HarmonicOnNhd (fun y => H₁ (F₁ y)) U :=
    LQGMetric.harmonicOnNhd_comp_holo isOpen_ball hUo i1 (d₁.mono fun y hy => hy.1.1)
      fun y hy => hy.1.2
  have k2 : HarmonicOnNhd (fun y => H₂ (F₂ y)) U :=
    LQGMetric.harmonicOnNhd_comp_holo isOpen_ball hUo j1 (d₂.mono fun y hy => hy.1.1)
      fun y hy => hy.2.2
  have hfh : HarmonicOnNhd f V := fun y hy =>
    (((hu y (hVU hy).1.1).sub (harmonicAt_const b)).sub (k1 y (hVU hy))).sub (k2 y (hVU hy))
  have key := IGBlueprint.Lib.N79_2.harmonic_nonpos (hUo.connectedComponentIn)
    (isPreconnected_connectedComponentIn (F := U) (x := z))
    (hOb.subset (hVU.trans (hUK.trans hKO)))
    (fun e => by
      have h3 : Bornology.IsBounded (univ : Set ℂ) :=
        hOb.subset (e ▸ (hVU.trans (hUK.trans hKO)))
      exact NormedSpace.unbounded_univ ℝ ℂ h3) hfh
    (fun ζ hζ hζV ε hε => by
      have hζK : ζ ∈ K := (hK.isClosed.closure_subset_iff.2 (hVU.trans hUK)) hζ
      have hζU : ζ ∉ U := fun h => hζV (by
        have h1 : connectedComponentIn U ζ ∈ 𝓝 ζ :=
          hUo.connectedComponentIn.mem_nhds (mem_connectedComponentIn h)
        obtain ⟨y, hy1, hy2⟩ := mem_closure_iff_nhds.1 hζ _ h1
        rw [connectedComponentIn_eq hy2, ← connectedComponentIn_eq hy1]
        exact mem_connectedComponentIn h)
      have hle : f ζ ≤ 0 := by
        obtain ⟨q1, q2, q3⟩ := hζK
        have p1 := i5 (F₁ ζ) (by simpa using q2)
        have p2 := j5 (F₂ ζ) (by simpa using q3)
        rcases q2.lt_or_eq with q | q
        · rcases q3.lt_or_eq with q' | q'
          · exact absurd ⟨⟨q1, by simpa using q⟩, q1, by simpa using q'⟩ hζU
          · have := b₂ ζ q1 q'
            rw [← j3 _ (by simpa using q')] at this
            simp only [hf]; linarith
        · have := b₁ ζ q1 q
          rw [← i3 _ (by simpa using q)] at this
          simp only [hf]; linarith
      exact ((hfc ζ hζK).mono (hVU.trans hUK)).eventually (gt_mem_nhds (hle.trans_lt hε)))
    z (mem_connectedComponentIn hzU)
  simp only [hf, z₁, z₂, i4, j4] at key
  linarith

/-- A lower bound of the circle means gives a lower bound of the weighted integral. -/
theorem annulus_ge {a ρ : ℝ} (hρ : ρ ≤ 1) {g : ℂ → ℝ}
    (hg : ContinuousOn g {x | a < ‖x‖ ∧ ‖x‖ < 1}) (h0 : ∀ x, 0 ≤ g x) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ s, a < s → s < 1 → m ≤ circleAverage g 0 s) :
    ENNReal.ofReal m * mass {x | a < ‖x‖ ∧ ‖x‖ < ρ} ≤
      ∫⁻ x in {x : ℂ | a < ‖x‖ ∧ ‖x‖ < ρ}, ENNReal.ofReal (wt ‖x‖) * ENNReal.ofReal (g x) := by
  classical
  set A : Set ℂ := {x | a < ‖x‖ ∧ ‖x‖ < ρ} with hA
  have hAo : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)
  have hwm : Measurable fun x : ℂ => ENNReal.ofReal (wt ‖x‖) := by unfold wt; fun_prop
  have key : ∀ q : ℂ → ℝ, ContinuousOn q {x | a < ‖x‖ ∧ ‖x‖ < 1} →
      ∫⁻ x in A, ENNReal.ofReal (wt ‖x‖) * ENNReal.ofReal (q x) =
        ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s * ∫⁻ θ in Ioo (-π) π,
          A.indicator (fun x => ENNReal.ofReal (wt ‖x‖) * ENNReal.ofReal (q x))
            (circleMap 0 s θ) := by
    intro q hq
    have hFm : Measurable (A.indicator fun x => ENNReal.ofReal (wt ‖x‖) * ENNReal.ofReal (q x)) := by
      have e : (A.indicator fun x => ENNReal.ofReal (wt ‖x‖) * ENNReal.ofReal (q x)) =
          fun x => ENNReal.ofReal (wt ‖x‖) * A.piecewise (fun x => ENNReal.ofReal (q x)) 0 x := by
        funext x
        by_cases hx : x ∈ A <;> simp [hx]
      rw [e]
      exact hwm.mul ((ENNReal.continuous_ofReal.comp_continuousOn
        (hq.mono fun x hx => ⟨hx.1, hx.2.trans_le hρ⟩)).measurable_piecewise
        continuousOn_const hAo.measurableSet)
    rw [← lintegral_indicator hAo.measurableSet, lintegral_polar hFm]
  have hL : ENNReal.ofReal m * mass A =
      ∫⁻ x in A, ENNReal.ofReal (wt ‖x‖) * ENNReal.ofReal m := by
    rw [lintegral_mul_const _ hwm, mul_comm]; rfl
  rw [hL, key (fun _ => m) continuousOn_const, key g hg]
  refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
  have hs0 : (0 : ℝ) < s := hs
  gcongr ENNReal.ofReal s * ?_
  have hn : ∀ θ, ‖circleMap 0 s θ‖ = s := fun θ => by simp [abs_of_pos hs0]
  by_cases hsA : a < s ∧ s < ρ
  swap
  · have hout : ∀ θ, circleMap 0 s θ ∉ A := fun θ h => hsA (by simpa only [hA, mem_ofPred_eq, hn] using h)
    simp only [indicator_of_notMem (hout _), le_refl]
  have hin : ∀ θ, circleMap 0 s θ ∈ A := fun θ => by
    simpa only [hA, mem_ofPred_eq, hn] using hsA
  simp only [indicator_of_mem (hin _), hn]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr ENNReal.ofReal (wt s) * ?_
  have hcm : Continuous fun θ => g (circleMap 0 s θ) :=
    hg.comp_continuous (continuous_circleMap 0 s) fun θ => ⟨(hin θ).1, (hin θ).2.trans_le hρ⟩
  have hπ : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
  have hI : ∀ q : ℝ → ℝ, Continuous q → (∀ θ, 0 ≤ q θ) →
      ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (q θ) = ENNReal.ofReal (∫ θ in (-π)..π, q θ) := by
    intro q hq hq0
    rw [intervalIntegral.integral_of_le hπ, ofReal_integral_eq_lintegral_ofReal]
    · exact setLIntegral_congr Ioo_ae_eq_Ioc
    · exact (hq.integrableOn_Icc (a := -π) (b := π)).mono_set Ioc_subset_Icc_self
    · exact Eventually.of_forall hq0
  rw [hI _ hcm fun θ => h0 _, hI _ continuous_const fun _ => hm0]
  apply ENNReal.ofReal_le_ofReal
  have hav := hm s hsA.1 (hsA.2.trans_le hρ)
  rw [circleAverage_eq_integral_add (-π)] at hav
  have h1 := intervalIntegral.integral_comp_add_right
    (a := 0) (b := 2 * π) (fun θ => g (circleMap 0 s θ)) (-π)
  rw [show (0 : ℝ) + -π = -π by ring, show 2 * π + -π = π by ring] at h1
  rw [h1, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ (by positivity)] at hav
  rw [intervalIntegral.integral_const, smul_eq_mul]
  linarith

/-- The weighted area near the circle dominates: a small weighted integral along a sequence of
radii gives a circle with a small mean. -/
theorem circle_small {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {g : ℂ → ℝ}
    (hg : ContinuousOn g {x | a < ‖x‖ ∧ ‖x‖ < 1}) (h0 : ∀ x, 0 ≤ g x) {ε : ℝ} (hε : 0 < ε)
    {ρ : ℕ → ℝ} (h1 : ∀ j, ρ j < 1) (hl : Tendsto ρ atTop (𝓝 1))
    (hs : ∃ᶠ j in atTop, ∫⁻ x in {x : ℂ | a < ‖x‖ ∧ ‖x‖ < ρ j},
      ENNReal.ofReal (wt ‖x‖) * ENNReal.ofReal (g x) ≤ ENNReal.ofReal ε * mass (ball 0 (ρ j))) :
    ∃ s, a < s ∧ s < 1 ∧ circleAverage g 0 s ≤ 2 * ε := by
  by_contra hcon
  push Not at hcon
  obtain ⟨a', ha', ha'1⟩ := exists_between ha1
  have hM := mass_lt_top ha'1
  obtain ⟨R, hR, hR2⟩ := exists_mass_ge (3 * mass (ball 0 a'))
    (ENNReal.mul_ne_top (by simp) hM.ne)
  obtain ⟨j, hj, hj2⟩ := (hs.and_eventually (hl.eventually (lt_mem_nhds hR))).exists
  have h2 := hR2 _ hj2
  have h3 := (annulus_ge (h1 j).le hg h0 (by positivity) fun s q1 q2 => (hcon s q1 q2).le).trans hj
  have hfin := mass_lt_top (h1 j)
  have h4 : mass (ball (0 : ℂ) (ρ j)) ≤ mass (ball 0 a') + mass {x : ℂ | a < ‖x‖ ∧ ‖x‖ < ρ j} := by
    refine (mass_mono (t := ball 0 a' ∪ {x : ℂ | a < ‖x‖ ∧ ‖x‖ < ρ j}) fun x hx => ?_).trans
      (lintegral_union_le _ _ _)
    by_cases h : a < ‖x‖
    · exact Or.inr ⟨h, by simpa using hx⟩
    · exact Or.inl (by simpa using (not_lt.1 h).trans_lt ha')
  have h5 : 0 < mass (ball (0 : ℂ) a') := pos_iff_ne_zero.2 (P25.mass_pos (ha.trans ha') ha'1)
  have hB' : mass {x : ℂ | a < ‖x‖ ∧ ‖x‖ < ρ j} ≠ ⊤ :=
    ((mass_mono fun x hx => by simpa using hx.2).trans_lt hfin).ne
  generalize mass (ball (0 : ℂ) (ρ j)) = N at *
  generalize mass (ball (0 : ℂ) a') = A at *
  generalize mass {x : ℂ | a < ‖x‖ ∧ ‖x‖ < ρ j} = B at *
  lift N to NNReal using hfin.ne
  lift A to NNReal using hM.ne
  lift B to NNReal using hB'
  have e2 : ENNReal.ofReal (2 * ε) = ENNReal.ofReal ε * 2 := by
    rw [mul_comm, ENNReal.ofReal_mul hε.le]; simp
  rw [e2, mul_assoc, ENNReal.mul_le_mul_iff_right (by simpa using hε) ENNReal.ofReal_ne_top] at h3
  norm_cast at h2 h3 h4 h5
  have k2 : (3 : ℝ) * A ≤ N := by exact_mod_cast h2
  have k3 : (2 : ℝ) * B ≤ N := by exact_mod_cast h3
  have k4 : (N : ℝ) ≤ A + B := by exact_mod_cast h4
  have k5 : (0 : ℝ) < A := by exact_mod_cast h5
  linarith

end CriticalFK.P1251
