import CriticalFK.P434Density
import CriticalFK.P434Drift

/-! P434, part 3 (`S41.Q9_curve`): the far-mark Girsanov comparison (`IGBlueprint.Lib.N8_2FarSetup.farSetup`, whose proof is followed), with ONE
probability space, one reference sample `X` and one Brownian motion for ALL marks `x` and all radii `R`, and with densities which are Lipschitz
in `1/|x|` in the mean. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace CriticalFK.P434

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N8_2FarSetup InteractingSLE InteractingSLE.Sec2 InteractingSLE.Girsanov MartChar
  MartChar.RealFlow IGBlueprint.Lib.StageLaw IGBlueprint.Lib.N61_1 IGBlueprint.Lib.N6_1

variable {q : ℝ}

/-- The time horizon for the radius `R`. -/
def horizon (R : ℝ) : ℝ≥0 := (R ^ 2 / 2 + 2).toNNReal

theorem coe_horizon (R : ℝ) : (horizon R : ℝ) = R ^ 2 / 2 + 2 := Real.coe_toNNReal _ (by positivity)

/-- The constant of the densities for the radius `R`. -/
def farC (q R : ℝ) : ℝ := √(horizon R) * ((√q)⁻¹ * 6)

theorem farC_nonneg (q R : ℝ) : 0 ≤ farC q R := by unfold farC; positivity

theorem sqrt_energy (q R : ℝ) {u : ℝ} (hu : 0 ≤ u) : √(horizon R * ((√q)⁻¹ * (6 * u)) ^ 2) = farC q R * u := by
  rw [Real.sqrt_mul (NNReal.coe_nonneg _), Real.sqrt_sq (by positivity), farC]; ring

/-- **All far marks on one space.** -/
theorem far_all (hq : 0 < q) {w : Word} (hw : w.ready) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (X : Ω → Stage) (Z : ℝ → ℝ → Ω → ℝ),
      Measurable X ∧ P.map X = stageLaw q w ∧ (∀ᵐ ω ∂P, N8_2AgreeMeas.Cont (X ω)) ∧ (∀ R x, Measurable (Z R x)) ∧
      (∀ R x, x < 0 → ∫⁻ ω, ENNReal.ofReal |Z R x ω - 1| ∂P ≤ ENNReal.ofReal (farC q R * (-x)⁻¹)) ∧
      (∀ R x y, x < 0 → y < 0 → ∫⁻ ω, ENNReal.ofReal |Z R x ω - Z R y ω| ∂P ≤ ENNReal.ofReal (farC q R * |(-x)⁻¹ - (-y)⁻¹|)) ∧
      ∀ R x, 0 < R → x ≤ -(14 * R + 2) → (N8_2Up.farLeft w x (-1)).ready →
        ∃ Y : Ω → Stage, Measurable Y ∧ (weight P (Z R x)).map Y = stageLaw q (N8_2Up.farLeft w x (-1)) ∧
          ∀ᵐ ω ∂(weight P (Z R x)), N8_2AgreeMeas.Cont (Y ω) ∧ N8_2Up.AgreeWithin w R (X ω) (Y ω) := by
  have hwo : w.ordered := hw.1
  have hwr := hw.2
  obtain ⟨Ω, mΩ, P, hP, 𝓕0, W0, VL0, VR0, B0, ζ0, hE0⟩ :=
    exists_isIntegratedSLEEvolution hq w.xL w.xR w.ρL w.ρR hwo
  obtain ⟨𝓖, h𝓖, W, VL, VR, B, ζ, hE, -, -, -, hBc, -⟩ :=
    Assembly3.exists_good_modification hwr hE0
  obtain ⟨hEv, hfrz⟩ := evolves_driveOf hq hE
  set X := driveOf w W VL VR ζ with hXdef
  set 𝓗 := usualAugmentation 𝓖 P with h𝓗
  have hXm : Measurable X := measurable_driveOf hE.2.1 hE.2.2.1 hE.2.2.2.1
  have hXc : ∀ ω, Continuous (X ω).W := fun ω => (continuous_driveOf ω).1
  have hXV : ∀ ω, ∀ s i, Continuous ((X ω).V s i) := fun ω => (continuous_driveOf ω).2
  obtain ⟨η, hηm, hηc, hgen⟩ := traceStep hq hwo Ω mΩ P 𝓗 X B hXm hEv hfrz
  have hXa : AdaptedBefore 𝓗 (fun ω => (X ω).life) (fun t ω => (X ω).W t) := hEv.2.2.1
  have hBP : IsFilteredPreBrownian B 𝓗 P := isFilteredPreBrownian_of_isFilteredBrownianReal hEv.2.1
  have hneg : ∀ {x : ℝ}, x < 0 → 0 < -x / 2 := fun h => by linarith
  have hpr := fun (R x : ℝ) (hx : x < 0) => far_props (P := P) (q := q) (w := w) hXa hXc (horizon R) (hneg hx) x
  have hen := fun (R x : ℝ) (hx : x < 0) => ae_of_all P fun ω => fun t => quadInt_far_le (w := w) hq hXc (horizon R) hx t ω
  have hzero : IsStronglyProgressive 𝓗 (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) := fun _ => stronglyMeasurable_const
  have hzr : IsRiemannRegular P (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) := ae_of_all _ fun _ => ae_of_all _ fun _ => continuousWithinAt_const
  have hz0 : ∀ t ω, |(fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) t ω| ≤ 0 := fun _ _ => by simp
  have hq0 : ∀ (t : ℝ≥0) (ω : Ω), quadInt (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) t ω = 0 := fun t ω => by simp [quadInt]
  have hone : ∀ᵐ ω ∂P, tailDensity P 𝓗 B (fun _ _ => 0) ω = 1 := by
    have hd : ∀ n : ℕ, ∀ᵐ ω ∂P, densAt P 𝓗 B (fun _ _ => 0) n ω = 1 := fun n => by
      filter_upwards [WangWu.Remote.stochIntegral_const_mul_ae_eq hBP hzero.stronglyAdapted hz0 hzr 0 n] with ω h
      simp only [mul_zero, zero_mul] at h
      unfold densAt doleansDensity
      rw [h, hq0]; simp
    filter_upwards [ae_tendsto_densAt (B := B) hzero hz0 hzr (K := 0) (ae_of_all _ fun ω t => (hq0 t ω).le), ae_all_iff.2 hd] with ω h1 h2
    refine tendsto_nhds_unique h1 ?_
    simp only [h2]; exact tendsto_const_nhds
  refine ⟨Ω, mΩ, P, hP, fun ω => { toDrive := X ω, η := η ω },
    fun R x => tailDensity P 𝓗 B (farDrift q w X (horizon R) (-x / 2) x), measurable_stageMk hXm hηm hηc,
    N8_2FarTilt.map_eq_stageLaw hq hwo hXm hEv hfrz hηm hηc hgen, ae_of_all _ fun ω => ⟨hηc ω, hXc ω, hXV ω⟩,
    fun R x => measurable_tailDensity, fun R x hx => ?_, fun R x y hx hy => ?_, ?_⟩
  · obtain ⟨p1, p2, p3⟩ := hpr R x hx
    have h := lintegral_abs_tail_sub_le (B := B) p1 hzero p3 hz0 p2 hzr
      (K := horizon R * ((√q)⁻¹ * (6 * (-x)⁻¹)) ^ 2) (hen R x hx) (ae_of_all _ fun ω t => by rw [hq0]; positivity)
      (g := horizon R * ((√q)⁻¹ * (6 * (-x)⁻¹)) ^ 2) (ae_of_all _ fun ω t => by
        simp only [sub_zero]; exact quadInt_far_le (w := w) hq hXc (horizon R) hx t ω)
    rw [sqrt_energy q R (inv_nonneg.2 (by linarith))] at h
    refine le_trans (le_of_eq (lintegral_congr_ae ?_)) h
    filter_upwards [hone] with ω h1
    rw [h1]
  · obtain ⟨p1, p2, p3⟩ := hpr R x hx
    obtain ⟨r1, r2, r3⟩ := hpr R y hy
    have h := lintegral_abs_tail_sub_le (B := B) p1 r1 p3 r3 p2 r2
      (K := max (horizon R * ((√q)⁻¹ * (6 * (-x)⁻¹)) ^ 2) (horizon R * ((√q)⁻¹ * (6 * (-y)⁻¹)) ^ 2))
      ((hen R x hx).mono fun ω h t => (h t).trans (le_max_left _ _)) ((hen R y hy).mono fun ω h t => (h t).trans (le_max_right _ _))
      (ae_of_all _ fun ω t => quadInt_far_sub_le (w := w) hq hXc (horizon R) hx hy t ω)
    rwa [sqrt_energy q R (abs_nonneg _)] at h
  intro R x hR hxR0 hv
  have hx0' : x < 0 := by linarith
  have hx0 : x ≤ 0 := hx0'.le
  set d := -x / 2 with hddef
  have hd : 1 ≤ d := by rw [hddef]; linarith
  have hd0 : 0 < d := by linarith
  have hxR : x + d + 1 ≤ -(7 * R) := by rw [hddef]; linarith
  set v := N8_2Up.farLeft w x (-1) with hvdef
  have hvo : v.ordered := hv.1
  have hvr := hv.2
  obtain ⟨hθp, hθr, hθb⟩ := hpr R x hx0'
  have hθi : ∀ ω (t : ℝ), IntervalIntegrable (fun u : ℝ => farDrift q w X (horizon R) d x u.toNNReal ω ^ 2) volume 0 t := fun ω t =>
    intervalIntegrable_of_bdd ((measurable_time_of_progressive hθp ω).pow_const 2) (C := ((√q)⁻¹ / d) ^ 2) (fun u => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hθb _ ω) 2) _ _
  have hZB : IsFilteredBrownianReal 𝓗 (girsanovProcess B (farDrift q w X (horizon R) d x))
      (weight P (tailDensity P 𝓗 B (farDrift q w X (horizon R) d x))) :=
    (isFilteredBrownianReal_girsanovTail hEv.2.1 hθp hθb hθr (hen R x hx0')).2
  set θ := farDrift q w X (horizon R) d x with hθdef
  set Q := weight P (tailDensity P 𝓗 B θ) with hQdef
  have hQ : IsProbabilityMeasure Q :=
    hZB.1.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hQP : Q ≪ P := withDensity_absolutelyContinuous _ _
  -- the good event
  obtain ⟨G, hGm, hG0, hGg⟩ := LocalExt.exists_goodEvent hEv.2 hq
  have hG𝓗 : MeasurableSet[𝓗 0] G := by
    have := Ito.measurableSet_usualAugmentation_of_null (𝓕 := 𝓖) hGm.compl hG0 0
    simpa using this.compl
  have hGae : ∀ᵐ ω ∂P, ω ∈ G := ae_iff.2 hG0
  -- the radius: a seed radius of both words, with `r/4 ≤ 7R`
  set r := min (min (LocalExt.seedRadius w.xL w.xR) (LocalExt.seedRadius v.xL v.xR)) (28 * R)
    with hrdef
  have hr0 : 0 < r :=
    lt_min (lt_min (LocalExt.seedRadius_pos _ _) (LocalExt.seedRadius_pos _ _)) (by linarith)
  have hrw : LocalExt.IsSeedRadius w.xL w.xR r :=
    isSeedRadius_mono (LocalExt.isSeedRadius_seedRadius _ _) hr0
      ((min_le_left _ _).trans (min_le_left _ _))
  have hrv : LocalExt.IsSeedRadius v.xL v.xR r :=
    isSeedRadius_mono (LocalExt.isSeedRadius_seedRadius _ _) hr0
      ((min_le_left _ _).trans (min_le_right _ _))
  have hr7 : r / 4 ≤ 7 * R := by
    have := min_le_right (min (LocalExt.seedRadius w.xL w.xR) (LocalExt.seedRadius v.xL v.xR))
      (28 * R)
    linarith
  -- the stop: the local stop of `w`, capped at `1`
  set Ts : Ω → ℝ≥0 := fun ω =>
    (LocalExt.localStop r G (Drive.life ∘ X) (fun t ω => (X ω).W t) ω).untop
      LocalExt.localStop_ne_top with hTsdef
  have hTs' : ∀ ω, (Ts ω : WithTop ℝ≥0) =
      LocalExt.localStop r G (Drive.life ∘ X) (fun t ω => (X ω).W t) ω := fun ω =>
    WithTop.coe_untop _ _
  set Tn : Ω → ℝ≥0 := fun ω => min (Ts ω) 1 with hTndef
  have hTst : IsStoppingTime 𝓗 fun ω => (Tn ω : WithTop ℝ≥0) := by
    have h1 : IsStoppingTime 𝓗 fun ω => (Ts ω : WithTop ℝ≥0) := by
      simp only [hTs']
      exact LocalExt.isStoppingTime_localStop hEv.2.2.1 hEv.2.2.2.1 hEv.2.2.2.2.1 hG𝓗 hGg r
    have e : (fun ω => (Tn ω : WithTop ℝ≥0)) =
        fun ω => min (Ts ω : WithTop ℝ≥0) ((1 : ℝ≥0) : WithTop ℝ≥0) :=
      funext fun ω => WithTop.coe_min _ _
    rw [e]
    exact h1.min_const 1
  have hT0 : ∀ ω, 0 < Tn ω := fun ω => by
    have := LocalExt.localStop_pos hGg hwr hrw.1 ω
    rw [← hTs'] at this
    exact lt_min (by exact_mod_cast this) one_pos
  have hT1 : ∀ ω, Tn ω ≤ 1 := fun ω => min_le_right _ _
  have hTl : ∀ ω ∈ G, (Tn ω : ℝ≥0∞) < (X ω).life := fun ω hω => by
    have := LocalExt.localStop_lt hGg hwo hrw hwr hω
    rw [← hTs'] at this
    have h2 : (Ts ω : ℝ≥0∞) < (X ω).life := this
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 (min_le_left _ _)) h2
  have hTs : ∀ ω ∈ G, (Tn ω : WithTop ℝ≥0) ≤ LocalExt.localStopPath r (X ω).life (X ω).W :=
    fun ω hω => by
      refine (WithTop.coe_le_coe.2 (min_le_left (Ts ω) 1)).trans ?_
      rw [hTs', LocalExt.localStop_of_mem hω]; rfl
  -- before the stop the driver stays right of `-(r/4)`
  have hlow : ∀ ω ∈ G, (X ω).W 0 = 0 → ∀ s ∈ Icc (0 : ℝ) (Tn ω),
      -(r / 4) ≤ (X ω).realDriver s := by
    intro ω hω hW0 s hs
    have hsT : s.toNNReal ≤ Tn ω := Real.toNNReal_le_iff_le_coe.2 hs.2
    have h := LocalExt.abs_le_of_le_localStopPath (hXc ω).continuousOn hW0 hr0.le
      ((WithTop.coe_le_coe.2 hsT).trans (hTs ω hω))
      (lt_of_le_of_lt (by exact_mod_cast hsT) (hTl ω hω))
    exact (abs_le.1 h).1
  -- the good samples of `w`
  have hgoodP : ∀ᵐ ω ∂P, Stage.generated ⟨X ω, η ω⟩ ∧ (X ω).W 0 = 0 ∧
      IsIntegratedSLEPath q w.xL w.xR w.ρL w.ρR (X ω).W ((X ω).left w) ((X ω).right w) (B · ω)
        (X ω).life ∧
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → forceDefect (fun t : ℝ≥0 => (X ω).realDriver t)
        (fun t : ℝ≥0 => rightImg (X ω).realDriver 0 t) t = 0) ∧
      ∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → forceDefect (fun t : ℝ≥0 => -(X ω).realDriver t)
        (fun t : ℝ≥0 => rightImg (fun s => -(X ω).realDriver s) 0 t) t = 0 := by
    filter_upwards [hgen, hEv.2.2.2.2.2, ae_seedR hq hwo hEv.2, ae_seedL hq hwo hEv.2]
      with ω hg hp hsR hsL
    have hgc : Continuous (X ω).realDriver :=
      continuous_realDriver (a := ⟨X ω, η ω⟩) (hXc ω)
    exact ⟨hg, hp.1, hp, hsR _ hgc (fun t _ => realDriver_coe _ t),
      hsL _ hgc (fun t _ => realDriver_coe _ t)⟩
  -- the Girsanov process is `btil` while the driver stays right of `x + d`
  have hbt : ∀ ω, (X ω).W 0 = 0 →
      (∀ t : ℝ≥0, (t : ℝ≥0∞) < (X ω).life → forceDefect (fun t : ℝ≥0 => -(X ω).realDriver t)
        (fun t : ℝ≥0 => rightImg (fun s => -(X ω).realDriver s) 0 t) t = 0) →
      ∀ s : ℝ≥0, (s : ℝ≥0∞) < (X ω).life →
      (∀ u ∈ Icc (0 : ℝ) s, x + d ≤ (X ω).realDriver u) → (s : ℝ) ≤ R ^ 2 / 2 + 2 →
      girsanovProcess B θ s ω = btil q w v (X ω).realDriver (B · ω) s := by
    intro ω hW0 hsL s hs hfar hsm
    have hgc : Continuous (X ω).realDriver := continuous_realDriver (a := ⟨X ω, η ω⟩) (hXc ω)
    show B s ω + drift θ s ω = B s ω + _
    rw [hθdef, drift_far_eq hq hXc hd0 (by rw [← NNReal.coe_le_coe, coe_horizon]; exact hsm) hs fun u hu => ?_]
    have h1 := hfar u ⟨hu.1.le, hu.2⟩
    have hus : u.toNNReal ≤ s := Real.toNNReal_le_iff_le_coe.2 hu.2
    have h3 := N8_2FarPath.limg_le_start hgc (realDriver_zero (a := ⟨X ω, η ω⟩) hW0) hx0
      (T := u.toNNReal) fun u' hu' => hsL u' (lt_of_le_of_lt (by exact_mod_cast hu'.trans hus) hs)
    rw [Real.coe_toNNReal u hu.1.le] at h3
    show d ≤ (X ω).realDriver u - limg (X ω).realDriver x u
    linarith
  -- one sample up to the stop
  have hsample : ∀ᵐ ω ∂P,
      IsSLEPathUpTo q v.xL v.xR v.ρL v.ρR (fun t => Win X Tn G t ω)
        (fun i t => VLin v X Tn G i t ω) (fun j t => VRin v X Tn G j t ω)
        (fun t => girsanovProcess B θ t ω) (Tn ω) ∧
      Assembly2.GoodWord v.ρL v.ρR (Assembly2.contWord (Win X Tn G) (VLin v X Tn G)
        (VRin v X Tn G) Tn ω) := by
    filter_upwards [hgoodP, hGae] with ω ⟨hg, hW0, hp, hsR, hsL⟩ hω
    obtain ⟨-, hpv, hgw⟩ := N8_2FarAgree.sample_far (a := ⟨X ω, η ω⟩) hq hvo hvr hx0
      (by linarith) hrv (hXc ω) hW0 hp hsR hsL (hT0 ω) (hTl ω hω) (hTs ω hω)
      fun t ht => hbt ω hW0 hsL t (lt_trans (by exact_mod_cast ht) (hTl ω hω))
        (fun u hu => by
          have := hlow ω hω hW0 u ⟨hu.1, hu.2.trans (by exact_mod_cast ht.le)⟩
          linarith)
        (by
          have : (t : ℝ) ≤ 1 := by exact_mod_cast ht.le.trans (hT1 ω)
          nlinarith [sq_nonneg R])
    have eW : (fun t => Win X Tn G t ω) = fun t => (X ω).W (min t (Tn ω)) :=
      funext fun t => by simp only [Win, hω, ↓reduceIte]
    have eL : (fun i t => VLin v X Tn G i t ω) =
        fun i t => imgL v (X ω).realDriver i (min t (Tn ω)) :=
      funext fun i => funext fun t => by simp only [VLin, hω, ↓reduceIte]
    have eR : (fun j t => VRin v X Tn G j t ω) =
        fun j t => imgR v (X ω).realDriver j (min t (Tn ω)) :=
      funext fun j => funext fun t => by simp only [VRin, hω, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · rw [eW, eL, eR]; exact hpv
    · have ec : Assembly2.contWord (Win X Tn G) (VLin v X Tn G) (VRin v X Tn G) Tn ω =
          ((fun i => imgL v (X ω).realDriver i (Tn ω) - (X ω).W (Tn ω)),
            (fun j => imgR v (X ω).realDriver j (Tn ω) - (X ω).W (Tn ω))) := by
        simp only [Assembly2.contWord, Win, VLin, VRin, hω, ↓reduceIte, min_self]
      rw [ec]; exact hgw
  have hGT : ∀ ω ∈ G, (Tn ω : ℝ≥0∞) < (X ω).life := hTl
  -- the evolution of `v` under `Q`
  have hBtc : ∀ ω, Continuous (girsanovProcess B θ · ω) := fun ω =>
    (hBc ω).add (continuous_drift hθp hθi ω)
  have hEvv := Assembly3.isIntegratedSLEEvolution_contClosed (P := Q) (𝓕 := 𝓗)
    (xL := v.xL) (xR := v.xR) (ρL := v.ρL) (ρR := v.ρR) hq hZB hBtc
    (measurable_Win hXa hXc hTst hG𝓗 hGT) (fun i => measurable_VLin hXa hXc hTst hG𝓗 hGT i)
    (fun j => measurable_VRin hXa hXc hTst hG𝓗 hGT j) (continuous_Win hXc)
    (fun i => continuous_VLin hXc i) (fun j => continuous_VRin hXc j)
    (hQP.ae_le (hsample.mono fun ω hω => hω.1)) hTst hT0
    (hQP.ae_le (hsample.mono fun ω hω => hω.2))
  obtain ⟨hEvV, hfrzV⟩ := evolves_driveOf hq hEvv
  have hXvm := measurable_driveOf hEvv.2.1 hEvv.2.2.1 hEvv.2.2.2.1
  obtain ⟨ηv, hηvm, hηvc, hgenv⟩ := traceStep hq hvo Ω mΩ Q _ _ _ hXvm hEvV hfrzV
  refine ⟨_, measurable_stageMk hXvm hηvm hηvc,
    N8_2FarTilt.map_eq_stageLaw hq hvo hXvm hEvV hfrzV hηvm hηvc hgenv, ?_⟩
  filter_upwards [hQP.ae_le hgoodP, hQP.ae_le hGae, hgenv, hEvV.2.2.2.2.2, ae_driveOf_eq hq hEvv]
    with ω hgP hω hg' hp' hag
  obtain ⟨hg, hW0, hp, hsR, hsL⟩ := hgP
  set Xv := driveOf v _ _ _ _ with hXvdef
  have hXvC : Continuous (Xv ω).W ∧ ∀ s i, Continuous ((Xv ω).V s i) := by
    rw [hXvdef]
    exact continuous_driveOf ω
  refine ⟨⟨hηvc ω, hXvC.1, hXvC.2⟩, ?_⟩
  refine N8_2FarAgree.agreeWithin_far (a := ⟨X ω, η ω⟩) (b := ⟨Xv ω, ηv ω⟩) (B := (B · ω))
    (B' := (girsanovProcess B θ · ω)) (T := Tn ω) (Tmax := R ^ 2 / 2 + 2) hq hvdef hvo hvr hx0
    hd0 hR hxR hg (hXc ω) hW0 (hηc ω) (hXV ω) hp hsR hsL hg'
    hXvC.1 hp'.1 (hηvc ω) hXvC.2 hp' (hT0 ω) (hTl ω hω)
    (fun s hs => ?_) (fun t htT ht => ?_) ?_ (by linarith) (fun s hs hfar hsm => ?_)
  · -- the driver stays right of `x + d + 1` before the stop
    have := hlow ω hω hW0 s hs
    show x + d + 1 ≤ (X ω).realDriver s
    linarith
  · -- the splice before the stop
    obtain ⟨e1, e2, e3⟩ := hag t ht
    refine ⟨?_, fun i => ?_, fun j => ?_⟩
    · show (Xv ω).W t = (X ω).W t
      rw [e1]
      show concatAt (Tn ω) (fun t => Win X Tn G t ω) _ _ t = _
      rw [concatAt_of_lt htT]
      simp only [Win, hω, ↓reduceIte, min_eq_left htT.le]
    · show (Xv ω).left v i t = _
      rw [e2 i]
      show concatAt (Tn ω) (fun t => VLin v X Tn G i t ω) _ _ t = _
      rw [concatAt_of_lt htT]
      simp only [VLin, hω, ↓reduceIte, min_eq_left htT.le]
    · show (Xv ω).right v j t = _
      rw [e3 j]
      show concatAt (Tn ω) (fun t => VRin v X Tn G j t ω) _ _ t = _
      rw [concatAt_of_lt htT]
      simp only [VRin, hω, ↓reduceIte, min_eq_left htT.le]
  · -- the stop is at most `1`
    have : (Tn ω : ℝ) ≤ 1 := by exact_mod_cast hT1 ω
    nlinarith [sq_nonneg R]
  · exact hbt ω hW0 hsL s hs hfar hsm

end CriticalFK.P434
