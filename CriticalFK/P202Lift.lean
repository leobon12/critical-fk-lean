import CriticalFK.P202Disk
import CriticalFK.P204Windows
import CriticalFK.P205Integer
import CriticalFK.P206Coding
import CriticalFK.P208Campbell
import IGBlueprint.Lib.N22_1PlaneSplit
import IGBlueprint.Lib.N22_1FinFlat
import IGBlueprint.Lib.N22_1WeightCmp

/-! P202: every real lift of the auxiliary field is regular; so is the lift at a wall. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal

namespace CriticalFK.P202
open S10

/-- Almost sure statements go through a map; the property needs no measurability. -/
theorem ae_map_of {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]
    [MeasurableEq Y] {μ : Measure X} [SigmaFinite μ] {f : X → Y} (hf : Measurable f) {G : Y → Prop}
    (h : ∀ᵐ x ∂μ, G (f x)) : ∀ᵐ y ∂μ.map f, G y := by
  rw [ae_iff, P204.map_apply_of_standardBorel_source μ hf]
  exact h

theorem scaled_apply (U : Window) {φ : PlaneTest} (hφ : NormalizedTest φ) {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hB : closedBall z δ ⊆ points U) : (∀ w, scaledTest U φ z δ w = φ ((w - z) / (δ : ℂ))) ∧
      ∀ w ∉ closedBall z δ, φ ((w - z) / (δ : ℂ)) = 0 := by
  let ψ : ℂ → ℝ := fun w => φ ((w - z) / (δ : ℂ))
  have hψ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ := φ.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hψ0 : Function.support ψ ⊆ closedBall z δ := fun w hw => by
    have h1 := hφ.1 (subset_tsupport _ (hw : φ ((w - z) / (δ : ℂ)) ≠ 0))
    rw [mem_closedBall_zero_iff, norm_quot hδ, div_le_one hδ] at h1
    exact h1
  have hts : tsupport ψ ⊆ closedBall z δ := closure_minimal hψ0 isClosed_closedBall
  refine ⟨?_, fun w hw => Function.notMem_support.1 fun h => hw (hψ0 h)⟩
  have hex : ∃ χ : Test U, ∀ w, χ w = ψ w :=
    ⟨⟨ψ, hψ, (isCompact_closedBall z δ).of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hB⟩, fun _ => rfl⟩
  exact Classical.epsilon_spec (p := fun χ : Test U => ∀ w, χ w = ψ w) hex

/-- A bounded function tested against a small test. -/
theorem fun_scaled (U : Window) {g : ℂ → ℝ} {M : ℝ} {φ : PlaneTest} (hφ : NormalizedTest φ) {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hB : closedBall z δ ⊆ points U) (hg : ∀ w ∈ closedBall z δ, |g w| ≤ M) :
    |∫ w, g w * scaledTest U φ z δ w| ≤ M * Real.pi * δ ^ 2 := by
  obtain ⟨h1, h2⟩ := scaled_apply U hφ hδ hB
  have h0 : ∀ w ∉ closedBall z δ, g w * scaledTest U φ z δ w = 0 := fun w hw => by rw [h1, h2 w hw, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h0]
  have h3 := norm_setIntegral_le_of_norm_le_const (μ := (volume : Measure ℂ)) (C := M)
    (f := fun w => g w * scaledTest U φ z δ w) (isCompact_closedBall z δ).measure_lt_top fun w hw => by
      rw [h1, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hφ.2 _).1).trans (hg w hw)
  refine h3.trans (le_of_eq ?_)
  rw [measureReal_def, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hδ.le]
  simp only [ENNReal.coe_toReal, NNReal.coe_real_pi]
  ring

/-- Regularity at the points of a ball. -/
def RegAt (V : Window) (R : ℕ) (T : Fld V) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ φ : PlaneTest, NormalizedTest φ → ∀ z : ℂ, ‖z‖ ≤ R →
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → |T (scaledTest V φ z δ)| ≤ C * δ ^ (2 - (ε : ℝ))

theorem RegAt.add {V : Window} {R : ℕ} {S T : Fld V} (hS : RegAt V R S) (hT : RegAt V R T) : RegAt V R (S + T) := by
  intro ε hε
  obtain ⟨C, hC, h1⟩ := hS ε hε
  obtain ⟨D, hD, h2⟩ := hT ε hε
  refine ⟨C + D, by positivity, fun φ hφ z hz δ hδ hδ1 => ?_⟩
  show |S _ + T _| ≤ _
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h1 φ hφ z hz δ hδ hδ1) (h2 φ hφ z hz δ hδ hδ1))

/-- The window of the radius `R`. -/
def bw (R : ℕ) : Window := ⟨ball 0 ((R : ℝ) + 2), isOpen_ball⟩

theorem ball_bw {R : ℕ} {z : ℂ} (hz : ‖z‖ ≤ R) {δ : ℝ} (hδ1 : δ ≤ 1) :
    closedBall z δ ⊆ closedBall 0 ((R : ℝ) + 1) :=
  closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)

theorem closedBall_bw (R : ℕ) : closedBall (0 : ℂ) ((R : ℝ) + 1) ⊆ points (bw R) :=
  closedBall_subset_ball (by linarith)

theorem sq_le_pow {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {ε : ℚ} (hε : 0 < ε) : δ ^ 2 ≤ δ ^ (2 - (ε : ℝ)) := by
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by push_cast; linarith)

/-- A distribution with a continuous density. -/
theorem regAt_of_density {R : ℕ} {T : Fld (bw R)} {g : ℂ → ℝ} (hg : ContinuousOn g (points (bw R)))
    (h : ∀ φ : Test (bw R), T φ = ∫ w, g w * φ w) : RegAt (bw R) R T := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) ((R : ℝ) + 1)).exists_bound_of_continuousOn (hg.mono (closedBall_bw R))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self (by positivity)))
  intro ε hε
  refine ⟨M * Real.pi + 1, by positivity, fun φ hφ z hz δ hδ hδ1 => ?_⟩
  have hB := ball_bw hz hδ1
  rw [h]
  have h1 := fun_scaled (bw R) (g := g) hφ hδ (hB.trans (closedBall_bw R)) fun w hw => hM w (hB hw)
  have h2 := sq_le_pow hδ hδ1 hε
  have h3 : 0 < δ ^ (2 - (ε : ℝ)) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ M * Real.pi by positivity)]

theorem scaled_restrict {k : PlaneField} {V : Window} {φ : PlaneTest} (hφ : NormalizedTest φ) {z : ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hB : closedBall z δ ⊆ points V) :
    restrictField V k (scaledTest V φ z δ) = k (scaledTest ⊤ φ z δ) := by
  rw [Lib.N2_3R.restrictField_apply le_top]
  refine congrArg k (TestFunction.ext fun w => ?_)
  rw [Lib.N2_3.coe_asTest (U := ⊤) _ (fun _ _ => trivial), (scaled_apply V hφ hδ hB).1,
    (scaled_apply ⊤ hφ hδ (fun _ _ => trivial)).1]

/-- Regular on every ball is regular. -/
theorem negative_of_regAt {k : PlaneField} (h : ∀ R : ℕ, RegAt (bw R) R (restrictField (bw R) k)) :
    NegativeRegularity k := by
  intro K hK _ ε hε
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ z ∈ K, ‖z‖ ≤ R := by
    obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    obtain ⟨R, hR⟩ := exists_nat_ge r
    exact ⟨R, fun z hz => (mem_closedBall_zero_iff.1 (hr hz)).trans hR⟩
  obtain ⟨C, hC, hb⟩ := h R ε hε
  refine ⟨C, hC, fun φ hφ z hz δ hδ hδ1 _ => ?_⟩
  have h1 := hb φ hφ z (hR z hz) δ hδ hδ1
  rwa [scaled_restrict hφ hδ ((ball_bw (hR z hz) hδ1).trans (closedBall_bw R))] at h1

/-- Harmonicity through countably many tests. -/
def Harm (V : Window) (T : Fld V) : Prop := ∀ j : ℕ × ℕ, T (MarkovAsm.lapV V (distGen V j)) = 0

theorem measurableSet_harm (V : Window) : MeasurableSet {T : Fld V | Harm V T} := by
  have e : {T : Fld V | Harm V T} = ⋂ j : ℕ × ℕ, {T : Fld V | T (MarkovAsm.lapV V (distGen V j)) = 0} := by
    ext T; rw [mem_iInter]; exact Iff.rfl
  rw [e]
  exact MeasurableSet.iInter fun j => measurableSet_eq_fun (measurable_distOn_apply _) measurable_const

theorem harm_of {V : Window} {T : Fld V} (h : HarmonicDist T (points V)) : Harm V T := by
  obtain ⟨g, hg, hT⟩ := h
  intro j
  rw [hT _ (TestFunction.tsupport_subset _), ← MarkovAsm.cmTestOn_toZs]
  exact HarmLoc.integral_mul_cmTest_of_harmonic V.isOpen hg (MarkovZB.zsTest (MarkovAsm.toZs (distGen V j)).2)
    (MarkovAsm.toZs (distGen V j)).2.2.2

theorem regAt_of_harm {R : ℕ} {T : Fld (bw R)} (h : Harm (bw R) T) : RegAt (bw R) R T := by
  have hT0 : T.comp (MarkovAsm.lapV (bw R)) = 0 := by
    apply injective_distOn_pairings (bw R)
    funext j
    exact h j
  obtain ⟨g, hg, hr⟩ := MarkovWeyl3.exists_harmonic_of_laplacian_eq_zero T fun f => by
    rw [← MarkovAsm.toZs_ofZs f, MarkovAsm.cmTestOn_toZs]
    exact congrArg (fun S : DistOn (bw R) => S (MarkovAsm.ofZs f)) hT0
  exact regAt_of_density (fun z hz => (hg z hz).1.continuousAt.continuousWithinAt) hr

theorem bw_adm (R : ℕ) : ZBAdmissible (bw R) :=
  zbAdmissible_of_isBounded isBounded_ball

/-- The whole-plane field is regular. -/
theorem plane_regular (R : ℕ) : ∃ P : Measure PlaneField, IsProbabilityMeasure P ∧ IsWholePlaneGFF id P ∧
    ∀ᵐ h ∂P, RegAt (bw R) R (restrictField (bw R) h) := by
  obtain ⟨Ω, mΩ, P, hP, h, Z, K, hh, hZ, hK, hZg, -, hharm, hsplit⟩ :=
    Lib.N25_2.exists_plane_split (W := bw R) isBounded_ball
  have : Nonempty (Fld (bw R)) := ⟨0⟩
  have : MeasurableAdd₂ (Fld (bw R)) := Lib.N25_2.measurableAdd₂_fld
  have hp : IsProbabilityMeasure (P.map h) := (Measure.isProbabilityMeasure_map_iff hh.measurable.aemeasurable).2 hP
  refine ⟨P.map h, hp, Lib.N22_1Fin.isWholePlaneGFF_map hh, ?_⟩
  have hZK : Measurable fun ω => (Z ω, K ω) := hZ.prodMk hK
  have hpr : IsProbabilityMeasure (P.map fun ω => (Z ω, K ω)) :=
    (Measure.isProbabilityMeasure_map_iff hZK.aemeasurable).2 hP
  have hpZ : IsProbabilityMeasure (P.map Z) := (Measure.isProbabilityMeasure_map_iff hZ.aemeasurable).2 hP
  -- the zero-boundary part
  have h1 : ∀ᵐ x ∂P.map fun ω => (Z ω, K ω), RegAt (bw R) R x.1 := by
    have hz : IsZeroBoundaryGFF (bw R) (id : Fld (bw R) → Fld (bw R)) (P.map Z) := by
      rw [Lib.N25_2.map_eq_gffLaw_zero (bw_adm R) hZg]
      exact Lib.N25_2.isZeroBoundaryGFF_gffLaw_zero (bw_adm R)
    have e : (P.map fun ω => (Z ω, K ω)).map Prod.fst = P.map Z := Measure.map_map measurable_fst hZK
    have h2 : ∀ᵐ T ∂P.map Z, RegAt (bw R) R T := by
      filter_upwards [ae_zero_regular (bw_adm R) hz] with T hT ε hε
      obtain ⟨C, hC, hb⟩ := hT R ε hε
      exact ⟨C, hC, fun φ hφ z hz δ hδ hδ1 => hb φ hφ z hz δ hδ hδ1 ((ball_bw hz hδ1).trans (closedBall_bw R))⟩
    rw [← e] at h2
    exact ae_of_ae_map measurable_fst.aemeasurable h2
  have h2 : ∀ᵐ x ∂P.map fun ω => (Z ω, K ω), Harm (bw R) x.2 := by
    refine (ae_map_iff hZK.aemeasurable (measurable_snd (measurableSet_harm (bw R)))).2 ?_
    filter_upwards [hharm] with ω hω using harm_of hω
  have h3 : ∀ᵐ T ∂(P.map fun ω => (Z ω, K ω)).map (fun x : Fld (bw R) × Fld (bw R) => x.1 + x.2),
      RegAt (bw R) R T :=
    ae_map_of (measurable_fst.add measurable_snd) (by
      filter_upwards [h1, h2] with x h4 h5 using h4.add (regAt_of_harm h5))
  have e : (P.map fun ω => (Z ω, K ω)).map (fun x : Fld (bw R) × Fld (bw R) => x.1 + x.2) =
      (P.map h).map (restrictField (bw R)) := by
    have ha : Measurable fun x : Fld (bw R) × Fld (bw R) => x.1 + x.2 := measurable_fst.add measurable_snd
    rw [Measure.map_map ha hZK, Measure.map_map (Lib.N2_3R.measurable_restrictField le_top) hh.measurable]
    congr 1
    funext ω
    show Z ω + K ω = restrictField (bw R) (h ω)
    rw [← hsplit ω, Lib.N25_2.restrictField_eq le_top]
  rw [e] at h3
  exact ae_of_ae_map (Lib.N2_3R.measurable_restrictField le_top).aemeasurable h3

/-- A constant may be added. -/
theorem regAt_const {R : ℕ} {h k : PlaneField} {c : ℝ} (hk : ∀ φ : PlaneTest, k φ = h φ + c * mass φ)
    (hh : RegAt (bw R) R (restrictField (bw R) h)) : RegAt (bw R) R (restrictField (bw R) k) := by
  have h1 : RegAt (bw R) R (regular (bw R) fun _ => c) :=
    regAt_of_density (g := fun _ => c) continuousOn_const fun φ => Lib.N25_2.regular_apply (locInt_const c _) φ
  have e : restrictField (bw R) k = restrictField (bw R) h + regular (bw R) fun _ => c := by
    refine ContinuousLinearMap.ext fun (φ : Test (bw R)) => ?_
    show restrictField (bw R) k φ = restrictField (bw R) h φ + regular (bw R) (fun _ => c) φ
    rw [Lib.N2_3R.restrictField_apply le_top, Lib.N2_3R.restrictField_apply le_top, hk,
      Lib.N25_2.regular_apply (locInt_const c _), integral_const_mul]
    unfold mass
    rw [Lib.N2_3.coe_asTest (U := ⊤) φ (fun _ _ => trivial)]
  rw [e]
  exact hh.add h1

theorem measurable_addPhase' : Measurable fun x : PlaneField × ℝ => addPhase x.1 x.2 := by
  have h1 : Measurable fun x : PlaneField × ℝ => LQGMetric.addConst x.1 (commonPeriod * x.2) := by
    refine measurable_distOn_iff.2 fun φ => ?_
    simp only [GFFInv.addConst_apply]
    exact ((measurable_distOn_apply φ).comp measurable_fst).add ((measurable_snd.const_mul _).const_mul _)
  exact (Lib.N22_1Fin.measurable_reduceField commonPeriod).comp h1

/-- **Almost surely every real lift of the auxiliary field is regular.** -/
theorem ae_lift_regular : ∀ᵐ J ∂auxiliaryLaw, ∀ k : PlaneField, IsRealLift J k → NegativeRegularity k := by
  have := P206.auxiliary_standardBorel
  have : Nonempty PlaneField := ⟨0⟩
  have hR : ∀ R : ℕ, ∀ᵐ J ∂auxiliaryLaw, ∀ k : PlaneField, IsRealLift J k → RegAt (bw R) R (restrictField (bw R) k) := by
    intro R
    obtain ⟨P, hP, hg, hr⟩ := plane_regular R
    rw [← phaseMixture_eq P hg]
    unfold phaseMixture
    refine ae_map_of measurable_addPhase' ?_
    have h1 : ∀ᵐ x ∂P.prod phaseLaw, RegAt (bw R) R (restrictField (bw R) x.1) := by
      have e : (P.prod phaseLaw).map Prod.fst = P := by
        rw [Measure.map_fst_prod, measure_univ, one_smul]
      rw [← e] at hr
      exact ae_of_ae_map measurable_fst.aemeasurable hr
    filter_upwards [h1] with x hx k hk
    obtain ⟨n, hn⟩ := Lib.N21_2.reduce_eq_iff.1 (hk.symm : addPhase x.1 x.2 = reduceField commonPeriod k)
    refine regAt_const (h := x.1) (c := commonPeriod * x.2 + n * commonPeriod) (fun φ => ?_) hx
    rw [hn, Lib.N21_2.shift_apply, GFFInv.addConst_apply]
    unfold mass
    ring
  filter_upwards [ae_all_iff.2 hR] with J hJ k hk using negative_of_regAt fun R => hJ R k hk

/-- **The lift at almost every wall is regular.** -/
theorem ae_wall_regular (hb : U6_1b) (p : Bool) :
    ∀ᵐ x ∂wallCampbell (preliminaryLaw p), NegativeRegularity (liftAtWall x.1.1 x.2) := by
  have h1 := (P208.ae_wallCampbell_iff _ _).1 (hb p).1.2.2.2.2.2.2.1
  have h2 := ae_lift_regular
  rw [← (hb p).1.2.1] at h2
  refine (P208.ae_wallCampbell_iff _ fun x => NegativeRegularity (liftAtWall x.1.1 x.2)).2 ?_
  filter_upwards [h1, ae_of_ae_map measurable_fst.aemeasurable h2] with x hx hJ W hW using hJ _ (hx W hW).1

end CriticalFK.P202
