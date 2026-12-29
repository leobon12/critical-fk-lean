import CriticalFK.P1747Shell
import CriticalFK.P1603Local

/-! P1748: what a shell c reads is a Borel function of the passage profiles of the tests in one compact ring inside the
trial annulus of c. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1748
open CriticalFK.S15 CriticalFK.I01 CriticalFK.P705 CriticalFK.P546

/-- Moved passage profiles in the unit u, read from the tests in K' only. -/
def passRead (z a : ℂ) (K K' : Set ℂ) (u : ℝ≥0∞) (p : PassageProfiles) : PassageProfiles :=
  (fun q => (⨆ (q' : ℕ) (_ : TestInto z a (testCode (supportCoordinate K q)) (testCode q') ∧ testSupport q' ⊆ K'), p.1 q') / u,
   fun q => (⨆ (q' : ℕ) (_ : TestInto z a (testCode (supportCoordinate K q)) (testCode q') ∧ testSupport q' ⊆ K'), p.2 q') / u)

theorem passRead_measurable (z a : ℂ) (K K' : Set ℂ) (u : ℝ≥0∞) : Measurable (passRead z a K K' u) := by
  refine (Measurable.of_eval fun q => Measurable.div_const ?_ u).prodMk (Measurable.of_eval fun q => Measurable.div_const ?_ u)
  · exact Measurable.iSup fun q' => Measurable.iSup fun _ => (measurable_pi_apply q').comp measurable_fst
  · exact Measurable.iSup fun q' => Measurable.iSup fun _ => (measurable_pi_apply q').comp measurable_snd

theorem passRead_restrict (z a : ℂ) (K : Set ℂ) {K' K₀ : Set ℂ} (h : K' ⊆ K₀) (u : ℝ≥0∞) (p : PassageProfiles) :
    passRead z a K K' u (readTests K₀ p) = passRead z a K K' u p := by
  refine Prod.ext ?_ ?_ <;> funext q <;> refine congrArg (· / u) (iSup_congr fun q' => iSup_congr fun hq => ?_) <;>
    simp only [readTests, supportCoordinate_exact _ _ (hq.2.trans h)]

theorem moved_pass {z a : ℂ} {K O K' : Set ℂ} (hK : IsCompact K) (hO : IsOpen O) (hKO : ∀ w ∈ K, z + a * w ∈ O)
    (hK' : IsClosed K') (hOK : O ⊆ K') {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (T : CostUnits) (u : ℝ≥0∞)
    (ω : Ω) : readMoved z a K u (surfacePassage .marks y T ω) = passRead z a K K' u (surfacePassage .marks y T ω) := by
  have h := P1603.moved_near hK hO hKO hK' hOK y T .marks ω
  rw [P1603.nearMoved_restrict] at h
  have h1 := fun q => congrFun (congrFun h 0) q
  refine Prod.ext ?_ ?_ <;> funext q <;> refine congrArg (· / u) ?_
  · have := congrArg (fun v => v.1.1) (h1 q)
    simpa only [movedProfiles, movedTest, P1603.nearMoved, surfacePassage, Prod.fst_iSup] using this
  · have := congrArg (fun v => v.1.2) (h1 q)
    simpa only [movedProfiles, movedTest, P1603.nearMoved, surfacePassage, Prod.fst_iSup, Prod.snd_iSup] using this

/-- Compact ring in the trial annulus of c which contains a neighbourhood of the moved tests. -/
def core (c : GridCode) : Set ℂ :=
  {w | 11/20 * (actualShell c).radius ≤ dist w (actualShell c).center ∧
    dist w (actualShell c).center ≤ 19/4 * (actualShell c).radius}

theorem core_compact (c : GridCode) : IsCompact (core c) :=
  (isCompact_closedBall (actualShell c).center _).of_isClosed_subset
    ((isClosed_le continuous_const (continuous_id.dist continuous_const)).inter
      (isClosed_le (continuous_id.dist continuous_const) continuous_const))
    fun _ hw => Metric.mem_closedBall.2 hw.2

theorem core_sub (c : GridCode) : core c ⊆ trialAnnulus c := by
  intro w hw
  have h0 := P546.radius_pos c
  exact ⟨by linarith [hw.1], by linarith [hw.2]⟩

/-- The reading of the shell c, from the tests in its core. -/
def coreRead (ξ : ℝ) (c : GridCode) : PassageProfiles → PassageProfiles :=
  passRead (P1747.shellShift c) ((actualShell c).radius : ℂ) trialBand (core c) (ENNReal.ofReal (S18.weight ξ (actualShell c).label))

theorem coreRead_measurable (ξ : ℝ) (c : GridCode) : Measurable (coreRead ξ c) := passRead_measurable _ _ _ _ _

theorem shellRead_core (ξ : ℝ) (c : GridCode) {Ω : Type} [MeasurableSpace Ω] (y : RawSurfaceData Ω) (T : CostUnits) (ω : Ω) :
    P1747.shellRead ξ c (surfacePassage .marks y T ω) = coreRead ξ c (surfacePassage .marks y T ω) := by
  have h0 := P546.radius_pos c
  set r := (actualShell c).radius with hr
  set z := (actualShell c).center with hz
  refine moved_pass (O := {w | 11/20 * r < dist w z ∧ dist w z < 19/4 * r}) P1747.band_compact
    ((isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter
      (isOpen_lt (continuous_id.dist continuous_const) continuous_const)) ?_ (core_compact c).isClosed
    (fun w hw => ⟨hw.1.le, hw.2.le⟩) y T _ ω
  intro w hw
  have hd : dist (P1747.shellShift c + r * w) z = r * dist w 10 := by
    rw [dist_eq_norm, dist_eq_norm, show P1747.shellShift c + r * w - z = r * (w - 10) by
      unfold P1747.shellShift; rw [← hr, ← hz]; ring, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
  constructor
  · rw [hd]; nlinarith [hw.1]
  · rw [hd]; nlinarith [hw.2]

end CriticalFK.P1748
