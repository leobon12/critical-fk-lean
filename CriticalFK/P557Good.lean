import CriticalFK.P557Cover
import CriticalFK.P557Defs
import CriticalFK.P516Topology
import CriticalFK.P571Codes
import CriticalFK.I01DefsActualSupport

/-! P557: a ring whose lower length profile is above 1/4 has a density from some stage on. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P557
open CriticalFK.S15 CriticalFK.P571 CriticalFK.I01

def ptMap : C(ℂ, ST1.Sphere) := ⟨pt, OnePoint.continuous_coe⟩

/-- A path from the circle of radius 3r/4 to the circle of radius 5r/2 which stays between them. -/
def RingCrossing (z : ℂ) (r : ℝ) (p : Curve ℂ) : Prop :=
  dist (p ⟨0, by norm_num⟩) z = 3/4 * r ∧ dist (p ⟨1, by norm_num⟩) z = 5/2 * r ∧
    ∀ t, 3/4 * r ≤ dist (p t) z ∧ dist (p t) z ≤ 5/2 * r

/-- Tests which accept every crossing of the ring. -/
def ringTests (z : ℂ) (r : ℝ) : Set ℕ :=
  {q | ∀ k p, RingCrossing z r p → (tests q k).Accepts (S12.curveRead (ptMap.comp p))}

variable {Ω : Type} [MeasurableSpace Ω]

/-- Good ring at the sample ω, for the length units `T.length 0`. -/
def GoodRing (x : RawSurfaceData Ω) (T : CostUnits) (ω : Ω) (z : ℂ) (r : ℝ) : Prop :=
  ∃ q ∈ ringTests z r, 1/4 < (surfaceProfiles .sphere x T ω 0 q).2.1

theorem sphereMap_eq (x : RawSurfaceData Ω) (ω : Ω) (j : ℕ) (y : ST1.Sphere) :
    surfaceMap .sphere x ω j y = (primaryCoordinate x.primary ω j).symm y := by
  simp [surfaceMap, stageMap, gaugeMap_sphere]

/-- Inside the chart domain the planar coordinate is the inverse comparison chart. -/
theorem project_eq (x : RawSurfaceData Ω) (R : ℝ) (ω : Ω) (j : ℕ) {y : ST1.Sphere}
    (hy : y ∈ (rawChartReaders x R).chartDomain j ω) :
    pt ((rawChartReaders x R).project j ω y) = (primaryCoordinate x.primary ω j).symm y ∧
      y = primaryCoordinate x.primary ω j (pt ((rawChartReaders x R).project j ω y)) ∧
      ‖(rawChartReaders x R).project j ω y‖ < R := by
  obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := hy
  change primaryCoordinate x.primary ω j (pt w) = y at he
  have hw' : ‖w‖ < R := by simpa using hw
  have h1 : (rawChartReaders x R).project j ω y = w := by
    change planeExtension R ((primaryCoordinate x.primary ω j).symm y) = w
    rw [← he, Homeomorph.symm_apply_apply, P516.planeExtension_eq R w hw'.le]
  rw [h1]
  exact ⟨by rw [← he, Homeomorph.symm_apply_apply], he.symm, hw'⟩

theorem good_density {x : RawSurfaceData Ω} {T : CostUnits} (R : ℝ) {ω : Ω} {z : ℂ} {r : ℝ}
    (hr : 0 < r) (h : GoodRing x T ω z r) :
    ∀ᶠ j in atTop, ∃ f, RingDensity ((rawChartReaders x R).area j ω) ((rawChartReaders x R).project j ω)
      ((rawChartReaders x R).chartDomain j ω) (T.length 0 j) z r f := by
  obtain ⟨q, hacc, hq⟩ := h
  change 1/4 < (placedLength (surfaceMap .sphere x ω) (T.length 0)).lowerProfile q at hq
  obtain ⟨k, hk⟩ := lt_iSup_iff.1 hq
  filter_upwards [eventually_lt_of_lt_liminf hk] with j hj
  set F := primaryCoordinate x.primary ω j with hF
  let Γ : Set (Curve ST1.Sphere) := (placedLength (surfaceMap .sphere x ω) (T.length 0)).family j q k
  let A' : Measure ST1.Sphere := ENNReal.ofReal (T.length 0 j) • S15.roundArea
  have hEL : (1/4 : ℝ≥0∞) < (mod A' Γ)⁻¹ := by
    refine hj.trans_le (extremalLength_le_inv A' Γ)
  have hmod : mod A' Γ < 4 := by
    have := ENNReal.inv_lt_inv.1 (show (4 : ℝ≥0∞)⁻¹ < (mod A' Γ)⁻¹ by simpa using hEL)
    exact this
  obtain ⟨ρ, hρ⟩ := iInf_lt_iff.1 hmod
  obtain ⟨⟨hρm, hρc⟩, hρe⟩ := iInf_lt_iff.1 hρ
  let V : Set ST1.Sphere := F '' (pt '' (Metric.ball z (4 * r) ∩ Metric.ball 0 R))
  have hVo : IsOpen V := F.isOpenMap _ (OnePoint.isOpenEmbedding_coe.isOpenMap _
    (Metric.isOpen_ball.inter Metric.isOpen_ball))
  have hVD : V ⊆ (rawChartReaders x R).chartDomain j ω := by
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨_, ⟨w, hw.2, rfl⟩, rfl⟩
  have forward : ∀ γ : Curve ST1.Sphere, range γ ⊆ (rawChartReaders x R).chartDomain j ω → ∀ s t : Time, s ≤ t →
      dist ((rawChartReaders x R).project j ω (γ s)) z ≤ r / 2 →
      3 * r ≤ dist ((rawChartReaders x R).project j ω (γ t)) z → 1 ≤ lineIntegral (V.indicator ρ) γ := by
    intro γ hγ s t hst hs ht
    let p := ((rawChartReaders x R).project j ω).comp γ
    obtain ⟨a, b, -, hab, -, ha, hb, hin⟩ := P516.crossing_times
      ⟨fun t => dist (p t) z, p.continuous.dist continuous_const⟩ hst
      (show dist (p s) z < 3/4 * r from hs.trans_lt (by linarith)) (show 3/4 * r < 5/2 * r by linarith)
      (show 5/2 * r < dist (p t) z from lt_of_lt_of_le (by linarith) ht)
    let c := P516.subclock a b hab.le
    have hc0 : c ⟨0, by norm_num⟩ = a := P516.subclock_zero a b hab.le
    have hc1 : c ⟨1, by norm_num⟩ = b := P516.subclock_one a b hab.le
    have ha' : dist ((p.comp c) ⟨0, by norm_num⟩) z = 3/4 * r := by
      rw [ContinuousMap.comp_apply, hc0]; exact ha
    have hb' : dist ((p.comp c) ⟨1, by norm_num⟩) z = 5/2 * r := by
      rw [ContinuousMap.comp_apply, hc1]; exact hb
    have hη : RingCrossing z r (p.comp c) := by
      refine ⟨ha', hb', fun u => ?_⟩
      by_cases h0 : (u : ℝ) = 0
      · have hu : u = ⟨0, by norm_num⟩ := Subtype.ext h0
        rw [hu]
        rw [ha']; constructor <;> linarith
      by_cases h1 : (u : ℝ) = 1
      · have hu : u = ⟨1, by norm_num⟩ := Subtype.ext h1
        rw [hu]
        rw [hb']; constructor <;> linarith
      have h2 := P516.subclock_interior a b u hab (lt_of_le_of_ne u.2.1 (Ne.symm h0)) (lt_of_le_of_ne u.2.2 h1)
      have := hin _ h2.1 h2.2
      exact ⟨this.1.le, this.2.le⟩
    have hpt : (surfaceMap .sphere x ω j).comp (γ.comp c) = ptMap.comp (p.comp c) := by
      ext u
      change surfaceMap .sphere x ω j (γ (c u)) = pt (p (c u))
      rw [sphereMap_eq]
      exact (project_eq x R ω j (hγ ⟨_, rfl⟩)).1.symm
    have hmem : γ.comp c ∈ Γ := by
      change (tests q k).Accepts (S12.curveRead ((surfaceMap .sphere x ω j).comp (γ.comp c)))
      rw [hpt]; exact hacc k _ hη
    have hrange : range (γ.comp c) ⊆ V := by
      rintro _ ⟨u, rfl⟩
      have h1 := project_eq x R ω j (y := γ (c u)) (hγ ⟨c u, rfl⟩)
      have h3 := (hη.2.2 u).2
      exact ⟨_, ⟨p (c u), ⟨Metric.mem_ball.2 (lt_of_le_of_lt h3 (by linarith)), mem_ball_zero_iff.2 h1.2.2⟩, rfl⟩,
        h1.2.1.symm⟩
    refine (hρc _ hmem).trans ?_
    rw [← P313.lineIntegral_indicator hVo.measurableSet ρ hrange]
    exact lineIntegral_comp_le γ _ c (Or.inl (P516.subclock_mono a b hab.le))
  refine ⟨V.indicator ρ, hρm.indicator hVo.measurableSet, fun y hy => indicator_of_notMem (fun h => hy (hVD h)) _,
    fun y hy => ?_, ?_, fun γ hγ ⟨s, t, hs, ht⟩ => ?_⟩
  · have hyV : y ∈ V := mem_of_indicator_ne_zero hy
    have h1 := (project_eq x R ω j (hVD hyV)).1
    obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hyV
    rw [← hF, Homeomorph.symm_apply_apply] at h1
    rw [OnePoint.coe_injective h1]; exact hw.1
  · have h1 : ENNReal.ofReal (T.length 0 j) * S15.energy S15.roundArea ρ = S15.energy A' ρ := by
      simp only [S15.energy, A', lintegral_smul_measure, smul_eq_mul]
    calc _ ≤ ENNReal.ofReal (T.length 0 j) * S15.energy S15.roundArea ρ := by
          gcongr
          exact lintegral_mono fun y => pow_le_pow_left' (indicator_le_self' (fun _ _ => zero_le) y) 2
      _ ≤ 4 := h1 ▸ hρe.le
  · rcases le_total s t with h | h
    · exact forward γ hγ s t h hs ht
    · let σ : C(Time, Time) := ⟨unitInterval.symm, unitInterval.continuous_symm⟩
      have hσ : ∀ u, σ (σ u) = u := unitInterval.symm_symm
      have hanti : Antitone σ := unitInterval.strictAnti_symm.antitone
      refine (forward (γ.comp σ) (by rintro _ ⟨u, rfl⟩; exact hγ ⟨_, rfl⟩) (σ s) (σ t) (hanti h) ?_ ?_).trans
        (lineIntegral_comp_le γ _ σ (Or.inr hanti))
      · simpa only [ContinuousMap.comp_apply, hσ] using hs
      · simpa only [ContinuousMap.comp_apply, hσ] using ht

/-- Cover by good rings at one sample. -/
def GoodCover (x : RawSurfaceData Ω) (T : CostUnits) (ω : Ω) (K : Set ℂ) (β a : ℝ) (M : ℕ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∃ S : Finset Shell, OverlapAtMost ringGeometry M S ∧
    ShellCoverage ringGeometry K β a N (Finset.Icc (N : ℤ) (2 * N))
      (fun s => GoodRing x T ω s.center s.radius) S

theorem ringCover_of_good {x : RawSurfaceData Ω} {T : CostUnits} (R : ℝ) {ω : Ω} {K : Set ℂ} {β a : ℝ} {M : ℕ}
    (h : GoodCover x T ω K β a M) :
    RingCover (fun j => (rawChartReaders x R).area j ω) (fun j => (rawChartReaders x R).project j ω)
      (fun j => (rawChartReaders x R).chartDomain j ω) (T.length 0) K β a M := by
  filter_upwards [h] with N ⟨S, h1, h2, h3⟩
  exact ⟨S, h1, fun s hs => ⟨(h2 s hs).1, (h2 s hs).2.1, (h2 s hs).2.2.1,
    good_density R (h2 s hs).2.1 (h2 s hs).2.2.2⟩, h3⟩

end CriticalFK.P557
