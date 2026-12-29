import CriticalFK.P1090Conv
import CriticalFK.P1090Green
import CriticalFK.P1125

/-! P1090: on a finite window of walls the scalar means of the generations converge in measure to the
value of the lift. This is read from the full characters `PalmFresh`, for both sides at once. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1090
open S10 P801

/-- The n-th filled layer of a side in the normalized lift. -/
def lay (L : PalmSample → PlaneField) (s : Side) (n : ℕ) (x : PalmSample) : Layer :=
  P203.generationLayer (sideWindow x.2 s) (x.2.datum s) n (restrictField (sideWindow x.2 s) (L x))

def meanAt (φ : PlaneTest) (s : Side) (q : S10.Wall × Layer) : ℝ :=
  ∫ z, layerMean (sideWindow q.1 s) q.2 z * φ z

def varAt (φ : PlaneTest) (s : Side) (q : S10.Wall × Layer) : ℝ :=
  greenCov (points (sideWindow q.1 s) \ q.2.trace) φ φ

theorem measurable_window (s : Side) :
    Measurable fun q : S10.Wall × Layer => (sideWindow q.1 s, q.2) :=
  ((P206.measurable_sideWindow s).comp measurable_fst).prodMk measurable_snd

theorem measurable_meanAt (φ : PlaneTest) (s : Side) : Measurable (meanAt φ s) := by
  have h : StronglyMeasurable fun q : (S10.Wall × Layer) × ℂ =>
      layerMean (sideWindow q.1.1 s) q.1.2 q.2 * φ q.2 :=
    ((P202.measurable_layerMean.comp (((measurable_window s).comp measurable_fst).prodMk measurable_snd)).mul
      (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable
  exact (h.integral_prod_right (ν := volume)).measurable

theorem measurable_varAt (φ : PlaneTest) (s : Side) : Measurable (varAt φ s) := by
  have h3 : Measurable fun O : Window => greenCov (points O) φ φ :=
    Lib.N21_2Fin.measurable_greenCov_open (fun D => D.isOpen) (fun _ hK => MoT.S05M2.meas_sub hK) _ _
  unfold varAt
  simp only [← P202.points_offL]
  exact h3.comp (P202.measurable_offL.comp (measurable_window s))

theorem palmPast_le (hF : S43.U6_1a) {L : PalmSample → PlaneField} (hL : Measurable L) (s : Side) (n : ℕ) :
    palmPast L s n ≤ (inferInstance : MeasurableSpace PalmSample) := by
  rw [P1079.palmPast_eq]
  exact (MeasurableSpace.comap_mono (P1125.jointPast_le hF s n)).trans (P1079.measurable_readout hL).comap_le

theorem wall_past (L : PalmSample → PlaneField) (s : Side) (n : ℕ) :
    Measurable[palmPast L s n] (Prod.snd : PalmSample → S10.Wall) := by
  rw [measurable_iff_comap_le]
  exact le_sup_left.trans le_sup_left

theorem pair_past (L : PalmSample → PlaneField) (s : Side) (n : ℕ) :
    Measurable[palmPast L s n] fun x : PalmSample => (x.2, lay L s n x) := by
  have h : Measurable[palmPast L s n] (lay L s n) := by
    rw [measurable_iff_comap_le]
    exact (le_iSup (fun m : {m : ℕ // m ≤ n} => MeasurableSpace.comap (lay L s m) inferInstance)
      ⟨n, le_rfl⟩).trans (le_sup_right.trans le_sup_left)
  exact Measurable.prodMk (wall_past L s n) h

/-- The walls of a window whose side carries a test. -/
def carry (E : Set S10.Wall) (φ : PlaneTest) (s : Side) : Set S10.Wall :=
  E ∩ {W | tsupport (φ : ℂ → ℝ) ⊆ points (sideWindow W s)}

theorem measurable_carry {E : Set S10.Wall} (hE : MeasurableSet E) (φ : PlaneTest) (s : Side) :
    MeasurableSet (carry E φ s) :=
  hE.inter (P206.measurableSet_side φ.hasCompactSupport.isCompact s)

theorem tsupport_smul_sub (t : ℝ) (φ : PlaneTest) :
    tsupport ((t • φ : PlaneTest) : ℂ → ℝ) ⊆ tsupport (φ : ℂ → ℝ) :=
  closure_mono fun z hz h => hz (by
    show t • φ z = 0
    rw [h, smul_zero])

/-- **Convergence in measure of the generation means on a finite window.** -/
theorem means_tendsto (hF : S43.U6_1a) {Q : Measure WallSample} {L : PalmSample → PlaneField}
    (hL : Measurable L) (hfresh : PalmFresh Q L) (hv : ∀ᵐ x ∂wallCampbell Q, x.2.Valid)
    (s : Side) (φ : PlaneTest)
    (hlim : ∀ᵐ x ∂wallCampbell Q, Tendsto (fun n => varAt φ s (x.2, lay L s n x)) atTop (𝓝 0))
    {E : Set S10.Wall} (hE : MeasurableSet E) (hfin : wallCampbell Q (Prod.snd ⁻¹' E) < ∞) :
    TendstoInMeasure ((wallCampbell Q).restrict (Prod.snd ⁻¹' carry E φ s))
      (fun n x => L x φ - meanAt φ s (x.2, lay L s n x)) atTop (fun _ => 0) := by
  set E' := carry E φ s
  have hE' : MeasurableSet E' := measurable_carry hE φ s
  have hfin' : wallCampbell Q (Prod.snd ⁻¹' E') < ∞ :=
    (measure_mono (preimage_mono inter_subset_left)).trans_lt hfin
  have : IsFiniteMeasure ((wallCampbell Q).restrict (Prod.snd ⁻¹' E')) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  refine tendsto_of_chars (ℱ := palmPast L s) (v := fun n x => varAt φ s (x.2, lay L s n x))
    (fun n => palmPast_le hF hL s n) ((LQGMetric.measurable_distOn_apply φ).comp hL)
    (fun n => (measurable_meanAt φ s).comp (pair_past L s n))
    (fun n => (measurable_varAt φ s).comp (pair_past L s n)) (fun n => ?_) (fun n t F hFm => ?_)
    (ae_restrict_of_ae hlim)
  · filter_upwards [ae_restrict_of_ae hv, ae_restrict_mem (measurable_snd hE')] with x hx hxE
    exact P201.Adm.gv_nonneg (P209.sideWindow_adm hx s) (P201.off_le (sideWindow x.2 s) (lay L s n x))
      (⟨φ, φ.contDiff, φ.hasCompactSupport, hxE.2⟩ : Test (sideWindow x.2 s))
  · have hFE : MeasurableSet[palmPast L s n] (F ∩ Prod.snd ⁻¹' E') := hFm.inter (wall_past L s n hE')
    have h1 := hfresh s n _ hFE ((measure_mono inter_subset_right).trans_lt hfin') (t • φ)
      fun x hx => (tsupport_smul_sub t φ).trans hx.2.2
    rw [Measure.restrict_restrict (palmPast_le hF hL s n _ hFm)]
    have h2 : ∀ x, L x (t • φ) = t * L x φ := fun x => by rw [map_smul, smul_eq_mul]
    simp only [h2] at h1
    refine h1.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    show charGaussian (∫ z, layerMean _ (lay L s n x) z * (t * φ z))
      (greenCov (points (sideWindow x.2 s) \ (lay L s n x).trace) (t • (φ : ℂ → ℝ)) (t • (φ : ℂ → ℝ))) = _
    have e1 : ∫ z, layerMean (sideWindow x.2 s) (lay L s n x) z * (t * φ z) =
        t * meanAt φ s (x.2, lay L s n x) := by
      unfold meanAt
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z => by ring)
    rw [e1]
    congr 1
    exact Lib.N29_7.Limit.zeroGFFTestCov_smul_any _ _ t

#print axioms means_tendsto
end CriticalFK.P1090
