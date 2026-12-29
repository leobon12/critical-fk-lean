import CriticalFK.P1022Outline
import CriticalFK.P203MixedDisk

/-! The signed joint Cauchy conclusion follows from the stable disk
couplings. Restrict the field coordinate from the buffer only after
applying the common-cell estimate; the observed ball need not contain
the separating cell. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1022
open S10 P801 P203 Lib.N25_2

theorem fullGibbs_field {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (hF : S43.U6_1a) {U : Window} {c : ℝ} {h : Ω → Fld U}
    {T : Ω → Hierarchy} (hh : HasFullGibbsLaw P U c h T) :
    P.map h = gffLaw U (fun _ => c) := by
  have he : P.map (fun ω => (h ω, T ω)) = fullGibbsLaw U c := hh.2.2
  have hh' := congrArg (Measure.map Prod.fst) he
  rw [Measure.map_map measurable_fst (hh.1.prodMk hh.2.1),
    fullGibbsLaw_field hF] at hh'
  exact hh'

theorem aligned_reduced {U V O : Window} {h : Fld U} {k : Fld V}
    (a : AlignedRealLift U V O h k) :
    reduceField commonPeriod (restrictField O h) =
      reduceField commonPeriod (restrictField O k) :=
  Lib.N21_2Fin.reduce_eq_iff.mpr ⟨a.shift, a.eq⟩

theorem admissible_field_error {p e f : Bool} {n R T : ℕ}
    {P : Measure (DiskPair R T)} {flags : MeasurableSpace (DiskPair R T)}
    {G : Set (DiskPair R T)} (ha : AdmissibleDiskPair p e f n R T P flags G) :
    P {x | reduceField commonPeriod (restrictField (fieldBall n) x.1) ≠
      reduceField commonPeriod (restrictField (fieldBall n) x.2)} ≤ P Gᶜ := by
  letI : MeasurableSpace (DiskPair R T) := Prod.instMeasurableSpace
  apply measure_mono_ae
  filter_upwards [ha.aligned] with x hx hne hG
  obtain ⟨a⟩ := hx hG
  exact hne (aligned_reduced a)

def phaseLocalLaw (p e : Bool) (R n : ℕ) :=
  (gffLaw (fieldBall R) (fun _ => diskBoundary p e)).map
    (signedLocalObservation (fieldBall R) (fieldBall n)
      (diskBoundary p e) (S43.disk ((n : ℝ) + 1)))

theorem phaseLocalLaw_finite (p e : Bool) (R n : ℕ) :
    IsFiniteMeasure (phaseLocalLaw p e R n) := by
  letI := P201.gff_prob (fieldBall_boundedDisk R).2 (diskBoundary p e)
  exact inferInstanceAs (IsFiniteMeasure ((gffLaw (fieldBall R)
    (fun _ => diskBoundary p e)).map _))

theorem restrict_observation {U : Window} {n m : ℕ}
    (hnm : n ≤ m) (hmU : fieldBall m ≤ U) (c r : ℝ) (k : Fld U) :
    ((signedLocalObservation U (fieldBall m) c (S43.disk r) k).1.part (fieldBall n),
      (signedLocalObservation U (fieldBall m) c (S43.disk r) k).2) =
        signedLocalObservation U (fieldBall n) c (S43.disk r) k := by
  apply Prod.ext
  · letI : Fact (points (fieldBall m)).Nonempty := ⟨fieldBall_nonempty m⟩
    change (reduceField commonPeriod (restrictField (fieldBall m) k)).part (fieldBall n) = _
    rw [Lib.N21_2.part_reduce commonPeriod_pos (fieldBall_mono hnm)
      Lib.N21_2Fin.mass_unitTest,
      Lib.N21_2.restrictField_trans (fieldBall_mono hnm) hmU]
    rfl
  · rfl

theorem phaseLocal_tv_le (hF : S43.U6_1a) {p e f : Bool} {n m R T : ℕ}
    (hnm : n ≤ m) (hmR : m ≤ R) (hmT : m ≤ T)
    {P : Measure (DiskPair R T)} {flags : MeasurableSpace (DiskPair R T)}
    {G : Set (DiskPair R T)} (ha : AdmissibleDiskPair p e f m R T P flags G) :
    tv (phaseLocalLaw p e R n) (phaseLocalLaw p f T n) ≤
      (P Gᶜ).toReal + (P (MissingCell p e f ((n : ℝ) + 1) m R T)).toReal := by
  letI : MeasurableSpace (DiskPair R T) := Prod.instMeasurableSpace
  letI := ha.probability
  let Q : ProbabilityMeasure (DiskPair R T) := ⟨P, ha.probability⟩
  have hleft := fullGibbs_field hF ha.left
  have hright := fullGibbs_field hF ha.right
  let F := fun x : LocalAuxiliaryField (fieldBall m) × Measure S10.Wall =>
    (x.1.part (fieldBall n), x.2)
  have hFm : Measurable F :=
    ((measurable_local_part (fieldBall_mono hnm) (fieldBall_nonempty m)).comp
      measurable_fst).prodMk measurable_snd
  let μ := (gffLaw (fieldBall R) (fun _ => diskBoundary p e)).map
    (signedLocalObservation (fieldBall R) (fieldBall m)
      (diskBoundary p e) (S43.disk ((n : ℝ) + 1)))
  let ν := (gffLaw (fieldBall T) (fun _ => diskBoundary p f)).map
    (signedLocalObservation (fieldBall T) (fieldBall m)
      (diskBoundary p f) (S43.disk ((n : ℝ) + 1)))
  have hO : IsOpen (S43.disk ((n : ℝ) + 1)) :=
    OnePoint.isOpen_image_coe.2 Metric.isOpen_ball
  have heR : μ.map F = phaseLocalLaw p e R n := by
    rw [Measure.map_map hFm (measurable_signedLocalObservation hF
      (fieldBall_boundedDisk R).2 (fieldBall_mono hmR) _ hO)]
    exact Measure.map_congr (ae_of_all _ (restrict_observation hnm (fieldBall_mono hmR) _ _))
  have heT : ν.map F = phaseLocalLaw p f T n := by
    rw [Measure.map_map hFm (measurable_signedLocalObservation hF
      (fieldBall_boundedDisk T).2 (fieldBall_mono hmT) _ hO)]
    exact Measure.map_congr (ae_of_all _ (restrict_observation hnm (fieldBall_mono hmT) _ _))
  letI := P201.gff_prob (fieldBall_boundedDisk R).2 (diskBoundary p e)
  letI := P201.gff_prob (fieldBall_boundedDisk T).2 (diskBoundary p f)
  haveI : IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  haveI : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  rw [← heR, ← heT]
  refine (tv_map_le hFm).trans ?_
  have hb := signedLocal_tv_le hF (fieldBall_boundedDisk R) (fieldBall_boundedDisk T)
    (fieldBall_mono hmR) (fieldBall_mono hmT) (diskBoundary p e) (diskBoundary p f)
    ((n : ℝ) + 1) Q hleft hright
  exact hb.trans (add_le_add
    (ENNReal.toReal_mono (measure_ne_top _ _) (admissible_field_error ha)) le_rfl)

theorem mixedDiskLocalLaw_phases (hF : S43.U6_1a) (p : Bool)
    {R n : ℕ} (hn : n ≤ R) :
    mixedDiskLocalLaw p R n =
      (1 / 2 : ℝ≥0∞) • phaseLocalLaw p false R n +
      (1 / 2 : ℝ≥0∞) • phaseLocalLaw p true R n := by
  rw [mixedDiskLocalLaw, mixedDiskSamples,
    Measure.map_add _ _ (measurable_diskLocalReadout hn),
    Measure.map_smul _ (measurable_diskLocalReadout hn).aemeasurable,
    Measure.map_smul _ (measurable_diskLocalReadout hn).aemeasurable,
    Measure.map_map (measurable_diskLocalReadout hn)
      (measurable_signedDiskSample hF (fieldBall_boundedDisk R).2 _),
    Measure.map_map (measurable_diskLocalReadout hn)
      (measurable_signedDiskSample hF (fieldBall_boundedDisk R).2 _)]
  rfl

theorem jointDiskCauchy_of_stable (hF : S43.U6_1a) (hs : StableDiskCouplings) :
    JointDiskCauchy := by
  intro p n ε hε
  obtain ⟨m, N, hnm, hmN, hN⟩ := hs p ((n : ℝ) + 1) (ε / 4)
    (by positivity) (by positivity)
  have hnm' : n ≤ m := by exact_mod_cast (show (n : ℝ) ≤ m by linarith)
  refine ⟨N, ?_⟩
  intro R hR T hT
  have hmR := hmN.le.trans hR
  have hmT := hmN.le.trans hT
  have hphase (e f : Bool) : tv (phaseLocalLaw p e R n) (phaseLocalLaw p f T n) ≤ ε / 2 := by
    obtain ⟨P, flags, G, ha, hb, hc⟩ := hN R T hR hT e f
    have ha' : AdmissibleDiskPair p e f m R T P flags G := ha
    have hv := phaseLocal_tv_le hF hnm' hmR hmT ha'
    have hgb := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ ε / 4) hb
    have hcb := ENNReal.toReal_le_of_le_ofReal (by positivity : 0 ≤ ε / 4) hc
    change (P (MissingCell p e f ((n : ℝ) + 1) m R T)).toReal ≤ ε / 4 at hcb
    linarith
  haveI (e : Bool) : IsFiniteMeasure (phaseLocalLaw p e R n) := phaseLocalLaw_finite p e R n
  haveI (f : Bool) : IsFiniteMeasure (phaseLocalLaw p f T n) := phaseLocalLaw_finite p f T n
  let μ := mixedDiskLocalLaw p R n
  haveI : IsFiniteMeasure μ := mixedDiskLocalLaw_finite hF p R n
  have hmix (f : Bool) : tv μ (phaseLocalLaw p f T n) ≤ ε / 2 := by
    have hh := tv_half_mixture_le (phaseLocalLaw p false R n)
      (phaseLocalLaw p true R n) (phaseLocalLaw p f T n)
    rw [← mixedDiskLocalLaw_phases hF p (hnm'.trans hmR)] at hh
    dsimp [μ]
    linarith [hphase false f, hphase true f]
  rw [tv_comm, mixedDiskLocalLaw_phases hF p (hnm'.trans hmT)]
  have hh := tv_half_mixture_le (phaseLocalLaw p false T n) (phaseLocalLaw p true T n) μ
  rw [tv_comm (phaseLocalLaw p false T n), tv_comm (phaseLocalLaw p true T n)] at hh
  change tv _ μ < ε
  linarith [hmix false, hmix true]

end CriticalFK.P1022
