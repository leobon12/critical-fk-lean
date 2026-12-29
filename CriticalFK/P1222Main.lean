import CriticalFK.P1092Plan
import CriticalFK.P1150Reduce
import CriticalFK.P1222Kernel

/-! P1222: `P1092.Gap3`. The retained flag is read from the erased fields, the
joint exterior record from them and the fresh noise off `D`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory TopologicalSpace IGBlueprint
open LQGMetric InteractingSLE.GFF
open scoped Classical ENNReal
namespace CriticalFK.P1222
open P201 (gv adm)
open P801 (StableWindow exteriorRecord HarmonicMean FullRecordOn InteriorMarkov)
open P1022 (DiskPair)
open S10 (commonPeriod)
open P203 P1092 Lib.N25_2

/-- The tests on `D` which detect harmonicity. -/
def lapj (D : Window) (j : ℕ × ℕ) : Test D := MarkovHarm.cmTestOn (MarkovAsm.toZs (distGen D j))

theorem harm_iff {D : Window} {g : Fld D} : HarmonicMean D g ↔ ∀ j, g (lapj D j) = 0 := by
  constructor
  · rintro ⟨v, hv, hg⟩ j
    rw [hg]
    exact HarmLoc.integral_mul_cmTest_of_harmonic D.isOpen hv _
      (MarkovAsm.toZs (distGen D j)).2.2.2
  · intro h
    exact exists_harmonic_of_distGen g h

theorem incl_incl {D A M : Window} (h1 : D ≤ A) (h2 : A ≤ M) (φ : Test D) :
    testIncl A M (testIncl D A φ) = testIncl D M φ := by
  ext z
  rw [coe_testIncl h2, coe_testIncl h1, coe_testIncl (h1.trans h2)]

theorem harm_kill {D A M : Window} (hDA : D ≤ A) (hAM : A ≤ M) {T : Fld M}
    (h : ∃ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (A : Set ℂ) ∧
      ∀ φ : Test A, restrictDist A T φ = ∫ x, g x * φ x) (j : ℕ × ℕ) :
    T (testIncl D M (lapj D j)) = 0 := by
  obtain ⟨g, hg, h⟩ := h
  have h1 := h (testIncl D A (lapj D j))
  rw [restrictDist_apply, incl_incl hDA hAM, coe_testIncl hDA] at h1
  rw [h1]
  exact HarmLoc.integral_mul_cmTest_of_harmonic D.isOpen (hg.mono hDA) _
    (MarkovAsm.toZs (distGen D j)).2.2.2

theorem const_apply (U : Window) (c : ℝ) (φ : Test U) :
    regular U (fun _ => c) φ = ∫ z, c * φ z :=
  regular_apply ((continuous_const.locallyIntegrable).locallyIntegrableOn _) φ

/-- The final readout as a function of the old pair and a full field. -/
def rd (p e f : Bool) (n R T : ℕ) (hR : n + 1 ≤ R) (hT : n + 1 ≤ T)
    (x : DiskPair R T × Fld (fieldBall (max R T))) : DiskPair R T :=
  resampleReadout p e f n R T hR hT
    (x.1, interiorProjection n (max R T) (hR.trans (le_max_left R T)) x.2)

theorem rd_meas (p e f : Bool) (n R T : ℕ) (hR : n + 1 ≤ R) (hT : n + 1 ≤ T) :
    Measurable (rd p e f n R T hR hT) :=
  (measurable_resampleReadout p e f n R T hR hT).comp
    (measurable_fst.prodMk ((measurable_interiorProjection _ _ _).comp measurable_snd))

theorem law_eq (p e f : Bool) (n R T : ℕ) (hR : n + 1 ≤ R) (hT : n + 1 ≤ T)
    (P : Measure (DiskPair R T)) [IsProbabilityMeasure P] :
    resampledLaw p e f n R T hR hT P =
      (P.prod (gffLaw (fieldBall (max R T)) fun _ => 0)).map (rd p e f n R T hR hT) := by
  have : IsProbabilityMeasure (gffLaw (fieldBall (max R T)) fun _ => 0) :=
    isProbabilityMeasure_gffLaw (fieldBall_admissible _) locallyIntegrableOn_zero
  have hm := measurable_interiorProjection n (max R T) (hR.trans (le_max_left R T))
  have h1 := Measure.map_prod_map P (gffLaw (fieldBall (max R T)) fun _ => 0) measurable_id hm
  rw [Measure.map_id] at h1
  rw [resampledLaw, freshNoise, h1,
    Measure.map_map (measurable_resampleReadout p e f n R T hR hT) (measurable_id.prodMap hm)]
  rfl

section
variable (p e f : Bool) (n R T : ℕ) (hR : n + 1 ≤ R) (hT : n + 1 ≤ T)

theorem rd_fst (x : DiskPair R T × Fld (fieldBall (max R T))) (φ : Test (fieldBall R)) :
    (rd p e f n R T hR hT x).1 φ = erasedField (diskBoundary p e) n R hR x.1.1 φ +
      interiorProjection n (max R T) (hR.trans (le_max_left R T)) x.2
        (testIncl (fieldBall R) (fieldBall (max R T)) φ) := by
  show erasedField (diskBoundary p e) n R hR x.1.1 φ + restrictField (fieldBall R) _ φ = _
  rw [restrictField_eq (fieldBall_mono (le_max_left R T)), restrictDist_apply]

theorem rd_snd (x : DiskPair R T × Fld (fieldBall (max R T))) (φ : Test (fieldBall T)) :
    (rd p e f n R T hR hT x).2 φ = erasedField (diskBoundary p f) n T hT x.1.2 φ +
      interiorProjection n (max R T) (hR.trans (le_max_left R T)) x.2
        (testIncl (fieldBall T) (fieldBall (max R T)) φ) := by
  show erasedField (diskBoundary p f) n T hT x.1.2 φ + restrictField (fieldBall T) _ φ = _
  rw [restrictField_eq (fieldBall_mono (le_max_right R T)), restrictDist_apply]

theorem congr_add {U : Window} (r : ℝ) (g k w : Fld U) :
    fieldCongr r (g + w) (k + w) ↔ fieldCongr r g k := by
  unfold fieldCongr shift
  refine exists_congr fun j => ⟨fun h => ?_, fun h => ?_⟩
  · have : k + w = (g + regular U fun _ => (j : ℝ) * r) + w := by rw [h]; abel
    exact add_right_cancel this
  · rw [h]; abel

/-- The output agreement is agreement of the erased fields. -/
theorem flag_iff (x : DiskPair R T × Fld (fieldBall (max R T))) :
    rd p e f n R T hR hT x ∈ FieldAgreement n R T ↔
      (erasedField (diskBoundary p e) n R hR x.1.1, erasedField (diskBoundary p f) n T hT x.1.2) ∈
        FieldAgreement n R T := by
  have hnR : fieldBall n ≤ fieldBall R := fieldBall_mono (by omega)
  have hnT : fieldBall n ≤ fieldBall T := fieldBall_mono (by omega)
  let w : Fld (fieldBall n) := restrictDist (fieldBall n)
    (interiorProjection n (max R T) (hR.trans (le_max_left R T)) x.2)
  have e1 : restrictField (fieldBall n) (rd p e f n R T hR hT x).1 =
      restrictField (fieldBall n) (erasedField (diskBoundary p e) n R hR x.1.1) + w := by
    ext φ
    rw [restrictField_eq hnR, restrictField_eq hnR, restrictDist_apply, rd_fst,
      incl_incl hnR (fieldBall_mono (le_max_left R T))]
    rfl
  have e2 : restrictField (fieldBall n) (rd p e f n R T hR hT x).2 =
      restrictField (fieldBall n) (erasedField (diskBoundary p f) n T hT x.1.2) + w := by
    ext φ
    rw [restrictField_eq hnT, restrictField_eq hnT, restrictDist_apply, rd_snd,
      incl_incl hnT (fieldBall_mono (le_max_right R T))]
    rfl
  show reduceField commonPeriod _ = reduceField commonPeriod _ ↔
    reduceField commonPeriod _ = reduceField commonPeriod _
  rw [e1, e2, Lib.N21_2Fin.reduce_eq_iff, Lib.N21_2Fin.reduce_eq_iff, congr_add]

/-- What the record can see: the old pair and the fresh noise off `D`. -/
def seen (D : Window) (x : DiskPair R T × Fld (fieldBall (max R T))) :
    DiskPair R T × ({η : Test (fieldBall (max R T)) // Off D η} → ℝ) :=
  (x.1, fun η => interiorProjection n (max R T) (hR.trans (le_max_left R T)) x.2 η.1)

theorem seen_meas (D : Window) : Measurable (seen n R T hR D) :=
  measurable_fst.prodMk (measurable_pi_iff.2 fun η => (measurable_distOn_apply η.1).comp
    ((measurable_interiorProjection _ _ _).comp measurable_snd))

/-- The joint exterior record with the flag. -/
@[reducible] def rec3 (D : Window) : MeasurableSpace (DiskPair R T) :=
  agreementFlags n R T ⊔ exteriorRecord (fieldBall R) D Prod.fst ⊔
    exteriorRecord (fieldBall T) D Prod.snd

include hR hT in
theorem rec3_le (D : Window) :
    rec3 n R T D ≤ (Prod.instMeasurableSpace : MeasurableSpace (DiskPair R T)) :=
  sup_le (sup_le (agreementFlags_le (by omega) (by omega))
    (P1150.exterior_le _ D measurable_fst)) (P1150.exterior_le _ D measurable_snd)

/-- The sigma-algebra of `seen`. -/
@[reducible] def seenS (D : Window) :
    MeasurableSpace (DiskPair R T × Fld (fieldBall (max R T))) :=
  MeasurableSpace.comap (seen n R T hR D) inferInstance

theorem rec3_seen (D : Window) : MeasurableSpace.comap (rd p e f n R T hR hT) (rec3 n R T D) ≤
    seenS n R T hR D := by
  have h0 : Measurable[seenS n R T hR D] (seen n R T hR D) := comap_measurable _
  have h1 : Measurable[seenS n R T hR D]
      (fun x : DiskPair R T × Fld (fieldBall (max R T)) => x.1) :=
    (measurable_fst (α := DiskPair R T)
      (β := {η : Test (fieldBall (max R T)) // Off D η} → ℝ)).comp h0
  have h2 : ∀ {η : Test (fieldBall (max R T))}, Off D η → Measurable[seenS n R T hR D]
      (fun x : DiskPair R T × Fld (fieldBall (max R T)) =>
        interiorProjection n (max R T) (hR.trans (le_max_left R T)) x.2 η) := fun {η} h =>
    ((measurable_pi_apply (⟨η, h⟩ : {η : Test (fieldBall (max R T)) // Off D η})).comp
      (measurable_snd (α := DiskPair R T)
        (β := {η : Test (fieldBall (max R T)) // Off D η} → ℝ))).comp h0
  simp only [MeasurableSpace.comap_sup]
  refine sup_le (sup_le ?_ ?_) ?_
  · rw [agreementFlags, MeasurableSpace.comap_generateFrom]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨_, rfl, rfl⟩
    have hm : Measurable fun q : DiskPair R T => (erasedField (diskBoundary p e) n R hR q.1,
        erasedField (diskBoundary p f) n T hT q.2) :=
      ((measurable_erasedField _ _ _ _).comp measurable_fst).prodMk
        ((measurable_erasedField _ _ _ _).comp measurable_snd)
    have h3 := h1 (hm (measurable_fieldAgreement (n := n) (R := R) (T := T) (by omega) (by omega)))
    convert h3 using 1
    ext x
    exact flag_iff p e f n R T hR hT x
  · rw [exteriorRecord, MeasurableSpace.comap_iSup]
    refine iSup_le fun φ => ?_
    split_ifs with hφ
    · rw [MeasurableSpace.comap_comp]
      refine Measurable.comap_le ?_
      have h4 : Measurable[seenS n R T hR D] (fun x : DiskPair R T × Fld (fieldBall (max R T)) =>
        erasedField (diskBoundary p e) n R hR x.1.1 φ +
        interiorProjection n (max R T) (hR.trans (le_max_left R T)) x.2
          (testIncl (fieldBall R) (fieldBall (max R T)) φ)) :=
        Measurable.add (((measurable_distOn_apply φ).comp
        ((measurable_erasedField _ _ _ _).comp measurable_fst)).comp h1)
        (h2 (incl_off (fieldBall_mono (le_max_left R T)) hφ))
      exact (funext fun x => (rd_fst p e f n R T hR hT x φ).symm :
        _ = (fun q : DiskPair R T => q.1 φ) ∘ rd p e f n R T hR hT) ▸ h4
    · simp
  · rw [exteriorRecord, MeasurableSpace.comap_iSup]
    refine iSup_le fun φ => ?_
    split_ifs with hφ
    · rw [MeasurableSpace.comap_comp]
      refine Measurable.comap_le ?_
      have h4 : Measurable[seenS n R T hR D] (fun x : DiskPair R T × Fld (fieldBall (max R T)) =>
        erasedField (diskBoundary p f) n T hT x.1.2 φ +
        interiorProjection n (max R T) (hR.trans (le_max_left R T)) x.2
          (testIncl (fieldBall T) (fieldBall (max R T)) φ)) :=
        Measurable.add (((measurable_distOn_apply φ).comp
        ((measurable_erasedField _ _ _ _).comp measurable_snd)).comp h1)
        (h2 (incl_off (fieldBall_mono (le_max_right R T)) hφ))
      exact (funext fun x => (rd_snd p e f n R T hR hT x φ).symm :
        _ = (fun q : DiskPair R T => q.2 φ) ∘ rd p e f n R T hR hT) ▸ h4
    · simp

end
end CriticalFK.P1222
