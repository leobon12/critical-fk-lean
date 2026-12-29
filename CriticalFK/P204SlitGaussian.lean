import CriticalFK.P204HalfTransport
import IGBlueprint.Lib.N26_1FinField

/-! The unconditioned Gaussian field in the slit chart. All assertions are
on field laws and test pairings, including charts whose image contains infinity. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology LQGMetric IGBlueprint

namespace CriticalFK.P204
open S10

theorem halfChart_measurable {f : SphereMap} {V : Region}
    (hf : Extended f half V) (U : Window) (hU : points U = pt ⁻¹' V)
    (c : ℝ) : Measurable (pullAdd U (halfCoord f) (fun _ => c) : HField → Fld U) := by
  obtain ⟨P, _, he, _, _⟩ := halfChart_test_transport hf U hU c
  apply Lib.N25_2.measurable_fld_iff.2
  intro φ
  simp only [he]
  exact (measurable_distOn_apply (P φ)).add_const _

theorem cis_add_const (x c : ℝ) : cis (x + c) = cis x * cis c := by
  simp only [Lib.N26_1Fin.cis_eq_exp, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem charGaussian_add_const (m v c : ℝ) :
    charGaussian (m + c) v = charGaussian m v * cis c := by
  rw [charGaussian, charGaussian, Lib.N26_1Fin.cis_eq_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem halfChart_gff_law {f : SphereMap} {V : Region}
    (hf : Extended f half V) (U : Window) (hU : points U = pt ⁻¹' V)
    (hadm : ZBAdmissible U) {m : ℂ → ℝ} (hm : ContinuousOn m H) (c : ℝ) :
    (gffLaw hWin m).map (pullAdd U (halfCoord f) (fun _ => c)) =
      gffLaw U (fun z => m (halfCoord f z) + c) := by
  have hloc : LocallyIntegrableOn m (points hWin) :=
    hm.locallyIntegrableOn hWin.isOpen.measurableSet
  have hG := Lib.N25_2.gff_gffLaw Lib.N7_1F.hWin_adm hloc
  have : IsProbabilityMeasure (gffLaw hWin m) := hG.1
  have hd : ContinuousOn (halfCoord f) (points U) := hU ▸ (halfCoord_diff hf).continuousOn
  have hmap : MapsTo (halfCoord f) (points U) H := fun z hz =>
    (halfCoord_spec hf (show z ∈ pt ⁻¹' V by rw [← hU]; exact hz)).1
  have hcomp : ContinuousOn (fun z => m (halfCoord f z)) (points U) := hm.comp hd hmap
  have hmc : LocallyIntegrableOn (fun z => m (halfCoord f z) + c) (points U) :=
    (hcomp.add continuousOn_const).locallyIntegrableOn U.isOpen.measurableSet
  apply Lib.N9_5Fin.gff_eq hadm hmc
  apply Lib.N26_1Fin.gff_of_char hadm hmc (halfChart_measurable hf U hU c)
  intro φ
  obtain ⟨P, _, he, hi, hv⟩ := halfChart_test_transport hf U hU c
  have hmean : (∫ z, (m (halfCoord f z) + c) * φ z) =
      (∫ w, m w * P φ w) + c * mass φ := by
    simp_rw [add_mul]
    rw [integral_add (Lib.N4_6FieldCompose.integrable_mul_test hcomp φ)
      (Lib.N4_6FieldCompose.integrable_mul_test continuousOn_const φ),
      integral_const_mul, hi]
    rfl
  simp_rw [he, cis_add_const]
  have hchar := Lib.N26_1Fin.gff_char Lib.N7_1F.hWin_adm hG (P φ)
  simp only [id_eq] at hchar
  change (∫ h, cis (h (P φ)) ∂gffLaw hWin m) =
    charGaussian (∫ z, m z * P φ z) (greenCov H (P φ) (P φ)) at hchar
  rw [hv] at hchar
  rw [integral_mul_const, hchar, hmean, charGaussian_add_const]

theorem slitMean_adj {a : ArcData} (ha : a.arc.Simple) :
    EqOn (fun z => (Word.adjacent 0 0).mean 4 (halfCoord (slitChart a.arc) z) +
      integerHeight a.level) (slitMean a) (points (slitWindow a.arc)) := by
  intro z hz
  have hf := (slitChart_spec_of_simple ha).1
  have hz' : z ∈ pt ⁻¹' a.arc.traceᶜ := by
    rw [slitWindow_points] at hz
    exact hz
  change (Word.adjacent 0 0).mean 4 (halfCoord (slitChart a.arc) z) +
    integerHeight a.level = slitMean a z
  rw [Lib.N9_5Fin.mean_adj 4 0 0 (halfCoord_spec hf hz').1,
    Lib.N9_5Fin.two, slitMean_eq]
  have hlam : lam 4 = heightGap := by
    norm_num [lam, InteractingSLE.sleLambda, heightGap]
  rw [hlam]
  unfold heightGap
  field_simp
  ring

/-- The SLE4 field transported through the slit chart has precisely the
Gaussian law required in HF7. -/
theorem slit_gff_law {a : ArcData} (ha : a.arc.Simple) :
    ((Word.adjacent 0 0).field 4).map
        (pullAdd (slitWindow a.arc) (halfCoord (slitChart a.arc))
          (fun _ => integerHeight a.level)) =
      gffLaw (slitWindow a.arc) (slitMean a) := by
  have hf := (slitChart_spec_of_simple ha).1
  have hU : points (slitWindow a.arc) = pt ⁻¹' a.arc.traceᶜ := slitWindow_points a.arc
  have hm : ContinuousOn ((Word.adjacent 0 0).mean 4) H :=
    fun z hz => ((Lib.N7_1F.mean_spec 4 (Word.adjacent 0 0)).1 z hz).1.continuousAt.continuousWithinAt
  exact (halfChart_gff_law hf _ hU (slitWindow_admissible ha) hm _).trans
    (Lib.N15_6.gffLaw_congr (fun z hz => slitMean_adj ha hz))

end CriticalFK.P204
