import CriticalFK.P206MarkedProjection
import IGBlueprint.Lib.N22_1Factor
import LQGMetric.Field.StandardBorelRange

/-! Reading the quotient harmonic remainder from a buffered exterior
collar. The Gaussian cutoff theorem is used under the auxiliary law,
before either Palm intensity is applied. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P206
open S10 Lib LQGMetric InteractingSLE.GFF

/-- Countably many distribution coordinates with completed measurable
versions give a single Borel reader of the distribution. -/
theorem recovers_field_of_read_pairings
    {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
    {P : Measure Ω} [IsFiniteMeasure P] {R : Ω → A}
    (hR : AEMeasurable R P) {U : Window} {M : Ω → Fld U}
    (h : ∀ φ : Test U, ∃ Y : Ω → ℝ, Measurable[readSigma P R] Y ∧
      (fun x => M x φ) =ᵐ[P] Y) : Recovers P R M := by
  let code (T : Fld U) (j : ℕ × ℕ) := T (distGen U j)
  have hc : Measurable code := measurable_pi_iff.mpr fun j => measurable_distOn_apply _
  let := standardBorelSpace_distOn U
  let : Nonempty (Fld U) := ⟨0⟩
  let e := hc.measurableEmbedding (injective_distOn_pairings U)
  choose Y hY he using fun j : ℕ × ℕ => h (distGen U j)
  let V : Ω → Fld U := fun x => e.invFun (fun j => Y j x)
  have hV : Measurable[readSigma P R] V := by
    letI : MeasurableSpace Ω := readSigma P R
    exact e.measurable_invFun.comp (measurable_pi_iff.mpr hY)
  have hMV : M =ᵐ[P] V := by
    filter_upwards [ae_all_iff.mpr he] with x hx
    have hcode : (fun j => Y j x) = code (M x) := funext fun j => (hx j).symm
    change M x = e.invFun (fun j => Y j x)
    rw [hcode, e.leftInverse_invFun]
  obtain ⟨D, hD, hDe⟩ := N22_1.factor_known hR
    (hV.mono (N30_2Ker.readSigma_le R) le_rfl).aemeasurable
    (fun E hE => ⟨V ⁻¹' E, hV hE, ae_of_all _ fun _ => Iff.rfl⟩)
  exact ⟨hR, D, hD, (hMV.trans hDe).symm⟩

/-- A collar with positive buffer reads the full quotient Markov remainder.
The small exterior open set supplies the phase anchor for the cutoff. -/
theorem auxiliary_remainder_local_decoder
    {U O O' : Window} (hU : ZBAdmissible U) {ε : ℝ} (hε : 0 < ε)
    (hbuffer : Metric.thickening ε (points U)ᶜ ⊆ points O)
    (hO' : (points O').Nonempty) (hO'O : O' ≤ O)
    (hO'U : Disjoint (points O') (closure (points U)))
    (G : PlaneField → PlaneField) (hG : Measurable G)
    (hnoise : IsZBGFFExtOn U ⊤ (fun J : AuxiliaryField => G J.rep) auxiliaryLaw)
    (hzero : ∀ᵐ J ∂auxiliaryLaw,
      restrictDist (outsideOpens U ⊤) (G J.rep) = 0)
    (hind : IndepFun (fun J : AuxiliaryField => G J.rep)
      (fun J => reduceField commonPeriod (J.rep - G J.rep)) auxiliaryLaw)
    (hharm : ∀ᵐ J ∂auxiliaryLaw, HarmonicDist (J.rep - G J.rep) (points U)) :
    ∃ D : LocalAuxiliaryField O → AuxiliaryField, Measurable D ∧
      ∀ᵐ J ∂auxiliaryLaw,
        D (localField O J) = reduceField commonPeriod (J.rep - G J.rep) := by
  let : Fact (points O).Nonempty := ⟨hO'.mono hO'O⟩
  have hh := auxiliary_rep_law
  let H := hh.1.mk (fun J : AuxiliaryField => J.rep)
  have he : (fun J : AuxiliaryField => J.rep) =ᵐ[auxiliaryLaw] H := hh.1.ae_eq_mk
  have hp : IndepFun (fun J : AuxiliaryField => G J.rep)
      (fun J => (Gauge.turns commonPeriod).pin (H J - G J.rep)) auxiliaryLaw := by
    have hi := hind.comp measurable_id (N21_2Fin.measurable_rep commonPeriod_pos)
    apply hi.congr Filter.EventuallyEq.rfl
    filter_upwards [he] with J hJ
    change (reduceField commonPeriod (J.rep - G J.rep)).rep =
      (reduceField commonPeriod (H J - G J.rep)).rep
    rw [hJ]
  have hh' : ∀ᵐ J ∂auxiliaryLaw, HarmonicDist (H J - G J.rep) (points U) := by
    filter_upwards [he, hharm] with J hJ hH
    rwa [← hJ]
  have hcoords := N25_1.plane_markovCompl_measurable_of_thickening
    commonPeriod_pos hU hε hbuffer hO' hO'O hO'U hh hnoise hzero hp hh'
  let R := fun J : AuxiliaryField => (Gauge.turns commonPeriod).localize O (H J)
  have hR : Measurable R :=
    (N25_2Pin.measurable_pin_turns (hO'.mono hO'O) commonPeriod_pos).comp
      ((N25_2.measurable_restrictField le_top).comp hh.1.measurable_mk)
  obtain ⟨_, F, hF, hFe⟩ := recovers_field_of_read_pairings hR.aemeasurable hcoords
  refine ⟨fun A => reduceField commonPeriod (F A.rep),
    (N21_2Fin.measurable_reduce commonPeriod).comp
      (hF.comp (N21_2Fin.measurable_rep commonPeriod_pos)), ?_⟩
  filter_upwards [he, hFe] with J hJ hFJ
  have hloc : R J = (localField O J).rep := by
    change (Gauge.turns commonPeriod).localize O (H J) = _
    rw [← hJ]
    rfl
  change reduceField commonPeriod (F (localField O J).rep) = _
  rw [← hloc, hFJ]
  change reduceField commonPeriod
    (reduceField commonPeriod (H J - G J.rep)).rep = _
  rw [N21_2Fin.reduce_rep commonPeriod_pos, ← hJ]

end CriticalFK.P206
