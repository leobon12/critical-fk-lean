import CriticalFK.P621Plan
import CriticalFK.P758Geo
import CriticalFK.P758Sample
import CriticalFK.P758Meas
import CriticalFK.P601
import CriticalFK.P796Length

/-! P758: **the Borel set of the marked disks which are recovered from their code** (`P621.Gap1`).
A disk state is divided by its perimeter; the state of length one has to lie in one Borel set `S` of good states, full for `diskLaw 2 1`.
Hence one set serves all perimeters. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P758
open S04 S49
attribute [local irreducible] chg P607.centered P607.pointField

/-- One Borel set of good states of length one. -/
theorem exists_good : ∃ S : Set DiskState, MeasurableSet S ∧ (∀ D ∈ S, Good D) ∧ ∀ᵐ D ∂diskLaw 2 1, D ∈ S := by
  refine ⟨(toMeasurable (diskLaw 2 1) {D | ¬ Good D})ᶜ, (measurableSet_toMeasurable _ _).compl, fun D hD => ?_, ?_⟩
  · by_contra h
    exact hD (subset_toMeasurable _ _ h)
  · refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [measure_toMeasurable]
    exact ae_iff.1 ae_good

theorem discOf_half (d : DiskState × ℂ) (hz : ‖d.2‖ < 1) :
    discOf 2 d = chg 2 pWin (half d.2) (chg 2 hWin Complex.log d.1.1) := by
  rw [chg_comp 2 S06P9.conf_log (conf_half hz)]; rfl

theorem discOf_resc (D : DiskState) {z : ℂ} (hz : ‖z‖ < 1) (c : ℝ) :
    discOf 2 (P230.resc c D, z) = IGBlueprint.shift (discOf 2 (D, z)) c :=
  S08J.chg_shift (P601.conf_discChart ⟨z, hz⟩) D.1 c

/-- The boundary length seen from the mark of a good state. -/
theorem good_circle {D : DiskState} (H : Good D) {z : ℂ} (hz : ‖z‖ < 1) : CircleLength (circleLen 2 (discOf 2 (D, z))) 1 := by
  refine P601.circle_pull (P607.fromPoint z hz) (P625.length_supported _) ?_ H.2.1
  rw [show autMap (P607.fromPoint z hz) = rootMap z from funext (P607.fromPoint_map hz)]
  exact (P601.critical_chart_state (d := (D, z)) H.1 hz).1

/-- The state divided by its perimeter. -/
def unit (D : DiskState) : DiskState := P230.resc (-Real.log (len D)) D

theorem measurable_unit : Measurable unit :=
  measurable_resc_joint.comp ((Real.measurable_log.comp measurable_len).neg.prodMk measurable_id)

theorem unit_back (D : DiskState) : P230.resc (Real.log (len D)) (unit D) = D := by
  unfold unit; rw [P230.resc_resc, neg_add_cancel, P230.resc_zero]

/-- The carrier. -/
def carrier (S : Set DiskState) : Set (DiskState × ℂ) := {d | ‖d.2‖ < 1 ∧ 0 < len d.1 ∧ unit d.1 ∈ S}

theorem measurableSet_carrier {S : Set DiskState} (mS : MeasurableSet S) : MeasurableSet (carrier S) :=
  (measurableSet_lt measurable_snd.norm measurable_const).inter
    ((measurableSet_lt measurable_const (measurable_len.comp measurable_fst)).inter ((measurable_unit.comp measurable_fst) mS))

variable {S : Set DiskState}

theorem carrier_disc {d : DiskState × ℂ} (hd : d ∈ carrier S) :
    discOf 2 d = IGBlueprint.shift (discOf 2 (unit d.1, d.2)) (Real.log (len d.1)) := by
  rw [← discOf_resc _ hd.1, unit_back]

theorem carrier_circle (hS : ∀ D ∈ S, Good D) {d : DiskState × ℂ} (hd : d ∈ carrier S) :
    CircleLength (circleLen 2 (discOf 2 d)) (len d.1) := by
  rw [carrier_disc hd, P796.circleLen_shift zero_lt_one]
  have h := P470.circle_smul (good_circle (hS _ hd.2.2) hd.1) (Real.log (len d.1))
  have e : Real.exp (Real.log (len d.1)) * 1 = len d.1 := by rw [mul_one, Real.exp_log hd.2.1]
  rwa [e] at h

/-- The far end is the label of the code. -/
theorem carrier_label (hS : ∀ D ∈ S, Good D) {d : DiskState × ℂ} (hd : d ∈ carrier S) :
    label 2 (P621.diskCode d).2 (P621.diskCode d).1 = farEnd d.2 :=
  label_turn hd.2.1 (carrier_circle hS hd) (farEnd_norm hd.1)

theorem carrier_inj (hS : ∀ D ∈ S, Good D) : InjOn P621.diskCode (carrier S) := by
  intro d hd d' hd' h
  have h2 : discOf 2 d = discOf 2 d' := congrArg Prod.snd h
  have hf : farEnd d.2 = farEnd d'.2 := by rw [← carrier_label hS hd, ← carrier_label hS hd', h]
  have hl : len d.1 = len d'.1 := by
    have a := (carrier_circle hS hd).2.1
    have b := (carrier_circle hS hd').2.1
    rw [h2, b] at a
    exact ((ENNReal.ofReal_eq_ofReal_iff hd'.2.1.le hd.2.1.le).1 a).symm
  have h3 : discOf 2 (unit d.1, d.2) = discOf 2 (unit d'.1, d'.2) := by
    have a := carrier_disc hd
    rw [h2, carrier_disc hd', ← hl] at a
    have b := congrArg (fun k => IGBlueprint.shift k (-Real.log (len d.1))) a
    simp only [P796.shift_back] at b
    exact b.symm
  have g := hS _ hd.2.2
  have g' := hS _ hd'.2.2
  rw [discOf_half (unit d.1, d.2) hd.1, discOf_half (unit d'.1, d'.2) hd'.1] at h3
  obtain ⟨hz, hH⟩ := rigid hd.1 hd'.1 hf g.2.2.1 g'.2.2.1 g.2.2.2 g'.2.2.2 h3
  have hK : (unit d.1).1 = (unit d'.1).1 := by
    have h := congrArg (chg 2 quantumStrip Complex.exp) hH
    exact (S06P9.toStrip_ofStrip 2 _).symm.trans (h.trans (S06P9.toStrip_ofStrip 2 _))
  have hu : unit d.1 = unit d'.1 := by rw [g.1.1, g'.1.1, hK]
  refine Prod.ext ?_ hz
  rw [← unit_back d.1, ← unit_back d'.1, hu, hl]

theorem carrier_full (mS : MeasurableSet S) (h1 : ∀ᵐ D ∂diskLaw 2 1, D ∈ S) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ d ∂markedDisk 2 l, d ∈ carrier S := by
  have e : diskLaw 2 l = (diskLaw 2 1).map (P230.resc (Real.log l)) := by
    have h := P230.criticalDisk_resc P430.disk_limit one_pos (Real.log l)
    rwa [Real.exp_log hl, mul_one] at h
  have h2 : ∀ᵐ D ∂diskLaw 2 l, P230.resc (-Real.log l) D ∈ S := by
    rw [e, ae_map_iff (P230.measurable_resc _).aemeasurable (P230.measurable_resc _ mS)]
    filter_upwards [h1] with D hD
    rwa [P230.resc_resc, add_neg_cancel, P230.resc_zero]
  have h3 : ∀ᵐ D ∂diskLaw 2 l, 0 < len D ∧ unit D ∈ S := by
    filter_upwards [h2, (P430.disk_limit l hl).2.1] with D hD hC
    have hm : len D = l := by unfold len; rw [hC.1.2.1, ENNReal.toReal_ofReal hl.le]
    unfold unit
    rw [hm]; exact ⟨hl, hD⟩
  filter_upwards [P607.markedDisk_inside hl, P601.marked_lift h3] with d a b
  exact ⟨a, b⟩

theorem marked_ne_zero : markedDisk 2 1 ≠ 0 := fun h => by
  have h1 := (P601.E1_gauge_of 1 one_pos).1
  unfold gaugeMass discLaw at h1
  rw [h, Measure.map_zero, lintegral_zero_measure] at h1
  exact lt_irrefl _ h1

/-- **The common Borel set of the canonical strip states.** -/
theorem Gap1_of : CriticalFK.P621.Gap1 := by
  obtain ⟨S, mS, hS, h1⟩ := exists_good
  have hm : Measurable fun d : carrier S => P621.diskCode d.1 := by
    have e : (fun d : carrier S => P621.diskCode d.1) = fun d => code d.1 :=
      funext fun d => code_eq d.2.1 (carrier_circle hS d.2)
    rw [e]; exact measurable_code.comp measurable_subtype_coe
  have hn : (carrier S).Nonempty := by
    have := ae_neBot.2 marked_ne_zero
    exact (carrier_full mS h1 one_pos).exists
  exact ⟨{ carrier := carrier S
           measurableSet_carrier := measurableSet_carrier mS
           nonempty_carrier := hn
           measurable_code := hm
           injective_code := carrier_inj hS
           full := fun l hl => carrier_full mS h1 hl
           correct := fun d hd => ⟨hd.1, by rw [carrier_label hS hd]; exact farEnd_root hd.1⟩ }⟩

#print axioms Gap1_of
end CriticalFK.P758
