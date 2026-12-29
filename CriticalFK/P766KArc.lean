import CriticalFK.P766JVals
import CriticalFK.P733
import CriticalFK.P470Corr
import CriticalFK.P469Outer
import CriticalFK.P114Scale
import CriticalFK.P475Area

/-! P766: a critical disk read in a half-plane chart `θ ∘ cayley`: the lengths of the arcs of its boundary are lengths on the real line. The chart of
the parent disk and the charts of the cells are of this kind. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P766.K
open S04 (DiskAut autMap diskState)
open S05 (MarkedD unitField parentChart)
open MoT.Anc6 (ofStrip toStrip)
open P470 (Fine FineD LM)
open P88 (moved autI)
open P114 (pp)
open J (arcL)

/-- Length on the real line, as a number. -/
abbrev mL (h : HField) (B : Set ℝ) : ℝ := (S41.lenM 2 h B).toReal

/-- The disk `D` has in the chart `θ ∘ cayley` the field `h`. -/
structure Seen (D : S04.DiskState) (θ : DiskAut) (h : HField) : Prop where
  fine : Fine h
  len : (D.2.2 : Measure ℂ) = (LM h).map (autMap θ)

theorem seen_of {D : S04.DiskState} (hD : D = diskState 2 D.1) (hF : FineD D) {θ : DiskAut} {h : HField}
    (e : toStrip 2 (moved 2 (autI θ) h) = D.1) : Seen D θ h := by
  have e1 : ofStrip 2 D.1 = moved 2 (autI θ) h := by rw [← e, S06P9.ofStrip_toStrip]
  have h1 : Fine (moved 2 (autI θ) h) := e1 ▸ hF
  have hf : Fine h := (P470.fine_moved _ _).1 h1
  refine ⟨hf, ?_⟩
  rw [hD]
  show ((diskState 2 D.1).2.2 : Measure ℂ) = _
  rw [P470.state_len hF, e1, hf.rim.cov', P88.autI_autI]

section Line
variable {h : HField} (hf : Fine h)
include hf

theorem LM_circle : LM h S04.boundaryCircleᶜ = 0 := hf.circ.2.1

theorem fin_LM : IsFiniteMeasure (LM h) := P91.CircleLength.finite hf.circ.2

theorem fin_lenM : IsFiniteMeasure (S41.lenM 2 h) := by
  have := fin_LM hf
  refine ⟨?_⟩
  have e : LM h univ = S41.lenM 2 h univ := by
    show (S04.halfLength 2 h).map P91.bd univ = _
    rw [Measure.map_apply P91.measurable_bd MeasurableSet.univ, preimage_univ]; rfl
  rw [← e]; exact measure_lt_top _ _

theorem LM_bd {B : Set ℂ} (hB : MeasurableSet B) : LM h B = S41.lenM 2 h (P91.bd ⁻¹' B) :=
  Measure.map_apply P91.measurable_bd hB

theorem no_atom (x : ℝ) : S41.lenM 2 h {x} = 0 := by
  refine measure_mono_null (t := P91.bd ⁻¹' {P91.bd x}) (by simp) ?_
  rw [← LM_bd hf (measurableSet_singleton _)]
  exact hf.circ.2.2.2.1 _

theorem LM_pp {B : Set ℝ} (hB : MeasurableSet B) : LM h (pp 1 '' B) = S41.lenM 2 h B := by
  have hi : Function.Injective (pp 1) := fun x y e => P114.pp_inj (by simp) e
  rw [LM_bd hf (hB.image_of_continuousOn_injOn (P114.pp_cont 1).continuousOn hi.injOn)]
  refine measure_congr (Filter.eventuallyEqSet_iff.2 ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (no_atom hf 0)] with x hx
  have e : P91.bd x = pp 1 x := by rw [P91.bd_ne (by simpa using hx)]; simp [P114.pp]
  change P91.bd x ∈ pp 1 '' B ↔ x ∈ B
  rw [e]; exact hi.mem_set_image

theorem arc_to (u : ℝ) : arcL (LM h) (S04.cayley u) 1 = mL h (Ici u) := by
  have e : S04.cayley (u : ℂ) = pp 1 u := by simp [P114.pp]
  unfold J.arcL S04.arcMeasure mL
  rw [Measure.restrict_apply_univ, e, P114.arc_back (by simp), LM_pp hf measurableSet_Ici]

theorem arc_from (u : ℝ) : arcL (LM h) 1 (S04.cayley u) = mL h (Iio u) := by
  have e : S04.cayley (u : ℂ) = pp 1 u := by simp [P114.pp]
  unfold J.arcL S04.arcMeasure mL
  rw [Measure.restrict_apply_univ, e]
  change (LM h (P114.arc 1 u)).toReal = _
  rw [P114.arc_eq (by simp), insert_eq, ← LM_pp hf measurableSet_Iio]
  congr 1
  refine le_antisymm ((measure_union_le _ _).trans ?_) (measure_mono subset_union_right)
  rw [hf.circ.2.2.2.1, zero_add]

theorem arc_mid {u v : ℝ} (huv : u ≤ v) : arcL (LM h) (S04.cayley u) (S04.cayley v) = mL h (Iio v) - mL h (Iio u) := by
  have := fin_LM hf
  rw [← arc_from hf, ← arc_from hf]
  refine J.arcL_sub (by simp) (P88.cayley_real u) (P88.cayley_real v) ?_
  rcases huv.eq_or_lt with rfl | hlt
  · exact le_rfl
  have k := (P114.turn_lt (t := 1) (by simp)).2 hlt
  simpa [P114.pp] using k.le

end Line

variable {D : S04.DiskState} {θ : DiskAut} {h : HField}

theorem Seen.arc (S : Seen D θ h) {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hne : a ≠ b) :
    arcL (D.2.2 : Measure ℂ) (autMap θ a) (autMap θ b) = arcL (LM h) a b := by
  unfold J.arcL S04.arcMeasure
  rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, S.len, P104.arc_mass θ (LM_circle S.fine) ha hb hne]

theorem Seen.to (S : Seen D θ h) (u : ℝ) : arcL (D.2.2 : Measure ℂ) (autMap θ (S04.cayley u)) (autMap θ 1) = mL h (Ici u) := by
  rw [S.arc (P88.cayley_real u) (by simp) (P88.cayley_ne_one u), arc_to S.fine]

theorem Seen.from (S : Seen D θ h) (u : ℝ) : arcL (D.2.2 : Measure ℂ) (autMap θ 1) (autMap θ (S04.cayley u)) = mL h (Iio u) := by
  rw [S.arc (by simp) (P88.cayley_real u) (P88.cayley_ne_one u).symm, arc_from S.fine]

theorem Seen.mid (S : Seen D θ h) {u v : ℝ} (huv : u < v) :
    arcL (D.2.2 : Measure ℂ) (autMap θ (S04.cayley u)) (autMap θ (S04.cayley v)) = mL h (Iio v) - mL h (Iio u) := by
  have hne : S04.cayley (u : ℂ) ≠ S04.cayley v := fun e => huv.ne (P114.pp_inj (t := 1) (by simp) (by simpa [P114.pp] using e))
  rw [S.arc (P88.cayley_real u) (P88.cayley_real v) hne, arc_mid S.fine huv.le]

theorem Seen.total (S : Seen D θ h) : ((D.2.2 : Measure ℂ) univ).toReal = mL h univ := by
  rw [S.len, Measure.map_apply (P88.measurable_autMap θ) MeasurableSet.univ, preimage_univ, LM_bd S.fine MeasurableSet.univ, preimage_univ]

/-- **The parent disk**: its half-plane field is seen in an automorphism which continues `parentChart` to the boundary. -/
theorem parent_seen {d : MarkedD} (hd : P112.Marks d) (hD : d.1.1 = diskState 2 d.1.1.1) (hF : FineD d.1.1) :
    ∃ θ : DiskAut, (∀ z : ℂ, ‖z‖ ≤ 1 → autMap θ z = P733.cellDisk d id z) ∧
      Seen d.1.1 θ (chg 2 hWin (localCoord (parentChart d)) (unitField 2 d.1.1)) := by
  have hV : P25.V id = H := by
    show localCoord id '' _ = _
    have : EqOn (localCoord id) id H := fun z _ => rfl
    rw [this.image_eq, image_id]
  have hC := P733.cellDisk_cht hd P25.gd_id
  have hU : P114.Ma d '' P25.V id = Metric.ball 0 1 := by rw [hV]; exact (P114.ma_bij hd).image_eq
  have h1 : P112.Cht (P114.Ma d '' P25.V id) (fun z => z) := by
    rw [hU]
    exact ⟨continuousOn_id, differentiableOn_id, bijOn_id _, by rw [closure_ball _ one_ne_zero]; exact image_id _⟩
  obtain ⟨θ, hθ⟩ := P100.chart_aut P733.idA h1 hC (by rw [hU]; exact P104.ball_eq.symm.subset) (by simp [P733.idA_map])
  have hθ' : ∀ z : ℂ, ‖z‖ ≤ 1 → autMap θ z = P733.cellDisk d id z := fun z hz => (hθ z hz).trans (P733.idA_map _)
  refine ⟨θ, hθ', seen_of hD hF ?_⟩
  have e := P733.field_eq (F := fun z => z) hd P25.gd_id hθ' (unitField 2 d.1.1)
    (h := chg 2 hWin (localCoord (parentChart d)) (unitField 2 d.1.1)) (by
      show _ = chg 2 hWin (localCoord id) _
      exact (chg_id 2 _).symm)
  rw [e]
  exact P475.strip_read d.1.1

end CriticalFK.P766.K
