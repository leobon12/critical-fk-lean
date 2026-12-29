import CriticalFK.P1875Defs
import CriticalFK.P1464

/-! P1875: the finite list of caps at scale 1 (as `P1464`): slim convex corridors, and balls around the ends which stick out. First the
outer radius, then the inner one from the metric, then the width of the corridors. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1875
open I01 S17 P373 P1464

theorem band_iff {z : ℂ} : z ∈ P1464.band ↔ z - 10 ∈ H20.band 1 := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    have h : dist p.1 10 > _ ∧ dist p.1 10 < _ := hp
    norm_num [shellGeometry, prototypeShell, dist_eq_norm] at h
    simpa [H20.band] using h
  · intro h
    have h' : 3/4 < ‖z - 10‖ ∧ ‖z - 10‖ < 4 := by simpa [H20.band] using h
    have hz : z ∈ prototypeChart.1 := P546.band.2.2.2 (by
      have : dist z 10 ≤ 4 := by rw [dist_eq_norm]; exact h'.2.le
      simpa [shellGeometry, prototypeShell] using this)
    refine ⟨⟨z, hz⟩, ?_, rfl⟩
    change _ < dist z 10 ∧ dist z 10 < _
    norm_num [shellGeometry, prototypeShell, dist_eq_norm]
    exact h'

/-- The rectangle in cell coordinates. -/
def rec0 (c : ℂ) (d : ℝ) (i : Fin 4) : HalfRectangle := ⟨c - 10, d, i⟩

theorem rec0_mem {c z : ℂ} {d : ℝ} {i : Fin 4} : z - 10 ∈ (rec0 c d i).carrier ↔ z ∈ (HalfRectangle.mk c d i).carrier := by
  simp [mem_carrier, rec0]

theorem rec0_face {c z : ℂ} {d : ℝ} {i : Fin 4} {b : Bool} :
    z - 10 ∈ (rec0 c d i).face b ↔ z ∈ (HalfRectangle.mk c d i).face b := by
  simp [mem_face, mem_carrier, rec0]

theorem carrier_convex (R : HalfRectangle) : Convex ℝ R.carrier := by
  intro x hx y hy a b ha hb hab
  have h := P530.segment_mem hx hy hb (by linarith)
  have e : a • x + b • y = x + (b : ℂ) * (y - x) := by
    obtain rfl : a = 1 - b := by linarith
    simp only [Complex.real_smul]; push_cast; ring
  rw [e]; exact h

theorem exists_unit (i : Fin 4) : ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ (z : ℂ) (s : ℝ), al i (z + s * u) = al i z + s := by
  fin_cases i
  · exact ⟨1, by simp, fun z s => by simp [al]⟩
  · exact ⟨-1, by simp, fun z s => by simp [al, add_comm]⟩
  · exact ⟨Complex.I, by simp, fun z s => by simp [al]⟩
  · exact ⟨-Complex.I, by simp, fun z s => by simp [al, add_comm]⟩

/-- A ball around a point of a face sticks out of a slim neighbourhood of the rectangle. -/
theorem sticks_out {R : HalfRectangle} {b : Bool} {p : ℂ} (hp : p ∈ R.face b) {ρ v : ℝ} (hρ : 0 < ρ) (hv : 0 < v)
    (hvρ : v ≤ ρ / 2) : (Metric.ball p ρ \ closure (Metric.thickening v R.carrier)).Nonempty := by
  obtain ⟨u, hu, hal⟩ := exists_unit R.direction
  set s : ℝ := if b then 3/4 * ρ else -(3/4 * ρ) with hs
  have hsa : |s| = 3/4 * ρ := by
    cases b
    · simp only [hs, Bool.false_eq_true, ite_false, abs_neg]; exact abs_of_pos (by positivity)
    · simp only [hs, ite_true]; exact abs_of_pos (by positivity)
  refine ⟨p + s * u, ?_, fun h => ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, hsa]
    linarith
  · have h1 := Metric.closure_thickening_subset_cthickening _ _ h
    rw [(isCompact_carrier R).cthickening_eq_biUnion_closedBall hv.le] at h1
    obtain ⟨x, hx, hd⟩ := mem_iUnion₂.1 h1
    obtain ⟨x1, x2, -⟩ := mem_carrier.1 hx
    have h2 := (al_dist R.direction R.center (p + s * u) x).trans (Metric.mem_closedBall.1 hd)
    have h3 : al R.direction (p + s * u - R.center) = al R.direction (p - R.center) + s := by
      rw [← hal]; congr 1; ring
    rw [h3, (mem_face.1 hp).2] at h2
    have h4 := abs_le.1 h2
    cases b
    · simp only [hs, Bool.false_eq_true, ite_false] at h4; linarith [h4.1]
    · simp only [hs, ite_true] at h4; linarith [h4.2]

/-- The clauses of the geometry for one bin at scale 1, with a compact core. -/
def Bin (V C : Set ℂ) (tip : Fin 2 → ℂ) (ρ w : ℝ) : Prop :=
  (IsOpen V ∧ Convex ℝ V ∧ IsCompact (closure V) ∧ closure V ⊆ H20.band 1 ∧ (∀ j, Metric.closedBall (tip j) w ⊆ H20.band 1 ∧
      (Metric.ball (tip j) ρ \ closure V).Nonempty) ∧
    Disjoint (Metric.closedBall (tip 0) w) (Metric.closedBall (tip 1) w)) ∧ IsCompact C ∧ C ⊆ V

theorem bin_none {ρ w : ℝ} (hρ : 0 < ρ) (hw : w < 1) : Bin ∅ ∅ ![2, -2] ρ w := by
  have hb (z : ℂ) (hz : ‖z‖ = 2) : Metric.closedBall z w ⊆ H20.band 1 := fun y hy => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have h1 := norm_sub_norm_le z y
    have h2 := norm_sub_norm_le y z
    rw [norm_sub_rev] at h1
    constructor <;> linarith
  refine ⟨⟨isOpen_empty, convex_empty, by simp, by simp, fun j => ⟨?_, by rw [closure_empty, sdiff_empty]; exact ⟨_, Metric.mem_ball_self hρ⟩⟩, ?_⟩,
    isCompact_empty, subset_rfl⟩
  · fin_cases j
    · exact hb 2 (by norm_num)
    · exact hb (-2) (by norm_num)
  · refine Metric.closedBall_disjoint_closedBall ?_
    have : dist (![(2:ℂ), -2] 0) (![(2:ℂ), -2] 1) = 4 := by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_eq_norm]; norm_num
    rw [this]; linarith

theorem bin_rect {c p q : ℂ} {d δ ρ w v : ℝ} {i : Fin 4}
    (hR : PermittedRectangle (O := prototypeChart.1) (middle shellGeometry prototypeShell) buffer d δ ⟨c, d, i⟩)
    (hp : p ∈ (HalfRectangle.mk c d i).face false) (hq : q ∈ (HalfRectangle.mk c d i).face true)
    (hρ : 0 < ρ) (hv : 0 < v) (hvρ : v ≤ ρ / 2) (hvδ : v ≤ δ) (hwδ : w ≤ δ) (hwd : 2 * w < d) :
    Bin (Metric.thickening v (rec0 c d i).carrier) (Metric.cthickening (v / 2) (rec0 c d i).carrier) ![p - 10, q - 10] ρ w := by
  obtain ⟨-, -, -, -, hroom⟩ := hR
  have hroom' : ∀ x ∈ (rec0 c d i).carrier, Metric.closedBall x δ ⊆ H20.band 1 := fun x hx y hy => by
    have h1 : x + 10 ∈ (HalfRectangle.mk c d i).carrier := rec0_mem.1 (by simpa using hx)
    have h2 : y + 10 ∈ P1464.band := hroom _ h1 (by simpa using hy)
    simpa using band_iff.1 h2
  have hK := isCompact_carrier (rec0 c d i)
  have hcl : closure (Metric.thickening v (rec0 c d i).carrier) ⊆ Metric.cthickening v (rec0 c d i).carrier :=
    Metric.closure_thickening_subset_cthickening _ _
  have hf : ∀ j : Fin 2, ∃ b, ![p - 10, q - 10] j ∈ (rec0 c d i).face b := by
    intro j; fin_cases j
    · exact ⟨false, rec0_face.2 hp⟩
    · exact ⟨true, rec0_face.2 hq⟩
  refine ⟨⟨Metric.isOpen_thickening, (carrier_convex _).thickening v, hK.cthickening.of_isClosed_subset isClosed_closure hcl,
    hcl.trans ?_, fun j => ?_, ?_⟩, hK.cthickening, Metric.cthickening_subset_thickening' hv (by linarith) _⟩
  · rw [hK.cthickening_eq_biUnion_closedBall hv.le]
    exact iUnion₂_subset fun x hx => (Metric.closedBall_subset_closedBall hvδ).trans (hroom' x hx)
  · obtain ⟨b, hb⟩ := hf j
    exact ⟨(Metric.closedBall_subset_closedBall hwδ).trans (hroom' _ hb.1), sticks_out hb hρ hv hvρ⟩
  · refine Metric.closedBall_disjoint_closedBall ?_
    have := face_dist hp hq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, dist_sub_right]
    change d ≤ _ at this
    linarith

end CriticalFK.P1875
