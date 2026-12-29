import CriticalFK.P492FrameArea
import CriticalFK.P492MatchCells
import CriticalFK.P492CellMass
import CriticalFK.P492SmallCells

/-! Finite disjoint flags and the generation area decomposition give the
one-sided area estimate in the same frame. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P492
open S48
variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

theorem sum_mass_error {I : Type*} (J K : Finset I) (hK : K ⊆ J)
    {v m : I → ℝ} {η : ℝ} (hη : 0 < η)
    (h : ∀ a ∈ J, |v a - m a| < η / (J.card + 1)) :
    ∑ a ∈ K, m a ≤ (∑ a ∈ K, v a) + η := by
  let q := η / ((J.card : ℝ) + 1)
  have hq : 0 ≤ q := by dsimp [q]; positivity
  have hcard : (K.card : ℝ) ≤ J.card := by exact_mod_cast Finset.card_le_card hK
  have he : ((J.card : ℝ) + 1) * q = η := by
    dsimp [q]
    exact mul_div_cancel₀ _ (by positivity)
  have hbound : (K.card : ℝ) * q ≤ η := by nlinarith
  calc
    _ ≤ ∑ a ∈ K, (v a + q) := Finset.sum_le_sum fun a ha => by
      have hh := (abs_lt.1 (h a (hK ha))).1
      dsimp [q]
      linarith
    _ = (∑ a ∈ K, v a) + (K.card : ℝ) * q := by simp [Finset.sum_add_distrib]
    _ ≤ _ := add_le_add_right hbound _

theorem resolved_area (hcap : CapSphere) {N d : ℕ} {η ε : ℝ} (hη : 0 < η)
    (hsize : radius N + η < ε) (hbudget : radius N + 3 * η < ε)
    {x : FDisk} {ω : Ω} (F : Frame x.1) (hG : Her T d ω)
    (hsmall : SmallCells T d η ω) (hk : N ≤ x.1.1)
    (hring : (x.1.1 : ℝ) * areaUnit x.1.1 < η)
    (hnear : TreeNear T (radius N) d x (fun a => F.place '' dartCell F.cap a) ω id)
    (J : Finset (Addr d)) (hmass : (T.disk ω).totalArea - η < ∑ a ∈ J, mass T a ω)
    (hJ : ∀ a ∈ J, Guard T (radius N) a ω ∧ UniformMass T a N (η / (J.card + 1)) ω) :
    AreaNear ε ∅ F (T.disk ω) := by
  obtain ⟨P, hP, hd⟩ := match_cells (radius_pos N) hG hnear
  let inc (a : J) : {a : Addr d // Guard T (radius N) a ω} := ⟨a.val, (hJ a.val a.property).1⟩
  let V (a : J) : ℝ := (S03.diskVolume (P (inc a)).filling.2 : ℝ) * areaUnit x.1.1
  have hV (a : J) : |V a - mass T a.val ω| < η / (J.card + 1) :=
    (hJ a.val a.property).2 _ _ _ hk (hP (inc a)).2.1 (hP (inc a)).2.2.1
  have hroot := (abs_lt.1 (treeNear_area hnear)).2
  change (S03.diskVolume x.1.2 : ℝ) * areaUnit x.1.1 - (T.disk ω).totalArea < radius N at hroot
  haveI : IsFiniteMeasure F.area := ⟨lt_of_le_of_lt (frame_area_upper F) ENNReal.ofReal_lt_top⟩
  intro S hS
  simp only [image_empty, Metric.thickening_empty, diff_empty]
  let touches (a : Addr d) : Prop := ∃ u ∈ Metric.closedBall (0 : ℂ) 1,
    ∃ z ∈ S, dist z (OnePoint.some (chart T a ω u)) < radius N
  let nearJ := J.filter touches
  let farJ := J.filter (fun a => ¬ touches a)
  have hfar : farJ ⊆ J := Finset.filter_subset _ _
  have hnearJ : nearJ ⊆ J := Finset.filter_subset _ _
  let ip (a : farJ) : {a : Addr d // Guard T (radius N) a ω} := ⟨a.val, (hJ a.val (hfar a.property)).1⟩
  have hlow := frame_area_lower_family hcap F (fun a : farJ => P (ip a))
    (fun a => (hP (ip a)).1) (fun a b hab => hd (fun h => hab (Subtype.ext
      (congrArg (fun q : {a : Addr d // Guard T (radius N) a ω} => q.val) h))))
    hS.measurableSet.compl (fun a b z hz => ?_)
  · have hν : ENNReal.ofReal (∑ a ∈ nearJ, mass T a ω) ≤
        ((T.disk ω).area.map OnePoint.some) (Metric.thickening ε S) := by
      apply finite_cell_mass_le hG nearJ Metric.isOpen_thickening.measurableSet
      intro a ha v hv
      obtain ⟨haJ, u, hu, z, hz, hzu⟩ := Finset.mem_filter.1 ha
      have hac := guard_active (radius_pos N) (hJ a haJ).1
      have hcell : chart T a ω '' Metric.closedBall 0 1 ∈ cells T d ω := by
        rw [cells_eq hG]; exact ⟨a, hac, rfl⟩
      have hdist := smallCells_dist hG hsmall _ hcell _ ⟨v, hv, rfl⟩ _ ⟨u, hu, rfl⟩
      apply Metric.mem_thickening_iff.2 ⟨z, hz, ?_⟩
      have hh := dist_triangle (OnePoint.some (chart T a ω v)) (OnePoint.some (chart T a ω u)) z
      rw [dist_comm (OnePoint.some (chart T a ω u)) z] at hh
      linarith
    have hM : (∑ a ∈ farJ, mass T a ω) ≤
        (∑ a : farJ, (S03.diskVolume (P (ip a)).filling.2 : ℝ) * areaUnit x.1.1) + η := by
      let vf (a : Addr d) := if ha : a ∈ J then V ⟨a, ha⟩ else 0
      have herr := sum_mass_error J farJ hfar hη (v := vf) (m := fun a => mass T a ω)
        (fun a ha => by simpa [vf, ha] using hV ⟨a, ha⟩)
      convert herr using 1
      apply congrArg (fun r : ℝ => r + η)
      calc
        _ = ∑ a : farJ, vf a.val := by
          apply Finset.sum_congr rfl
          intro a _
          simp [vf, hfar a.property, V, inc, ip]
        _ = _ := Finset.sum_coe_sort farJ vf
    have htotal : (∑ a ∈ nearJ, mass T a ω) + (∑ a ∈ farJ, mass T a ω) =
        ∑ a ∈ J, mass T a ω := Finset.sum_filter_add_sum_filter_not _ _ _
    have hlowR := ENNReal.toReal_mono (measure_ne_top F.area Sᶜ) hlow
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (areaUnit_nonneg _))] at hlowR
    have hνR := ENNReal.toReal_mono (measure_ne_top ((T.disk ω).area.map OnePoint.some) _) hν
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun a _ => mass_nonneg a ω)] at hνR
    have hu := ENNReal.toReal_mono (by finiteness) (frame_area_upper F)
    rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (areaUnit_nonneg _))] at hu
    have hadd : (F.area S).toReal + (F.area Sᶜ).toReal = (F.area univ).toReal := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), measure_add_measure_compl hS.measurableSet]
    have hr : (F.area S).toReal ≤
        (((T.disk ω).area.map OnePoint.some) (Metric.thickening ε S)).toReal + ε := by
      nlinarith
    rw [← ENNReal.ofReal_toReal (measure_ne_top F.area S),
      ← ENNReal.ofReal_toReal (measure_ne_top ((T.disk ω).area.map OnePoint.some) (Metric.thickening ε S)),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith [radius_pos N] : 0 ≤ ε)]
    exact ENNReal.ofReal_le_ofReal hr
  · intro hzS
    obtain ⟨u, hu, hzu⟩ := (hP (ip a)).2.2.2 b z hz
    exact (Finset.mem_filter.1 a.property).2 ⟨u, hu, z, hzS, hzu⟩

#print axioms resolved_area
end CriticalFK.P492
