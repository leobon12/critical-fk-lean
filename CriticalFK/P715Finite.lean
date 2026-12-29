import CriticalFK.P493PlanDefs
import CriticalFK.P491Cells
import CriticalFK.P482Outer

/-! P715: the finite area outside of the selected piece: finite sums of the other pieces lie below it,
its total mass, and the place of the core which was taken away. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P715
open S48 P493

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω} {L : LevelData}

def holeCore (L : LevelData) (H : ∀ n, Frame (L.x n).1) (j n : ℕ) : Measure ST3.Sphere :=
  planCoreAt (H n) (L.pieces n) (L.step j n)

/-- The area of the frame without the core of the piece `j`. -/
def outerArea (L : LevelData) (H : ∀ n, Frame (L.x n).1) (j n : ℕ) : Measure ST3.Sphere :=
  (H n).area - holeCore L H j n

theorem area_univ_lt {D : S08.Filling} (hA : PlanCoreAccounting) (H : Frame D) :
    IsFiniteMeasure H.area := ⟨((hA.1 D H).2.2).trans_lt ENNReal.ofReal_lt_top⟩

theorem holeCore_le (hA : PlanCoreAccounting) (hL : Level T ω L) (H : ∀ n, Frame (L.x n).1) (j n : ℕ) :
    holeCore L H j n ≤ (H n).area := by
  have h := (hA.2 _ _ _ _ (hL.2.1 n) (H n)).1 {L.step j n}
  rwa [Finset.sum_singleton] at h

/-- Eventually finitely many other cores fit beside the core of `j`. -/
theorem sum_le_outer (hA : PlanCoreAccounting) (hL : Level T ω L) (H : ∀ n, Frame (L.x n).1)
    {j : ℕ} (hj : (T.piece ω j).isSome) (I : Finset ℕ) :
    ∀ᶠ n in atTop, ∑ i ∈ I, (if (T.piece ω i).isSome ∧ i ≠ j then
      planCoreAt (H n) (L.pieces n) (L.step i n) else 0) ≤ outerArea L H j n := by
  let I' := I.filter fun i => (T.piece ω i).isSome ∧ i ≠ j
  have hsome : ∀ i ∈ insert j I', (T.piece ω i).isSome := by
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact hj
    · exact (Finset.mem_filter.1 hi).2.1
  have hinj : ∀ᶠ n in atTop, ∀ i ∈ insert j I', ∀ l ∈ insert j I', i ≠ l → L.step i n ≠ L.step l n := by
    refine (Finset.eventually_all _).2 fun i hi => (Finset.eventually_all _).2 fun l hl => ?_
    by_cases h : i = l
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    · exact (level_step_distinct hL (hsome i hi) (hsome l hl) h).mono fun _ hn _ => hn
  filter_upwards [hinj] with n hn
  have := area_univ_lt hA (H n)
  have hle := holeCore_le hA hL H j n
  have : IsFiniteMeasure (holeCore L H j n) := isFiniteMeasure_of_le _ hle
  have hnot : j ∉ I' := fun h => (Finset.mem_filter.1 h).2.2 rfl
  have hs := (hA.2 _ _ _ _ (hL.2.1 n) (H n)).1 ((insert j I').image fun i => L.step i n)
  rw [Finset.sum_image fun i hi l hl h => by_contra fun hne => hn i hi l hl hne h,
    Finset.sum_insert hnot] at hs
  rw [← Finset.sum_filter]
  refine Measure.le_iff.2 fun s hsm => ?_
  rw [outerArea, Measure.sub_apply hsm hle]
  refine ENNReal.le_sub_of_add_le_left (measure_ne_top _ _) ?_
  have := hs s
  rwa [Measure.add_apply] at this

theorem unit_ring_tendsto : Tendsto (fun k : ℕ => (k : ℝ) * areaUnit k) atTop (𝓝 0) := by
  have h : Tendsto (fun x : ℝ => Real.log x ^ 2 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have h' := (h.comp tendsto_natCast_atTop_atTop).const_mul (8 / Real.pi ^ 2)
  rw [mul_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  simp only [Function.comp_apply, areaUnit, S03.v]
  field_simp

theorem areaUnit_nonneg (k : ℕ) : 0 ≤ areaUnit k := by unfold areaUnit S03.v; positivity

theorem step_piece (hL : Level T ω L) {j : ℕ} (hj : (T.piece ω j).isSome) :
    ∀ᶠ n in atTop, ∃ P, (L.pieces n)[L.step j n]? = some P ∧ 0 < P.filling.1 ∧
      (L.child j n).1 = P.filling := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hj
  have hpos := (piece_perimeter_pos hL.2.2.2.1 hc)
  filter_upwards [hL.steps hc, (level_child_ratio hL hc).eventually (lt_mem_nhds hpos)] with n hn hr
  have hlen : L.step j n < (L.pieces n).length := by
    rw [run_length (hL.2.1 n).2.2.1]; omega
  have hP := List.getElem?_eq_getElem hlen
  have hk : (L.child j n).1 = ((L.pieces n)[L.step j n]).filling := by
    simp [LevelData.child, kid, hP]
  refine ⟨_, hP, ?_, hk⟩
  rw [← hk]
  rcases Nat.eq_zero_or_pos (L.child j n).1.1 with h | h
  · simp [h] at hr
  · exact h

theorem outer_univ (hA : PlanCoreAccounting) (hL : Level T ω L) (H : ∀ n, Frame (L.x n).1)
    {j : ℕ} (hj : (T.piece ω j).isSome) (hE : planExteriorConverges T ω L j) :
    Tendsto (fun n => (outerArea L H j n univ).toReal) atTop (𝓝 (planExteriorArea T ω j)) := by
  have hring : Tendsto (fun n => (L.size n : ℝ) * areaUnit (L.size n)) atTop (𝓝 0) :=
    unit_ring_tendsto.comp hL.1
  have hE : Tendsto _ atTop (𝓝 _) := hE
  have hup := hE.add hring
  rw [add_zero] at hup
  have hb : ∀ᶠ n in atTop,
      ((S03.diskVolume (L.x n).1.2 : ℝ) - S03.diskVolume (L.child j n).1.2) * areaUnit (L.size n) ≤
        (outerArea L H j n univ).toReal ∧
      (outerArea L H j n univ).toReal ≤
        ((S03.diskVolume (L.x n).1.2 : ℝ) - S03.diskVolume (L.child j n).1.2) * areaUnit (L.size n) +
          (L.size n : ℝ) * areaUnit (L.size n) := by
    filter_upwards [step_piece hL hj] with n hn
    obtain ⟨P, hP, -, hk⟩ := hn
    have hf := area_univ_lt hA (H n)
    have hle := holeCore_le hA hL H j n
    have : IsFiniteMeasure (holeCore L H j n) := isFiniteMeasure_of_le _ hle
    have hu := areaUnit_nonneg (L.size n)
    have hc : (holeCore L H j n univ).toReal =
        S03.diskVolume (L.child j n).1.2 * areaUnit (L.size n) := by
      rw [holeCore, (hA.2 _ _ _ _ (hL.2.1 n) (H n)).2 _ P hP, hk]
      exact ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hu)
    obtain ⟨h1, h2, h3⟩ := hA.1 _ (H n)
    have hlow : (S03.diskVolume (L.x n).1.2 : ℝ) * areaUnit (L.size n) ≤ ((H n).area univ).toReal := by
      rw [← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
      exact h2.symm.trans_le (h1 univ)
    have hhigh : ((H n).area univ).toReal ≤
        ((S03.diskVolume (L.x n).1.2 : ℝ) + L.size n) * areaUnit (L.size n) := by
      refine ENNReal.toReal_le_of_le_ofReal (by positivity) (h3.trans_eq ?_)
      push_cast
      rfl
    rw [outerArea, Measure.sub_apply MeasurableSet.univ hle,
      ENNReal.toReal_sub_of_le (hle univ) (measure_ne_top _ _), hc]
    constructor <;> linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hE hup (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

theorem continuous_spot {D : S08.Filling} (F : Frame D) (t : ST1.Flag (ST4.size F.cap.index)) :
    Continuous fun p => F.place (spot F.cap t p) :=
  F.place.continuous.comp (continuous_quot_mk.comp (continuous_const.prodMk continuous_id))

/-- Eventually the core of the piece `j` lies in every thickening of its hole. -/
theorem holeCore_off (hCap : CapSphere) (hL : Level T ω L) (F : ChildFrames L) (H : ∀ n, Frame (L.x n).1)
    (hH : ChildAgree T ω L (fun n => (H n).cap) F (fun n u => plane ((H n).place u)))
    {j : ℕ} (hj : (T.piece ω j).isSome) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, holeCore L H j n (Metric.thickening ε (OnePoint.some '' planHole T ω j))ᶜ = 0 := by
  filter_upwards [step_piece hL hj,
    P491.child_cells_agree hL F H hH hj (show 0 < ε / 4 by positivity)] with n hs hn
  obtain ⟨P, hP, hp, -⟩ := hs
  have hcell (a : S03.DiskDart P.filling.2) (z) (hz : z ∈ (H n).place '' dartCell (H n).cap (P.dart a)) :
      z ∈ Metric.thickening ε (OnePoint.some '' planHole T ω j) := by
    obtain ⟨u, hu, hd⟩ := hn P hP hp a z hz
    obtain ⟨w, hw, rfl⟩ := frame_dart_side hCap _ a hu
    obtain ⟨v, hv, rfl⟩ := frame_dart_side hCap (H n) _ hz
    refine Metric.mem_thickening_iff.2 ⟨_, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, ?_⟩
    refine (P482.dist_coe_le _ _).trans_lt ?_
    change dist v (T.map ω j w) < ε / 4 at hd
    linarith
  have hm : MeasurableSet (Metric.thickening ε ((OnePoint.some : ℂ → ST3.Sphere) '' planHole T ω j))ᶜ :=
    Metric.isOpen_thickening.measurableSet.compl
  simp only [holeCore, planCoreAt, hP, Option.elim_some, planCore, Measure.smul_apply,
    Measure.finsetSum_apply, smul_eq_mul]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun t _ => ?_)
  split_ifs with ha
  · obtain ⟨a, ha⟩ := ha
    rw [Measure.map_apply (continuous_spot (H n) t).measurable hm]
    refine measure_mono_null (fun p hp' => ?_) measure_empty
    refine hp' (hcell a _ ⟨_, ?_, rfl⟩)
    have he : (H n).cap.darts.symm (.inl (.inl (P.dart a))) = .inl t :=
      ((Equiv.symm_apply_eq _).2 ha.symm)
    simp only [dartCell, he]
    exact ⟨p, rfl⟩
  · rfl

#print axioms sum_le_outer
#print axioms outer_univ
#print axioms holeCore_off
end CriticalFK.P715
