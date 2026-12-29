import CriticalFK.P1591Prob
import CriticalFK.P483Area
import CriticalFK.P488Space
import CriticalFK.P660Law

/-! P1591, part 5: the area of the root of a tree space gives the law of the sum of the areas at almost every split. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1591
open S07 F04 S48

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω}

def areaE (y : LoopDisk) : ℝ≥0∞ := y.area univ

theorem areaE_eq (y : LoopDisk) : areaE y = ENNReal.ofReal y.totalArea :=
  (ENNReal.ofReal_toReal (measure_ne_top (y.1.1.2.1 : Measure ℂ) univ)).symm

theorem areaE_measurable : Measurable areaE := by
  have : areaE = fun y => ENNReal.ofReal y.totalArea := funext areaE_eq
  rw [this]; exact P483.measurable_totalArea.ennreal_ofReal

theorem areaE_law : unitLaw.map areaE = P1193.areaLaw := by
  have e : areaE = ENNReal.ofReal ∘ LoopDisk.totalArea := funext areaE_eq
  rw [e, ← Measure.map_map ENNReal.measurable_ofReal P483.measurable_totalArea, P483.limit_law_area, ← P81.exponential_map one_pos,
    Measure.map_map ENNReal.measurable_ofReal (by fun_prop), P1193.areaLaw]
  congr 1; funext u; simp

theorem step_piece {S : StepData} (h : StepGeometry S) (n : ℕ) :
    (match S.piece n with | none => 0 | some c => ENNReal.ofReal (c.perimeter ^ 2) * (S.kids n).area univ) =
      wt S.path (fun _ => True) n * areaE (S.kids n) := by
  obtain ⟨-, -, -, -, -, -, hM, -, hs, -⟩ := h
  rw [wt_all]
  cases hc : S.piece n with
  | none =>
    have h0 : ¬ (jumpEnumeration S.path n).isSome := fun h' => by have := hs n h'; rw [hc] at this; simp at this
    rw [P660.jump_zero h0]; simp
  | some c =>
    have h1 : c.perimeter = jumpSize S.path n := by
      have hc' : (match jumpEnumeration S.path n with | none => none | some q => jumpComponent S.branch q.1 q.2) = some c := hc
      cases hq : jumpEnumeration S.path n with
      | none => rw [hq] at hc'; simp at hc'
      | some q =>
        rw [hq] at hc'
        have hc2 : jumpComponent S.branch q.1 q.2 = some c := hc'
        unfold jumpComponent at hc2
        split_ifs at hc2 with hex
        obtain ⟨c', e1, e2, e3⟩ := Nat.find_spec hex
        obtain rfl : c' = c := Option.some.inj (e1.symm.trans hc2)
        rw [size_some hq, P483.piece_jump hM hc q.2 e3.symm, e2]
    simp only [h1]; rfl

/-- The area of the root is the sum of the areas of the pieces. -/
theorem root_area (hT : IsDiskTree T) :
    ∀ᵐ ω ∂T.law, areaE (T.disk ω) = ∑' n, wt (T.path ω) (fun _ => True) n * areaE (T.disk (T.shift n ω)) := by
  have hg := hT.2.2.2.2.2.2.2
  have hs : ∀ᵐ ω ∂T.law, ∀ n, StepGeometry (T.step (T.shift n ω)) := ae_all_iff.2 fun n =>
    ae_of_ae_map (hT.2.2.2.1 n).aemeasurable (by rw [shift_law hT n]; exact hg)
  filter_upwards [hg, hs] with ω h1 h2
  exact (P483.area_sum h1 fun n _ => (h2 n).1).trans (tsum_congr fun n => step_piece h1 n)

/-- The path and the areas of the pieces. -/
theorem path_areas (hT : IsDiskTree T) : MeasurePreserving (fun ω => (T.path ω, fun n => areaE (T.disk (T.shift n ω)))) T.law
    ((uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => P1193.areaLaw)) := by
  have := hT.1
  have := P488.split_prob hT
  have mA : Measurable fun ω => areaE (T.disk ω) := areaE_measurable.comp hT.2.1
  have h1 : MeasurePreserving (fun ω => (T.path ω, fun n => T.shift n ω)) T.law
      ((uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => T.law)) := ⟨hT.2.2.1.prodMk (Measurable.of_eval hT.2.2.2.1), hT.2.2.2.2.2.2.1⟩
  have e : T.law.map (fun ω => areaE (T.disk ω)) = P1193.areaLaw := by
    rw [← areaE_law, ← hT.2.2.2.2.2.1, Measure.map_map areaE_measurable hT.2.1]; rfl
  have h2 : MeasurePreserving (fun (x : ℕ → Ω) n => areaE (T.disk (x n))) (Measure.infinitePi fun _ : ℕ => T.law)
      (Measure.infinitePi fun _ : ℕ => P1193.areaLaw) := by
    refine ⟨Measurable.of_eval fun n => mA.comp (measurable_pi_apply n), ?_⟩
    rw [Measure.infinitePi_map_pi (μ := fun _ : ℕ => T.law) (f := fun _ ω => areaE (T.disk ω)) fun _ => mA]
    simp only [e]
  exact ((MeasurePreserving.id (uniformSplitLaw 1)).prod h2).comp h1

/-- **Almost every split.** -/
theorem above_ae (hT : IsDiskTree T) (hF : TargetFree T) (c : ℝ≥0∞) :
    ∀ᵐ u ∂(volume.restrict (Ioo (0 : ℝ) 1)), above c (u, 1 - u) = one c := by
  have := hT.1
  have := P488.split_prob hT
  have := P660.unit_prob hT
  have mz : Measurable fun u : ℝ => ((u, 1 - u) : ℝ × ℝ) := measurable_id.prodMk (measurable_const.sub measurable_id)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite ((above_measurable c).comp mz) measurable_const fun C hC _ => ?_
  have ms : Measurable fun v : CornerPath => sidePath v .left 0 := P142.measurable_side .left 0
  -- the event, read from disk and target
  have mask : Measurable (ask T) := hT.2.1.prodMk (ms.comp hT.2.2.1)
  have hE : MeasurableSet {y : LoopDisk | c < areaE y} := measurableSet_lt measurable_const areaE_measurable
  have e1 : T.law {ω | c < areaE (T.disk ω) ∧ sidePath (T.path ω) .left 0 ∈ C} = one c * volume.restrict (Ioo (0 : ℝ) 1) C := by
    have h := congrArg (fun m : Measure (LoopDisk × ℝ) => m ({y | c < areaE y} ×ˢ C)) hF
    beta_reduce at h
    rw [Measure.map_apply mask (hE.prod hC), Measure.prod_prod] at h
    refine h.trans (congrArg (· * _) ?_)
    rw [one, ← areaE_law, Measure.map_apply areaE_measurable measurableSet_Ioi]; rfl
  -- the event, read from the path and the pieces
  let B : Set (CornerPath × (ℕ → ℝ≥0∞)) := {p | sidePath p.1 .left 0 ∈ C ∧ c < ∑' n, wt p.1 (fun _ => True) n * p.2 n}
  have hB : MeasurableSet B := ((ms.comp measurable_fst) hC).inter (measurableSet_lt measurable_const sum_measurable)
  have e2 : T.law {ω | c < areaE (T.disk ω) ∧ sidePath (T.path ω) .left 0 ∈ C} =
      ((uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => P1193.areaLaw)) B := by
    rw [← (path_areas hT).measure_preimage hB.nullMeasurableSet]
    refine measure_congr ?_
    filter_upwards [root_area hT] with ω h
    refine propext ?_
    change (c < areaE (T.disk ω) ∧ _) ↔ (_ ∧ c < ∑' n, wt (T.path ω) (fun _ => True) n * areaE (T.disk (T.shift n ω)))
    rw [h]; exact and_comm
  have e3 : ∀ v, Measure.infinitePi (fun _ : ℕ => P1193.areaLaw) (Prod.mk v ⁻¹' B) = {v | sidePath v .left 0 ∈ C}.indicator (prob c) v := fun v => by
    by_cases h : sidePath v .left 0 ∈ C
    · rw [indicator_of_mem (show v ∈ {v | sidePath v .left 0 ∈ C} from h)]
      refine congrArg _ (Set.ext fun A => ?_)
      exact ⟨fun h' => h'.2, fun h' => ⟨h, h'⟩⟩
    · rw [indicator_of_notMem (show v ∉ {v | sidePath v .left 0 ∈ C} from h)]
      have : Prod.mk v ⁻¹' B = ∅ := eq_empty_of_forall_notMem fun A hA => h hA.1
      rw [this, measure_empty]
  rw [setLIntegral_const, ← e1, e2, Measure.prod_apply hB]
  simp only [e3]
  refine Eq.trans ?_ (P156.uniform_lint P149.L5_1_of 1 ((prob_measurable c).indicator (ms hC))).symm
  rw [← lintegral_indicator hC]
  refine (setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_)
  have hz : ((u, 1 - u) : ℝ × ℝ) ∈ positiveQuadrant := ⟨hu.1, sub_pos.2 hu.2⟩
  have h0 : ∀ᵐ v ∂cornerLaw (u, 1 - u), sidePath v .left 0 = u := by
    filter_upwards [(corner_spec hz).2.2.1] with v hv
    change (v.2.val 0).1 = u
    rw [hv.1]
  simp only [one_mul]
  by_cases hc : u ∈ C
  · rw [indicator_of_mem hc]
    refine lintegral_congr_ae ?_
    filter_upwards [h0] with v hv
    have hv' : v ∈ (fun v : CornerPath => sidePath v .left 0) ⁻¹' C := by change sidePath v .left 0 ∈ C; rw [hv]; exact hc
    exact (indicator_of_mem hv' _).symm
  · rw [indicator_of_notMem hc]
    refine (lintegral_eq_zero_of_ae_eq_zero ?_).symm
    filter_upwards [h0] with v hv
    exact indicator_of_notMem (show v ∉ {v | sidePath v .left 0 ∈ C} by change ¬ _ ∈ C; rw [hv]; exact hc) _

end CriticalFK.P1591
