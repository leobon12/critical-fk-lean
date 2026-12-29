import CriticalFK.P493PlanDefs

/-! P715: the limit area outside of the selected piece is the sum of the areas of the other pieces. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P715
open S48 P493

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {ω : Ω}

theorem measurable_some : Measurable (OnePoint.some : ℂ → ST3.Sphere) :=
  OnePoint.continuous_coe.measurable

/-- The open domains of all pieces except `j`. -/
def otherDomain (T : TreeSpace Ω) (ω : Ω) (j i : ℕ) : Set ℂ :=
  if i = j then ∅ else pieceDomain (T.step ω) i

/-- The areas of all pieces except `j`. -/
def otherArea (T : TreeSpace Ω) (ω : Ω) (j i : ℕ) : Measure ST3.Sphere :=
  if (T.piece ω i).isSome ∧ i ≠ j then planPieceArea T ω i else 0

def exteriorLimit (T : TreeSpace Ω) (ω : Ω) (j : ℕ) : Measure ST3.Sphere :=
  Measure.sum (otherArea T ω j)

theorem planPieceArea_eq (hS : StepGeometry (T.step ω)) (hk : ∀ i, RegularDisk (T.disk (T.shift i ω)))
    {i : ℕ} (hi : (T.piece ω i).isSome) :
    planPieceArea T ω i =
      ((T.disk ω).area.restrict (pieceDomain (T.step ω) i)).map OnePoint.some := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hi
  have hg := hS.2.2.2.2.2.2.2.2.2.1 i c hc
  have hr : (T.disk (T.shift i ω)).area.restrict (Metric.ball 0 1) = (T.disk (T.shift i ω)).area :=
    Measure.restrict_eq_self_of_ae_mem (mem_ae_iff.2 (hk i).2.2.1)
  have he : (T.disk ω).area.restrict (pieceDomain (T.step ω) i) =
      ENNReal.ofReal (c.perimeter ^ 2) • (T.disk (T.shift i ω)).area.map (T.map ω i) := by
    have h := hg.2.2.2.2.1
    change (T.disk ω).area.restrict _ = ENNReal.ofReal (c.perimeter ^ 2) •
      ((T.disk (T.shift i ω)).area.restrict (Metric.ball 0 1)).map (T.map ω i) at h
    rw [hr] at h
    rw [pieceDomain, ite_eq_left hi]
    exact h
  rw [he, Measure.map_smul _ measurable_some.aemeasurable,
    Measure.map_map measurable_some (measurable_ext _), piece_jumpSize hS hc]
  rfl

theorem otherArea_eq (hS : StepGeometry (T.step ω)) (hk : ∀ i, RegularDisk (T.disk (T.shift i ω)))
    (j i : ℕ) : otherArea T ω j i =
      ((T.disk ω).area.restrict (otherDomain T ω j i)).map OnePoint.some := by
  unfold otherArea otherDomain
  by_cases hj : i = j
  · simp [hj]
  · by_cases hi : (T.piece ω i).isSome
    · rw [ite_eq_left ⟨hi, hj⟩, ite_eq_right hj, planPieceArea_eq hS hk hi]
    · have : pieceDomain (T.step ω) i = ∅ := ite_eq_right hi
      rw [ite_eq_right (fun h => hi h.1), ite_eq_right hj, this]
      simp

theorem otherDomain_open (hS : StepGeometry (T.step ω)) (j i : ℕ) : IsOpen (otherDomain T ω j i) := by
  unfold otherDomain
  split_ifs
  · exact isOpen_empty
  · exact pieceDomain_open hS i

theorem otherDomain_disjoint (hS : StepGeometry (T.step ω)) (j : ℕ) :
    Pairwise (fun i l => Disjoint (otherDomain T ω j i) (otherDomain T ω j l)) := by
  intro i l h
  unfold otherDomain
  split_ifs <;> first | exact pieceDomain_disjoint hS h | simp

theorem exteriorLimit_eq (hS : StepGeometry (T.step ω))
    (hk : ∀ i, RegularDisk (T.disk (T.shift i ω))) (j : ℕ) :
    exteriorLimit T ω j =
      ((T.disk ω).area.restrict (⋃ i, otherDomain T ω j i)).map OnePoint.some := by
  rw [Measure.restrict_iUnion (otherDomain_disjoint hS j)
    fun i => (otherDomain_open hS j i).measurableSet, Measure.map_sum measurable_some.aemeasurable]
  exact congrArg Measure.sum (funext (otherArea_eq hS hk j))

theorem exteriorLimit_le (hS : StepGeometry (T.step ω))
    (hk : ∀ i, RegularDisk (T.disk (T.shift i ω))) (j : ℕ) :
    exteriorLimit T ω j ≤ (T.disk ω).area.map OnePoint.some := by
  rw [exteriorLimit_eq hS hk]
  exact Measure.map_mono Measure.restrict_le_self measurable_some

instance area_finite (y : LoopDisk) : IsFiniteMeasure y.area := by
  unfold LoopDisk.area; infer_instance

theorem exteriorLimit_finite (hS : StepGeometry (T.step ω))
    (hk : ∀ i, RegularDisk (T.disk (T.shift i ω))) (j : ℕ) : IsFiniteMeasure (exteriorLimit T ω j) :=
  isFiniteMeasure_of_le _ (exteriorLimit_le hS hk j)

/-- Off the closed image of the piece `j` there is no other area. -/
theorem area_le_exterior (hS : StepGeometry (T.step ω))
    (hk : ∀ i, RegularDisk (T.disk (T.shift i ω))) (j : ℕ) {E : Set ST3.Sphere} (hE : MeasurableSet E)
    (hd : Disjoint E (OnePoint.some '' planHole T ω j)) :
    (T.disk ω).area.map OnePoint.some E ≤ exteriorLimit T ω j E := by
  rw [exteriorLimit_eq hS hk, Measure.map_apply measurable_some hE, Measure.map_apply measurable_some hE,
    Measure.restrict_apply (measurable_some hE)]
  have h0 : (T.disk ω).area (Metric.ball 0 1)ᶜ = 0 := hS.1.2.2.1
  have h1 : (T.disk ω).area (Metric.ball 0 1 \ ⋃ i, pieceDomain (T.step ω) i) = 0 := by
    rw [pieceDomain_union]
    exact hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsub : (OnePoint.some : ℂ → ST3.Sphere) ⁻¹' E ⊆
      ((OnePoint.some : ℂ → ST3.Sphere) ⁻¹' E ∩ ⋃ i, otherDomain T ω j i) ∪
        ((Metric.ball 0 1)ᶜ ∪ (Metric.ball 0 1 \ ⋃ i, pieceDomain (T.step ω) i)) := by
    intro z hz
    by_cases hb : z ∈ Metric.ball (0 : ℂ) 1
    · by_cases hu : z ∈ ⋃ i, pieceDomain (T.step ω) i
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hu
        refine Or.inl ⟨hz, mem_iUnion.2 ⟨i, ?_⟩⟩
        have hij : i ≠ j := by
          rintro rfl
          unfold pieceDomain at hi
          split_ifs at hi with hs
          · obtain ⟨w, hw, rfl⟩ := hi
            exact disjoint_left.1 hd hz ⟨_, ⟨w, Metric.ball_subset_closedBall hw, rfl⟩, rfl⟩
          · exact hi
        rwa [otherDomain, ite_eq_right hij]
      · exact Or.inr (Or.inr ⟨hb, hu⟩)
    · exact Or.inr (Or.inl hb)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [measure_union_null h0 h1, add_zero]

theorem exteriorLimit_univ (hS : StepGeometry (T.step ω))
    (hk : ∀ i, RegularDisk (T.disk (T.shift i ω))) (j : ℕ) :
    (exteriorLimit T ω j univ).toReal = planExteriorArea T ω j := by
  have h := area_split_outside hS hk j
  change (T.disk ω).totalArea = outsideArea (T.path ω) (fun n => T.disk (T.shift n ω)) (some j) +
    S07.jumpSize (T.path ω) j ^ 2 * (T.disk (T.shift j ω)).totalArea at h
  rw [planExteriorArea, h, add_sub_cancel_right, outsideArea, outsideMass, exteriorLimit,
    Measure.sum_apply _ MeasurableSet.univ]
  congr 1
  apply tsum_congr
  intro i
  unfold otherArea
  by_cases hj : i = j
  · simp [hj]
  · rw [ite_eq_right (fun h => hj (Option.some.inj h).symm)]
    by_cases hi : (T.piece ω i).isSome
    · have hm : Measurable fun z => (OnePoint.some (T.map ω i z) : ST3.Sphere) :=
        measurable_some.comp (measurable_ext _)
      rw [ite_eq_left ⟨hi, hj⟩, planPieceArea, Measure.smul_apply, Measure.map_apply hm MeasurableSet.univ]
      rfl
    · have hz := piece_none_jumpSize hS (Option.not_isSome_iff_eq_none.1 hi)
      rw [ite_eq_right (fun h => hi h.1), jumpArea]
      change _ = ENNReal.ofReal (S07.jumpSize (T.step ω).path i ^ 2) * _
      simp [hz]

#print axioms area_le_exterior
#print axioms exteriorLimit_univ
end CriticalFK.P715
