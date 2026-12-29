import CriticalFK.P491ChartOccurrence
import CriticalFK.P491Jumps

/-! Circle parametrizations of the Jordan boundaries of jump pieces. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P491
open S48 ST3

section
variable {Y : Type*} [TopologicalSpace Y]

def circleMap (f : ℝ → Y) : LoopCircle → Y := AddCircle.liftIco 1 0 f

lemma circleMap_continuous {f : ℝ → Y} (he : f 0 = f 1)
    (hf : ContinuousOn f (Icc 0 1)) : Continuous (circleMap f) :=
  AddCircle.liftIco_zero_continuous he hf

lemma circleMap_apply {f : ℝ → Y} (he : f 0 = f 1) {t : ℝ} (ht : t ∈ Icc 0 1) :
    circleMap f (t : LoopCircle) = f t := by
  rcases ht.2.lt_or_eq with h | rfl
  · exact AddCircle.liftIco_zero_coe_apply ⟨ht.1,h⟩
  · rw [AddCircle.coe_period, ← AddCircle.coe_zero]
    exact (AddCircle.liftIco_zero_coe_apply (show (0 : ℝ) ∈ Ico 0 1 from ⟨le_rfl,zero_lt_one⟩)).trans he

lemma circleMap_injective {f : ℝ → Y} (hf : InjOn f (Ico 0 1)) :
    Function.Injective (circleMap f) := by
  intro s t h
  obtain ⟨s,hs,rfl⟩ := AddCircle.eq_coe_Ico s
  obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico t
  change AddCircle.liftIco 1 0 f (s : LoopCircle) = AddCircle.liftIco 1 0 f (t : LoopCircle) at h
  rw [AddCircle.liftIco_zero_coe_apply hs,AddCircle.liftIco_zero_coe_apply ht] at h
  exact congrArg (fun x : ℝ => (x : LoopCircle)) (hf hs ht h)

lemma circleMap_range {f : ℝ → Y} (he : f 0 = f 1) :
    range (circleMap f) = f '' Icc 0 1 := by
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    obtain ⟨s,hs,rfl⟩ := AddCircle.eq_coe_Ico t
    exact ⟨s,⟨hs.1,hs.2.le⟩,(circleMap_apply he ⟨hs.1,hs.2.le⟩).symm⟩
  · rintro _ ⟨s,hs,rfl⟩
    exact ⟨(s : LoopCircle),circleMap_apply he hs⟩
end

lemma piece_jordan {S : StepData} (hS : StepGeometry S) {j : ℕ} {c : S05.PinchDisk S05.D}
    (hc : S.piece j = some c) : S07.JordanJump c := by
  unfold StepData.piece at hc
  cases hj : S07.jumpEnumeration S.path j with
  | none => simp [hj] at hc
  | some a =>
    rw [hj] at hc
    simp only [S07.jumpComponent] at hc
    split_ifs at hc with h
    obtain ⟨c',h1,h2,h3⟩ := Nat.find_spec h
    have he : c' = c := Option.some.inj (h1.symm.trans hc)
    subst c'
    exact (hS.2.2.2.2.2.1 _ _ h1).1

lemma normalized_jump_continuous {c : S05.PinchDisk S05.D} (hc : S07.JordanJump c) :
    ContinuousOn (fun t : ℝ => OnePoint.some (c.image (t*c.perimeter)) : ℝ → Sphere) (Icc 0 1) := by
  apply OnePoint.continuous_coe.continuousOn.comp
  · exact hc.2.1.comp (continuous_id.mul continuous_const).continuousOn
      (fun t ht => ⟨mul_nonneg ht.1 hc.1.le,by simpa using mul_le_mul_of_nonneg_right ht.2 hc.1.le⟩)
  · exact mapsTo_univ _ _

lemma normalized_jump_ends {c : S05.PinchDisk S05.D} (hc : S07.JordanJump c) :
    OnePoint.some (c.image (0*c.perimeter)) = (OnePoint.some (c.image (1*c.perimeter)) : Sphere) := by
  simpa using congrArg (OnePoint.some : ℂ → Sphere) hc.2.2.1

def jumpTour {c : S05.PinchDisk S05.D} (hc : S07.JordanJump c) : ParametrizedLoop :=
  ⟨circleMap (fun t => OnePoint.some (c.image (t*c.perimeter))),
    circleMap_continuous (normalized_jump_ends hc) (normalized_jump_continuous hc)⟩

lemma jumpTour_injective {c : S05.PinchDisk S05.D} (hc : S07.JordanJump c) :
    Function.Injective (jumpTour hc) := by
  change Function.Injective (circleMap (fun t => (OnePoint.some (c.image (t*c.perimeter)) : Sphere)))
  apply circleMap_injective
  intro s hs t ht he
  apply mul_right_cancel₀ hc.1.ne'
  exact hc.2.2.2
    ⟨mul_nonneg hs.1 hc.1.le,by simpa using mul_lt_mul_of_pos_right hs.2 hc.1⟩
    ⟨mul_nonneg ht.1 hc.1.le,by simpa using mul_lt_mul_of_pos_right ht.2 hc.1⟩
    (OnePoint.coe_injective he)

lemma jumpTour_apply {c : S05.PinchDisk S05.D} (hc : S07.JordanJump c)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    jumpTour hc (t : LoopCircle) = OnePoint.some (c.image (t*c.perimeter)) :=
  circleMap_apply (f := fun t => (OnePoint.some (c.image (t*c.perimeter)) : Sphere)) (normalized_jump_ends hc) ht

lemma jumpTour_trace {c : S05.PinchDisk S05.D} (hc : S07.JordanJump c) :
    range (jumpTour hc) = OnePoint.some '' (c.image '' Icc 0 c.perimeter) := by
  change range (circleMap (fun t => (OnePoint.some (c.image (t*c.perimeter)) : Sphere))) = _
  rw [circleMap_range (f := fun t => (OnePoint.some (c.image (t*c.perimeter)) : Sphere)) (normalized_jump_ends hc)]
  apply Subset.antisymm
  · rintro _ ⟨t,ht,rfl⟩
    exact ⟨_,⟨t*c.perimeter,⟨mul_nonneg ht.1 hc.1.le,
      by simpa using mul_le_mul_of_nonneg_right ht.2 hc.1.le⟩,rfl⟩,rfl⟩
  · rintro _ ⟨_,⟨t,ht,rfl⟩,rfl⟩
    refine ⟨t/c.perimeter,⟨div_nonneg ht.1 hc.1.le,(div_le_one hc.1).mpr ht.2⟩,?_⟩
    dsimp only
    rw [div_mul_cancel₀ _ hc.1.ne']

end CriticalFK.P491
