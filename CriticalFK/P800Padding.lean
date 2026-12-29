import CriticalFK.P800Transport

/-! P800: remove the biased stopped survivor from the fixed-split law. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P800
open P657

def pad (n : ℕ) (d : Fillings) (i : ℕ) : S08.Filling :=
  if i < n then d i else P480.ptF

theorem pad_measurable (n : ℕ) : Measurable (pad n) :=
  measurable_pi_iff.2 fun i => by
    by_cases hi : i < n
    · simpa only [pad,if_pos hi] using (measurable_pi_apply i : Measurable (fun d : Fillings => d i))
    · simpa only [pad,if_neg hi] using
        (measurable_const : Measurable (fun _ : Fillings => P480.ptF))

theorem crit_zero_eq : P480.crit 0 = Measure.dirac P480.ptF := by
  have h : (Sigma.mk 0 : S03.Disk 0 → S08.Filling) = fun _ => P480.ptF := by
    funext D
    exact congrArg (Sigma.mk 0) (P71.disk_zero D)
  rw [P480.crit,h,Measure.map_const]
  simp

theorem pad_law (b : S08.SideLengths) (w : List F14.Step) :
    (Measure.infinitePi (P480.fillLaw b w)).map (pad w.length) = childLaw (b,w) := by
  let f : ℕ → S08.Filling → S08.Filling := fun i D => if i < w.length then D else P480.ptF
  have hf : ∀ i, Measurable (f i) := fun _ => measurable_of_countable _
  change (Measure.infinitePi (P480.fillLaw b w)).map (fun d i => f i (d i)) = _
  rw [Measure.infinitePi_map_pi (P480.fillLaw b w) hf]
  unfold childLaw
  congr 1
  funext i
  by_cases hi : i < w.length
  · simp only [f,hi,if_true,P480.fillLaw,if_neg (Nat.ne_of_lt hi),Measure.map_id']
  · simp only [f,hi,if_false]
    rw [Measure.map_const]
    simp [crit_zero_eq]

def dropSurvivor (z : List F14.Step × Fillings) : List F14.Step × Fillings :=
  (z.1,pad z.1.length z.2)

theorem dropSurvivor_measurable : Measurable dropSurvivor := by
  apply measurable_from_prod_countable_right
  intro w
  exact measurable_const.prodMk (pad_measurable w.length)

def detachedEx (b : S08.SideLengths) (x : P480.Sample) : List F14.Step × Fillings :=
  dropSurvivor (P480.asSeq (P480.ex b x))

theorem detachedEx_measurable (b : S08.SideLengths) : Measurable (detachedEx b) :=
  dropSurvivor_measurable.comp ((measurable_of_countable P480.asSeq).comp (P480.ex_measurable b))

theorem core_detached (b : S08.SideLengths) :
    (P480.sampleLaw b.perimeter).map (detachedEx b) =
      (P480.stopLaw b).bind (fun w => (childLaw (b,w)).map (Prod.mk w)) := by
  have he : (P480.sampleLaw b.perimeter).map (detachedEx b) =
      (P480.runLaw b).map dropSurvivor := by
    rw [← P480.core b,
      Measure.map_map dropSurvivor_measurable (measurable_of_countable _),
      Measure.map_map (dropSurvivor_measurable.comp (measurable_of_countable _))
        (P480.ex_measurable b)]
    rfl
  rw [he]
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply dropSurvivor_measurable hA,P480.runLaw,
    Measure.bind_apply (dropSurvivor_measurable hA) (measurable_of_countable _).aemeasurable,
    Measure.bind_apply hA (measurable_of_countable _).aemeasurable]
  apply lintegral_congr
  intro w
  rw [Measure.map_apply measurable_prodMk_left (dropSurvivor_measurable hA),
    ← pad_law b w,Measure.map_map measurable_prodMk_left (pad_measurable w.length),
    Measure.map_apply (measurable_prodMk_left.comp (pad_measurable w.length)) hA]
  rfl

end CriticalFK.P800

#print axioms CriticalFK.P800.core_detached
