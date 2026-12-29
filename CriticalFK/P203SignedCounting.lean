import CriticalFK.P203SignedCollection
import CriticalFK.P38LocalCollection

/-! Counting observations of signed walls. These forget slot numbers while
retaining the loop, side point, and height residue, including multiplicities.
For the canonical disk reader the side point is fixed by the cell geometry. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P203
open S10 P38

def wallCounting (S : WallSystem) : Measure S10.Wall :=
  Measure.sum fun n => if (S n).isSome then Measure.dirac (selectedWall S n) else 0

theorem measurable_wallCounting : Measurable wallCounting := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp only [wallCounting, Measure.sum_apply _ hE]
  apply Measurable.tsum
  intro n
  have hm : Measurable (fun S : WallSystem =>
      if (S n).isSome then (Measure.dirac (selectedWall S n)) E else (0 : ℝ≥0∞)) :=
    ((Measure.measurable_coe hE).comp
    (Measure.measurable_dirac.comp (measurable_selectedWall n))).ite
      (measurableSet_wallSlot n) measurable_const
  convert hm using 1
  funext S
  by_cases hn : (S n).isSome <;> simp [hn]

theorem sum_ite_measure {ι X : Type*} [MeasurableSpace X]
    (A : ι → Prop) (M : ι → Measure X) :
    (Measure.sum fun i => if A i then M i else 0) =
      Measure.sum (fun i : {i // A i} => M i) := by
  apply Measure.ext
  intro E hE
  simp only [Measure.sum_apply _ hE]
  refine Eq.trans ?_ (tsum_subtype {i | A i} (fun i => M i E)).symm
  apply tsum_congr
  intro i
  by_cases hi : A i <;> simp [hi]

theorem wallCounting_eq_sum (S : WallSystem) :
    wallCounting S = Measure.sum
      (fun n : {n : ℕ // (S n).isSome} => Measure.dirac (selectedWall S n)) := by
  apply Measure.ext
  intro E hE
  simp only [wallCounting, Measure.sum_apply _ hE]
  refine Eq.trans ?_ (tsum_subtype {n : ℕ | (S n).isSome}
    (fun n => (Measure.dirac (selectedWall S n)) E)).symm
  apply tsum_congr
  intro n
  by_cases hn : (S n).isSome <;> simp [hn]

def activeSlotEquiv (U : Window) (c : ℝ) (h : Fld U) :
    ActiveIndex U c h ≃ {n : ℕ // (signedDiskSystem U c h n).isSome} := by
  let f : ActiveIndex U c h → {n : ℕ // (signedDiskSystem U c h n).isSome} :=
    fun s => ⟨Encodable.encode s.val, by
      have he := (signedDiskSystem_slot U c h _ (nodeWall U c h s)).2
        ⟨s, rfl, s.property.1, s.property.2, rfl⟩
      simp only [he, Option.isSome_some]⟩
  apply Equiv.ofBijective f
  constructor
  · intro s t he
    exact Subtype.ext (Encodable.encode_injective (congrArg Subtype.val he))
  · rintro ⟨n, hn⟩
    cases he : signedDiskSystem U c h n with
    | none => simp only [he, Option.isSome_none, Bool.false_eq_true] at hn
    | some W =>
      obtain ⟨s, hs, hsn, ha, _⟩ := (signedDiskSystem_slot U c h n W).1 he
      exact ⟨⟨s, hsn, ha⟩, Subtype.ext hs⟩

theorem selectedWall_activeSlot (U : Window) (c : ℝ) (h : Fld U)
    (s : ActiveIndex U c h) :
    selectedWall (signedDiskSystem U c h) (activeSlotEquiv U c h s) =
      nodeWall U c h s := by
  change selectedWall (signedDiskSystem U c h) (Encodable.encode s.val) = _
  have he := (signedDiskSystem_slot U c h _ (nodeWall U c h s)).2
    ⟨s, rfl, s.property.1, s.property.2, rfl⟩
  simp only [selectedWall, he, Option.getD_some]

theorem wallCounting_signedDiskSystem (U : Window) (c : ℝ) (h : Fld U) :
    wallCounting (signedDiskSystem U c h) =
      Measure.sum (fun s : ActiveIndex U c h => Measure.dirac (nodeWall U c h s)) := by
  rw [wallCounting_eq_sum]
  have he := Measure.sum_comp_equiv (activeSlotEquiv U c h)
    (fun n => Measure.dirac (selectedWall (signedDiskSystem U c h) n))
  rw [Function.comp_def] at he
  simpa only [selectedWall_activeSlot] using he.symm

def localWallCounting (O : Set ST3.Sphere) (S : WallSystem) : Measure S10.Wall :=
  (wallCounting S).restrict {W | W.loop.trace ⊆ O}

theorem measurableSet_wallTrace_subset_open {O : Set ST3.Sphere} (hO : IsOpen O) :
    MeasurableSet {W : S10.Wall | W.loop.trace ⊆ O} :=
  P206.measurable_wallCode.fst (measurableSet_trace_subset_open hO)

theorem measurable_localWallCounting {O : Set ST3.Sphere} (hO : IsOpen O) :
    Measurable (localWallCounting O) := by
  apply Measure.measurable_of_measurable_coe
  intro E hE
  simp only [localWallCounting, Measure.restrict_apply hE]
  exact (Measure.measurable_coe
    (hE.inter (measurableSet_wallTrace_subset_open hO))).comp measurable_wallCounting

theorem localWallCounting_mono {O V : Set ST3.Sphere} (hOV : O ⊆ V)
    (S : WallSystem) :
    (localWallCounting V S).restrict {W | W.loop.trace ⊆ O} = localWallCounting O S := by
  exact Measure.restrict_restrict_of_subset (fun _ h => h.trans hOV)

theorem localWallCounting_eq_on_smaller {O V : Set ST3.Sphere} (hOV : O ⊆ V)
    {S T : WallSystem}
    (he : localWallCounting V S = localWallCounting V T) :
    localWallCounting O S = localWallCounting O T := by
  rw [← localWallCounting_mono hOV S, ← localWallCounting_mono hOV T, he]

end CriticalFK.P203
