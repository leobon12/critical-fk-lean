import CriticalFK.P1009Depth
import CriticalFK.P1008Matching
import CriticalFK.P615Transfer
import CriticalFK.P613LoopGlue
import CriticalFK.P612CutUnique
import CriticalFK.P291Bulk

/-! P1055, part 2: a cut of depth 0 in a disk which is a part of a core gives the cut of depth 0 of the core: same inside, larger outside, same labels. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1055
open S49 ST3 P615 P889 P1009
open P603

/-- The core `z` is the part `f(D)` of the core `y`: field, loops; every loop of `y` around 0 or inside `f(D)` belongs to `z`. -/
structure Part (y z : Core) (f : ℂ → ℂ) (e : Occurrence z.2 ↪ Occurrence y.2) : Prop where
  map : DiskMap f
  field : z.1 = chg 2 pWin f y.1
  good : P47.CriticalGood y.1
  big : DiskLoops y.2
  small : DiskLoops z.2
  loops : Matches y.2 z.2 f e
  sub : ∀ i, (occurrenceLoop i).trace ⊆ pt '' (f '' D) → ∃ j, e j = i
  around : ∀ i, S08.surroundsZero (occurrenceLoop i) → ∃ j, e j = i

variable {y z : Core} {f : ℂ → ℂ} {e : Occurrence z.2 ↪ Occurrence y.2}

theorem Part.full (P : Part y z f e) (j : Occurrence z.2) :
    f '' flat (loopInterior (occurrenceLoop j)) = flat (loopInterior (occurrenceLoop (e j))) :=
  full_interior_image P.map (P.big.1.1 _) (P.big.2 _) (P.small.1.1 _) (P.small.2 _) (P.loops j)

/-- Being inside a loop is the same in both. -/
theorem Part.nested (P : Part y z f e) (j k : Occurrence z.2) :
    (occurrenceLoop (e j)).trace ⊆ loopInterior (occurrenceLoop (e k)) ↔ (occurrenceLoop j).trace ⊆ loopInterior (occurrenceLoop k) := by
  constructor
  · intro h x hx
    obtain ⟨u, hu, rfl⟩ := P.small.2 j hx
    have h1 : f u ∈ flat (loopInterior (occurrenceLoop (e k))) := h (by rw [P.loops j]; exact mem_image_of_mem _ (mem_image_of_mem _ hx))
    rw [← P.full k] at h1
    obtain ⟨w, hw, hwu⟩ := h1
    rw [← P.map.inj (full_inside_disk (P.small.1.1 _) (P.small.2 _) hw) hu hwu]; exact hw
  · intro h x hx
    rw [P.loops j] at hx
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := hx
    show f u ∈ flat (loopInterior (occurrenceLoop (e k)))
    rw [← P.full k]; exact mem_image_of_mem f (h hu)

theorem Part.zero_iff (P : Part y z f e) (j : Occurrence z.2) :
    S08.surroundsZero (occurrenceLoop (e j)) ↔ S08.surroundsZero (occurrenceLoop j) :=
  surrounds_iff P.map (P.small.1.1 _) (P.small.2 _) (P.full j)

theorem Part.depth (P : Part y z f e) (j : Occurrence z.2) : S49.depth y.2 (occurrenceLoop (e j)) = S49.depth z.2 (occurrenceLoop j) := by
  unfold S49.depth
  rw [← e.injective.encard_image]
  congr 1
  ext i
  constructor
  · rintro ⟨h0, h⟩
    obtain ⟨k, rfl⟩ := P.around i h0
    exact ⟨k, ⟨(P.zero_iff k).1 h0, (P.nested j k).1 h⟩, rfl⟩
  · rintro ⟨k, ⟨h0, h⟩, rfl⟩
    exact ⟨(P.zero_iff k).2 h0, (P.nested j k).2 h⟩

/-- The loops inside. -/
theorem Part.matching (P : Part y z f e) (j : Occurrence z.2) :
    P613.LoopMatching z.2 y.2 (pt '' inside (occurrenceLoop j)) (pt '' inside (occurrenceLoop (e j))) (atInfinity f) := by
  have hin := punctured_interior_image P.map (P.small.1.1 j) (P.small.2 j) (P.full j)
  have hD : inside (occurrenceLoop j) ⊆ D := sdiff_subset.trans (full_inside_disk (P.small.1.1 _) (P.small.2 _))
  have himg : ∀ k : Occurrence z.2, (occurrenceLoop (e k)).trace = atInfinity f '' (occurrenceLoop k).trace := fun k => by
    rw [P.loops k]
    symm
    exact P1008.finite_trace_image (P.small.2 k) fun u _ => rfl
  have hinj : InjOn (atInfinity f) (pt '' D) := P612.atInfinity_injOn P.map.inj
  have hV : atInfinity f '' (pt '' inside (occurrenceLoop j)) = pt '' inside (occurrenceLoop (e j)) := by
    rw [← hin, image_image, image_image]; rfl
  refine P613.matching_of_exists P.small.1 P.big.1 (hinj.mono (image_mono hD)) (fun k => ?_) fun i => ?_
  · refine ⟨⟨e k.1, ?_⟩, himg k.1⟩
    rw [himg, ← hV]; exact image_mono k.2
  · obtain ⟨k, hk⟩ := P.sub i.1 (i.2.trans (by rw [← hin]; exact image_mono (image_mono hD)))
    refine ⟨⟨k, ?_⟩, by rw [← hk]; exact himg k⟩
    have h1 := i.2
    rw [← hk, himg, ← hV] at h1
    intro x hx
    obtain ⟨w, hw, hwx⟩ := h1 (mem_image_of_mem _ hx)
    rwa [← hinj (image_mono hD hw) (P.small.2 k hx) hwx]

end CriticalFK.P1055
