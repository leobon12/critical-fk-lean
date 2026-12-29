import CriticalFK.I01TopSegments

/-! All observations of the balanced geometry factor through a countable disk
and a finite prefix of its direction tape. This includes predicates involving
the whole continuous curve and its connected components. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P507
open I01

theorem diskCode_prefix (h : DiskEncoding) {p : ℕ} (D : S03.Disk p)
    (u v : ℕ → Bool) (huv : ∀ i < S03.diskLoops D, u i = v i) :
    diskCode D u = diskCode D v := by
  have he : Encodes D u = Encodes D v := by
    funext c
    apply propext
    have hs (hc : Represents c ⟨p,D⟩) :
        (S19.ringSides c).length = S03.diskLoops D := (h.2.2 c ⟨p,D⟩ hc).2.2
    constructor <;> rintro ⟨hw,hr,hc⟩ <;> refine ⟨hw,hr,fun i => ?_⟩
    · rw [hc i, huv i (hs hr ▸ i.isLt)]
    · rw [hc i, huv i (hs hr ▸ i.isLt)]
  unfold diskCode
  rw [he]

variable {red : Bool} {ell : ℝ}

theorem geometry_code {p : ℕ} (D : S03.Disk p) (u v : ℕ → Bool)
    (h : diskCode D u = diskCode D v) :
    Coloured.drawing red ell p (D,u) = Coloured.drawing red ell p (D,v) := by
  have hc (J : JoinedDisk p D) : Coloured.curveAt red J u = Coloured.curveAt red J v := by
    have hp : Coloured.pointAt red J u = Coloured.pointAt red J v := by
      funext t
      simp only [Coloured.pointAt, Coloured.segmentAt, h]
    simp only [Coloured.curveAt, hp]
  simp only [Coloured.drawing]
  split
  · rfl
  · simp only [Coloured.geometryOf, hc, h]

def extendPrefix {n : ℕ} (b : Fin n → Bool) (i : ℕ) : Bool :=
  if h : i < n then b ⟨i,h⟩ else false

/-- The codomain is arbitrary: every function of this countable geometric
reader is measurable. No sigma algebra on a space of uncountable curves is
needed. -/
theorem measurable_geometry_readout (h : DiskEncoding) (p : ℕ)
    {Y : Type*} [MeasurableSpace Y]
    (f : S19.SegmentGeometry ST1.Sphere ℕ → Y) :
    Measurable (fun x => f (Coloured.drawing red ell p x)) := by
  apply measurable_from_prod_countable_right
  intro D
  let r : (ℕ → Bool) → (Fin (S03.diskLoops D) → Bool) := fun u i => u i
  have hm : Measurable r := Measurable.of_eval fun i => measurable_pi_apply i.val
  have he : (fun u => f (Coloured.drawing red ell p (D,u))) =
      (fun b => f (Coloured.drawing red ell p (D,extendPrefix b))) ∘ r := by
    funext u
    apply congrArg f
    apply geometry_code
    apply diskCode_prefix h
    intro i hi
    simp [extendPrefix, r, hi]
  rw [he]
  exact (measurable_of_countable _).comp hm

theorem measurableSet_geometry_readout (h : DiskEncoding) (p : ℕ)
    (Q : S19.SegmentGeometry ST1.Sphere ℕ → Prop) :
    MeasurableSet {x | Q (Coloured.drawing red ell p x)} := by
  have hm := measurable_geometry_readout (red := red) (ell := ell) h p (fun g => decide (Q g))
  convert hm (measurableSet_singleton true) using 1
  ext x
  simp only [mem_setOf_eq, mem_preimage, mem_singleton_iff, decide_eq_true_eq]

theorem GoodEventMeasurable_of (h : CriticalFK.I01.DiskEncoding) :
    CriticalFK.I01.GoodEventMeasurable := by
  intro red ξ p e c P k N _ _
  change MeasurableSet {x | S19.BadTimeSuccess (Coloured.drawing red 1 p x) e c
      (S18.scale A P) (F14.segmentBudget p) k N} ∧ _
  refine ⟨measurableSet_geometry_readout h p (fun g => S19.BadTimeSuccess g e c
      (S18.scale A P) (F14.segmentBudget p) k N), ?_, ?_⟩
  · intro t
    exact measurable_geometry_readout h p (fun g => S19.firstWitness g e c
      (S18.scale A P) (F14.segmentBudget p) k N t)
  · intro t j
    exact measurableSet_geometry_readout h p (fun g => S19.GoodWitness g e c
      (S18.scale A P) (F14.segmentBudget p) k N t j)

theorem D10_8_of (h : CriticalFK.I01.GoodEventMeasurable) :
    CriticalFK.I01.D10_8 := CriticalFK.I01.D10_8_of h

end CriticalFK.P507
