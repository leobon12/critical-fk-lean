import CriticalFK.I01DefsDiskSurgery

/-! The balanced disk experiment uses the same S03 disk and a single direction
tape. The decoder is specified by exact incidences, not by the desired laws. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace CriticalFK.I01

def directionLaw : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ => (1/2 : ℝ≥0∞) • Measure.dirac false +
    (1/2 : ℝ≥0∞) • Measure.dirac true

def diskLaw (p : ℕ) : Measure (S03.Disk p × (ℕ → Bool)) :=
  (S03.criticalDisk p).prod directionLaw

def recursionFuel : ℕ → F14.DiskCode → F14.RecursionTree
  | 0, d => .node d.perimeter [] []
  | fuel+1, d => .node d.perimeter (S19.balancedSegment d).word
      ((S19.recursiveChildren d).map (recursionFuel fuel))

def diskRecursion (d : F14.DiskCode) : F14.RecursionTree := recursionFuel (d.nodes+1) d

/-- Each child is the entire decoded decorated disk. Empty or invalid codes
have a visible empty fallback; the realization theorem excludes that guard. -/
def decodedFillings (ds : List F14.DiskCode) : S19.FillingState :=
  if h : ∃ z : S19.FillingState, z.1.length = ds.length ∧
      ∀ i : Fin z.1.length, ∃ d, ds[i.val]? = some d ∧ Represents d ⟨_,z.2 i⟩
  then h.choose else ⟨[], fun i => Fin.elim0 i⟩

def diskRealization (p : ℕ) : S19.DiskRealization p where
  law := diskLaw p
  code x := diskCode x.1 x.2
  recursion x := diskRecursion (diskCode x.1 x.2)
  fillings x := decodedFillings (S19.balancedSegment (diskCode x.1 x.2)).fillings

end CriticalFK.I01
