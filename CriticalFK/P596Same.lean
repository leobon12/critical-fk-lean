import CriticalFK.I01TopActualSpatial

/-! P596. Two pairs (chart, block) of one local type have the same reference law of
(S_b, payload), if their readings of the raw block are the same map. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal Classical
namespace CriticalFK.P596
open I01

section Generic
variable {s k d t : ℕ}

abbrev GAtom (s k d t : ℕ) := (ReferenceRaw s k × (Fin d → ℤ)) × (Fin t → S13.TaggedDisk)

def gDisks (a : GAtom s k d t) : List BlockDisk :=
  (List.ofFn fun i : Fin t => (a.2 i,(false,i.val,0))) ++
  (((List.finRange s).flatMap fun i =>
    List.ofFn fun k : Fin (a.1.1.1.1 i) =>
      ((a.1.1.1.2 i k).2.2,(true,i.val,k.val))).mergeSort (fun x y => x.1.1 ≥ y.1.1))

def gDiskAt (a : GAtom s k d t) (i : ℕ) : BlockDisk :=
  (gDisks a)[i]?.getD (⟨0,S03.pointDisk⟩,(false,0,0))

def gSweepPath (a : GAtom s k d t) (P : ℝ) (n : ℕ) : S12.SidePath :=
  let word := if h : n < s then
      List.ofFn (fun k : Fin (a.1.1.1.1 ⟨n,h⟩) => (a.1.1.1.2 ⟨n,h⟩ k).1)
    else []
  GMCTilings.stepPath (Real.toNNReal (1 / F05.peelingTime P)) fun k =>
    WithLp.toLp 2 ![
      ((word.take k).map (fun z => if z.1 = .left then z.2 else 0)).sum / P,
      ((word.take k).map (fun z => if z.1 = .right then z.2 else 0)).sum / P]

def gRunPath (a : GAtom s k d t) (P : ℝ) (n : ℕ) : S12.SidePath :=
  let runs := if h : n < k then a.1.1.2.2 ⟨n,h⟩ else []
  GMCTilings.stepPath (Real.toNNReal (1 / P)) fun k =>
    WithLp.toLp 2 ![(min k runs.length : ℝ) / P, ((runs.take k).sum : ℝ) / P]

def gParameter (a : GAtom s k d t) (P : ℝ) : BlockParameter :=
  let values := (List.ofFn fun i => (a.1.2 i : ℝ) / P) ++
    (List.ofFn fun i => (a.1.1.1.1 i : ℝ) / F05.peelingTime P) ++
    (List.ofFn fun i => (a.1.1.2.1 i : ℝ) / P)
  (fun i => values[i]?.getD 0, gSweepPath a P)

def gReadout (a : GAtom s k d t) (P : ℝ) (r : ℕ → ℝ≥0∞) (i : ℕ) : BlockReadout :=
  let d := gDiskAt a i
  ((if i % 2 = 0 then gSweepPath a P (i/2) else gRunPath a P (i/2)),
    ENNReal.ofReal (pairAreaUnit P * S03.diskVolume d.1.2), fun j =>
      match j with
      | 0 => if d.2.1 then 1 else 0
      | 1 => d.2.2.1
      | 2 => (d.2.2.2 : ℝ) / F05.peelingTime P
      | 3 => (d.1.1 : ℝ) / P
      | _ => 0, r i)

def gPayload (a : GAtom s k d t) (u : BlockSeeds) (P : ℝ)
    (r : GAtom s k d t × BlockSeeds → ℕ → ℝ≥0∞) : BlockPayload :=
  (gReadout a P (r (a,u)),fun q =>
    let d := (gDiskAt a q.unpair.1).1
    match q.unpair.2 with
    | 0 => diskFreshTree d.2 (u q.unpair.1) P (pairAreaUnit P)
    | j+1 => diskQueryTree d.2 (u q.unpair.1) P (pairAreaUnit P) (diskEntryQuery j))

def gPair (P : ℝ) (R : S13.ReferenceRecipe (ReferenceRaw s k) (Fin d → ℤ) (Fin t → S13.TaggedDisk))
    (r : GAtom s k d t × BlockSeeds → ℕ → ℝ≥0∞) : Measure (BlockParameter × BlockPayload) :=
  ((S13.referenceExperiment R P).prod blockSeedsLaw).map
    fun z => (gParameter z.1 P,gPayload z.1 z.2 P r)

theorem gPair_congr {s' k' d' t' : ℕ} (hs : s = s') (hk : k = k') (hd : d = d') (ht : t = t')
    {R : S13.ReferenceRecipe (ReferenceRaw s k) (Fin d → ℤ) (Fin t → S13.TaggedDisk)}
    {R' : S13.ReferenceRecipe (ReferenceRaw s' k') (Fin d' → ℤ) (Fin t' → S13.TaggedDisk)}
    (hR : HEq R R') {r : GAtom s k d t × BlockSeeds → ℕ → ℝ≥0∞}
    {r' : GAtom s' k' d' t' × BlockSeeds → ℕ → ℝ≥0∞} (hr : HEq r r') (P : ℝ) :
    gPair P R r = gPair P R' r' := by
  subst hs hk hd ht
  rw [eq_of_heq hR, eq_of_heq hr]

end Generic

theorem pairLaw_generic (c : FiniteChartCode) (b : Fin c.blocks) (P : ℝ) (r : LocalReading c b) :
    referencePairLaw c b P r = gPair P (chartReferenceRecipe c b) r := rfl

theorem pairLaw_same {c c' : FiniteChartCode} {b : Fin c.blocks} {b' : Fin c'.blocks}
    (h : SameLocal ⟨c,b⟩ ⟨c',b'⟩) {r : LocalReading c b} {r' : LocalReading c' b'}
    (hr : HEq r r') (P : ℝ) : referencePairLaw c b P r = referencePairLaw c' b' P r' := by
  have hd : c.dim b = c'.dim b' := by
    have := congrArg List.length h.2.2.1
    simp only [List.length_map] at this
    exact this
  rw [pairLaw_generic, pairLaw_generic]
  exact gPair_congr h.2.2.2.1 h.2.2.2.2.1 hd h.2.2.2.2.2.1 h.2.2.2.2.2.2 hr P

theorem sameLocal_refl (q : LocalChartType) : SameLocal q q := ⟨rfl,rfl,rfl,rfl,rfl,rfl,HEq.rfl⟩

/-- The number of the local type is the code of a pair of this type. -/
theorem localNumber_spec (q : LocalChartType) :
    ∃ q', Encodable.encode q' = localNumber q ∧ SameLocal q q' :=
  Nat.sInf_mem (s := {n | ∃ q', Encodable.encode q' = n ∧ SameLocal q q'})
    ⟨_,q,rfl,sameLocal_refl q⟩

#print axioms pairLaw_same

end CriticalFK.P596
