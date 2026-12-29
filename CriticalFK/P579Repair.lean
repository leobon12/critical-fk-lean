import CriticalFK.I01DefsActual10Picture
import CriticalFK.I01StatementsActual10

/-! P579: repaired texts for Lemma 10.16.
1. Star enlargements are taken inside the main disk. In the joined sphere ALL triangles of the
cap contain one red point, so two enlargements of a path which touches the rim contain the rim.
2. The reader of a certificate looks for a path which has the recorded sides and no omitted
visit; the least path with the same abstract incidences need not have them. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped Classical BigOperators ENNReal
namespace CriticalFK.P579
open I01

section Stars
variable {n : ℕ+} {M : ST1.Decorated n}

/-- A set with all closed flags and all edges OF THE DISK `D` which meet it. Iterated:
finitely many star enlargements, p.193, without the triangulation outside of the disk (p.194). -/
def starHull (D : EmbeddedDisk M) (S : Set (ST1.FlagSphere M.1.val)) :
    Set (ST1.FlagSphere M.1.val) :=
  S ∪ (⋃ (t : ST1.Flag n) (_ : t ∈ D.flags ∧
      (range (ST1.flagInclusion M.1.val t) ∩ S).Nonempty), range (ST1.flagInclusion M.1.val t)) ∪
    ⋃ (a : S03.DiskDart D.filling.2) (_ : (tutteSideTrace M (D.dart a) ∩ S).Nonempty),
      tutteSideTrace M (D.dart a)

theorem subset_starHull (D : EmbeddedDisk M) (S : Set (ST1.FlagSphere M.1.val)) :
    S ⊆ starHull D S := fun _ h => .inl (.inl h)

theorem starHull_mono (D : EmbeddedDisk M) {S T : Set (ST1.FlagSphere M.1.val)} (h : S ⊆ T) :
    starHull D S ⊆ starHull D T := by
  refine union_subset_union (union_subset_union h ?_) ?_
  · exact iUnion_mono fun t => iUnion_subset fun ht =>
      subset_iUnion_of_subset ⟨ht.1, ht.2.mono (inter_subset_inter_right _ h)⟩ subset_rfl
  · exact iUnion_mono fun t => iUnion_subset fun ht =>
      subset_iUnion_of_subset (ht.mono (inter_subset_inter_right _ h)) subset_rfl

theorem starHull_iterate_mono (D : EmbeddedDisk M) (S : Set (ST1.FlagSphere M.1.val)) {k m : ℕ}
    (h : k ≤ m) : (starHull D)^[k] S ⊆ (starHull D)^[m] S := by
  induction m, h using Nat.le_induction with
  | base => exact subset_rfl
  | succ m _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (subset_starHull D _)

end Stars

section Separator
variable (red : Bool) (e : PassageCase) (r P : ℝ) (y : TargetedSample)

/-- Repair of `I01.ProtectedSeparator`: the last clause uses the stars in the main disk. -/
def ProtectedSeparator (m : ℕ) (budget : ℝ) : Prop :=
  ∃ J, Coloured.joinedAt red y.main.2 = some J ∧ ∃ j : ℕ,
    let g := Coloured.geometryOf J red 1 (fun _ => false)
    let w := g.candidates j
    let Z := passagePieces red e r P y J
    S19.ValidSeparator g w ∧ S19.separatorCost w ≤ budget ∧
    J.place '' S20.nearSet Z ⊆ w.side ∧ Disjoint (J.place '' S20.farSet Z) (closure w.side) ∧
    Disjoint ((starHull (Coloured.interiorAt red J))^[m] (J.place ⁻¹' w.realTrace))
      (S20.nearSet Z ∪ S20.farSet Z)

end Separator

/-- Repair of `I01.OrdinarySeparator_actual` (same words, repaired `ProtectedSeparator`). -/
def OrdinarySeparator_actual : Prop :=
  ∀ (red : Bool) (d : ℕ) (e : PassageCase) (δ : TargetedDesign), e.Valid d → δ.Valid →
  ∀ (m : ℕ) (r K : ℕ → ℝ), Tendsto r atTop atTop → Tendsto K atTop atTop →
    Tendsto (fun n => let P := unitPerimeter (r n)
      targetedLaw e δ (r n) P {y | y ∈ targetedBuffered e (r n) P ∧
        RegularRecord e (r n) P (passageRecord e (r n) P (targetedView e (r n) y)) ∧
        ¬ ProtectedSeparator red e (r n) P y m (K n * S18.scale A P)}) atTop (𝓝 0)

section Reader
variable {red : Bool} {d : ℕ} (a : Fin d) (C : S20.SeparatorCertificate) (m : BalancedCompletion red d)
  (e : PassageCase) (r : ℝ)

/-- Sides of candidate `j` along the tip before (or after) the tested time. -/
def candidateSides (j : ℕ) (late : Bool) : List Bool :=
  let g := finiteBalancedGeometry red m.1.1.main
  let times := if late then (List.range (m.1.1.main.word.length+1)).drop (completionBase a m)
    else List.range (completionBase a m + 1)
  (times.map fun u => decide (g.trajectory u ∈ (g.candidates j).side)).destutter (· ≠ ·)

/-- Steps outside the two retained blocks whose tip piece meets the boundary of candidate `j`. -/
def candidateVisits (j : ℕ) : Finset ℕ :=
  let g := finiteBalancedGeometry red m.1.1.main
  let t := completionBase a m
  (Finset.range m.1.1.main.word.length).filter fun u =>
    ¬ ((t - outerCut e r false ≤ u ∧ u < t - innerCut e r) ∨
      (t + innerCut e r ≤ u ∧ u < t + outerCut e r true)) ∧
    ∃ v ∈ Icc (u : ℝ) (u+1), g.trajectory v ∈ range (g.candidates j).boundary

/-- Repair of `I01.CertificateMatches`: the path has the sides which the certificate records
and is not met by an omitted step. Without this the least match can be a copy of the same
finite annulus somewhere else, or the same path with another cap. -/
def CertificateMatches (j : ℕ) : Prop :=
  let g := finiteBalancedGeometry red m.1.1.main
  let w := g.candidates j
  (∃ e : ℕ → ST1.Dart (ST4.size m.joined.index),
    S20.IncidenceEmbedding (ST1.representative m.joined.sample.1).1.val C e ∧
    w.vertices.length = C.pathOrder.length ∧
    ∀ (i v x : ℕ), w.vertices[i]? = some v → C.pathOrder[i]? = some x →
      siteDart m.joined.index v = e x) ∧
  S19.ValidSeparator g w ∧ g.trajectory (completionBase a m) ∈ w.side ∧
  candidateSides a m j false = C.beforeSides ∧ candidateSides a m j true = C.afterSides ∧
  candidateVisits a m e r j = ∅

def certificateIndex : ℕ :=
  if h : ∃ j, CertificateMatches a C m e r j then Nat.find h else
    Encodable.encode (([],[],(0,(0,0)),true,(false,0),(false,0)) : SeparatorCode)

variable {a C m e r}

theorem certificateIndex_spec (h : ∃ j, CertificateMatches a C m e r j) :
    CertificateMatches a C m e r (certificateIndex a C m e r) := by
  unfold certificateIndex
  rw [dite_eq_left h]
  exact Nat.find_spec h

end Reader

/-- `C` is present in the completion `m`: one of the paths of the enumeration is the path of
the certificate, with the right sides and without omitted visits. In the repaired files this is
`CertificateIn E C n z ∧ sideTrace … ∧ sideTrace … ∧ omittedVisits … = ∅`. -/
def Present {red : Bool} {d : ℕ} (a : Fin d) (e : PassageCase) (r : ℝ) (C : S20.SeparatorCertificate)
    (m : BalancedCompletion red d) : Prop :=
  let g := finiteBalancedGeometry red m.1.1.main
  let j := certificateIndex a C m e r
  ((∃ f : ℕ → ST1.Dart (ST4.size m.joined.index),
      S20.IncidenceEmbedding (ST1.representative m.joined.sample.1).1.val C f) ∧
    S19.ValidSeparator g (g.candidates j) ∧ S19.separatorCost (g.candidates j) = C.cost) ∧
  candidateSides a m j false = C.beforeSides ∧ candidateSides a m j true = C.afterSides ∧
  candidateVisits a m e r j = ∅

theorem present_of_match {red : Bool} {d : ℕ} {a : Fin d} {e : PassageCase} {r : ℝ}
    {C : S20.SeparatorCertificate} {m : BalancedCompletion red d}
    (hc : C.edges.length = C.pathOrder.length - 1)
    (h : ∃ j, CertificateMatches a C m e r j) : Present a e r C m := by
  obtain ⟨⟨f, hf, hl, -⟩, hv, -, h2, h3, h4⟩ := certificateIndex_spec h
  refine ⟨⟨⟨f, hf⟩, hv, ?_⟩, h2, h3, h4⟩
  unfold S19.separatorCost S20.SeparatorCertificate.cost
  rw [hl, hc]

/-- Repair of `I01.SeparatorTransfer_actual`. -/
def SeparatorTransfer_actual : Prop := ∃ (N : IncidenceNames) (m : ℕ),
  ∀ (c : S20.ScaleParameters) (buffers : S19.Buffers) (s : ℕ → S20.LargeParameters)
    (interval : ℕ → ℕ) (e : PassageCase) (a : Fin c.moment) (level : ℕ → ℤ),
    buffers.Admissible → S20.AdmissibleSequence c s → e.Valid c.moment →
    (∀ᶠ n in atTop, level n ∈ S20.logLevels c (s n)) →
    let E := passageModel N c buffers s interval e a level
    ∀ᶠ n in atTop, let r := levelTime c (s n) (level n)
      let P := levelPerimeter c (s n) (level n)
      ∀ y ∈ targetedBuffered e r P, let R := passageRecord e r P (targetedView e r y)
        RegularRecord e r P R → ∀ budget : ℝ, ProtectedSeparator buffers.red e r P y m budget →
        ∃ C : S20.SeparatorCertificate, S20.EncodedBy (N.apply R) C ∧ C.Odd ∧ C.cost ≤ budget ∧
          ∀ z ∈ E.completions n (N.apply R), Present a e r C z

end CriticalFK.P579
