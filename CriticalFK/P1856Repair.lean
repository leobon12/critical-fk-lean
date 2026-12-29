import CriticalFK.P595Test

/-! P1856: repaired texts for Lemma 7.20.
(1) The local type of a block gets one more datum, its WIRING: on which side of its caller a ring was found, which piece is older, which
slice of a ring follows which, which piece explores the disk cut off by which, and in which interface the ends of an interface lie. The chart
code fixes all this (`P866.SameWalk`), but the local type forgot it. The raw block lists the inner lengths of a ring from the active edge of its
step; in the cyclic order of the sphere this is the list for a left step and the reversed list for a right step (`I01.runWord`), and neither
the raw block, nor its local type, nor the entries, nor the places say which.
(2) The refined cells of a WHOLE ring (request `.face`) are its slices, as for a chunk (`I01.MosaicPiece.part` gave the whole ring for every pair of
fractions, so nothing in the signature said where a given part of such a ring lies). And no part leaves its piece: the second
fraction is cut off at 1 (`P1996`).
(3) `RingsApart`, a clause for the extraction: far parts of one ring stay apart in the limit. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1856
open I01

/-! K16: corrections 1 and 2 are installed in `I01DefsActualSurface`; the names below are the old names. -/

export I01.Wiring (FoundRight Older Joined Born link linkAt tables portPlace endIn ends)
export I01 (blockWiring SameLocal localNumber refinedCell blockPlaces localSignature)
export I01.MosaicPiece (part)

/-! The clause for the extraction. -/

/-- Triangles of a ring whose distance along the ring is at least `δ P` (both ways round) are at distance at least ρ. -/
def PanelApart {x : PalmSample} (f : ST1.FlagSphere (ST1.representative x.2.1.1.1).1.val → ST1.Sphere)
    (r : RingPanel (ST1.representative x.2.1.1.1)) (l ρ : ℝ) : Prop :=
  ∀ i i' : Fin r.length, l ≤ (i' : ℝ) - i → (i' : ℝ) - i ≤ r.length - l → ∀ t t', r.flag i = some t → r.flag i' = some t' →
    ∀ p p', ρ ≤ dist (f (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t p))
      (f (ST1.flagInclusion (ST1.representative x.2.1.1.1).1.val t' p'))

/-- NEW clause for `I01.ExplorationMesh`, the converse of `RingMesh`: far slices of the central ring and of every exposed ring stay apart. So the loops
are parametrized by their length without a halt ("chunks on loops themselves are Jordan-parametrized", p. 134). -/
def RingsApart {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    (∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, PanelApart (p.placement ω j) (centralPanel (p.finite j ω)) (δ * p.scale j) ρ) ∧
    ∀ a : S12.Address, ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ j in atTop, ∀ (l : ℕ) z e,
      requestState (p.finite j ω) a l = some z → (requestTrace (p.finite j ω) a)[l]? = some e →
        PanelApart (p.placement ω j) (facePanel (p.finite j ω).2.1 z e) (δ * p.scale j) ρ

/-! The statements: the old names. -/

export I01 (ReadsProfiles LocalUnitReading IsProfileReading)
export P1625 (IsMovedReading)

/-- `P701.MovingReadout` (`P701.Gap9`). -/
def MovingReadout : Prop := P701.MovingReadout

/-- `I01.L7_20_readout_actual`. -/
def L7_20_readout_actual : Prop := I01.L7_20_readout_actual

theorem L7_20_readout_of (h : MovingReadout) : L7_20_readout_actual := h.imp fun _ h => h.1

theorem profile_of_moved {Φ : UnitReading} (hm : ∀ u c b, Measurable (Φ u c b)) (hl : LocalUnitReading Φ)
    (h : IsMovedReading Φ) : IsProfileReading Φ :=
  ⟨hm,hl,fun g hg K hK => (h g hg K hK).imp fun _ h => h.1⟩

/-! Numbers of local types. -/

theorem number_spec (q : LocalChartType) : ∃ q', Encodable.encode q' = localNumber q ∧ SameLocal q q' :=
  Nat.sInf_mem (s := {n | ∃ q', Encodable.encode q' = n ∧ SameLocal q q'})
    ⟨_,q,rfl,P596.sameLocal_refl q⟩

theorem same_symm {q q' : LocalChartType} (h : SameLocal q q') : SameLocal q' q :=
  ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.1.symm,h.2.2.2.2.1.symm,h.2.2.2.2.2.1.symm,h.2.2.2.2.2.2.symm⟩

theorem same_trans {q q' q'' : LocalChartType} (h : SameLocal q q') (g : SameLocal q' q'') : SameLocal q q'' :=
  ⟨h.1.trans g.1,h.2.1.trans g.2.1,h.2.2.1.trans g.2.2.1,h.2.2.2.1.trans g.2.2.2.1,h.2.2.2.2.1.trans g.2.2.2.2.1,
    h.2.2.2.2.2.1.trans g.2.2.2.2.2.1,h.2.2.2.2.2.2.trans g.2.2.2.2.2.2⟩

/-- Equal numbers have the same type. -/
theorem sameLocal_of_number {q q' : LocalChartType} (h : localNumber q = localNumber q') : SameLocal q q' := by
  obtain ⟨r, h1, h2⟩ := number_spec q
  obtain ⟨r', h3, h4⟩ := number_spec q'
  obtain rfl : r = r' := Encodable.encode_injective (h1.trans (h.trans h3.symm))
  exact same_trans h2 (same_symm h4)

theorem number_of_same {q q' : LocalChartType} (h : SameLocal q q') : localNumber q = localNumber q' := by
  have key : ∀ r, SameLocal q r ↔ SameLocal q' r := fun r => ⟨same_trans (same_symm h),same_trans h⟩
  simp only [localNumber, key]

end CriticalFK.P1856
