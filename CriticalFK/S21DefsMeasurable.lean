import CriticalFK.S21DefsSchedule

/-! Explicit sigma-algebras for S21-owned data. Finite/countable syntax uses
the full sigma-algebra. Real placement fields use their Borel sigma-algebra;
infinite integer paths use the product sigma-algebra. No normalization or
measurability of an owner-supplied reader is assumed by these definitions. -/
noncomputable section
open scoped Classical
namespace CriticalFK.S21

/-- Kept named rather than a second global Bit instance: S20 also uses this
same full finite sigma-algebra in its passage-data interface. -/
abbrev bitSigma : MeasurableSpace Bit := ⊤

instance {R J n A B : ℕ} : MeasurableSpace (AddressCode R J n A B) := ⊤
instance {R J n A B : ℕ} : DiscreteMeasurableSpace (AddressCode R J n A B) :=
  ⟨fun _ => trivial⟩
instance {n : ℕ} : MeasurableSpace (Leaves n) := ⊤
instance {n : ℕ} : DiscreteMeasurableSpace (Leaves n) := ⟨fun _ => trivial⟩
instance {d : ℕ} : MeasurableSpace (AuxiliaryTag d) := ⊤
instance {d : ℕ} : DiscreteMeasurableSpace (AuxiliaryTag d) := ⟨fun _ => trivial⟩
instance {d : ℕ} : MeasurableSpace (AuxiliaryCharge d) := ⊤
instance {d : ℕ} : DiscreteMeasurableSpace (AuxiliaryCharge d) := ⟨fun _ => trivial⟩
instance {d : ℕ} : MeasurableSpace (AuxiliarySpecification d) := ⊤
instance {d : ℕ} : MeasurableSpace (WitnessTag d) := ⊤

instance : MeasurableSpace Scales :=
  MeasurableSpace.comap (fun s => (s.T, s.R, s.N, s.b)) inferInstance
instance : MeasurableSpace ChargePlacement :=
  MeasurableSpace.comap (fun p => (p.available, p.pending, p.cyclicOrderPreserved,
    p.leftMargin, p.rightMargin, p.leftDepth, p.rightDepth, p.originOffset)) inferInstance
instance {n : ℕ} : MeasurableSpace (EqualityRow n) :=
  MeasurableSpace.comap (fun r => (r.source, r.target, r.sourceCoord,
    r.targetCoord, r.depth, r.width, r.erasureBin)) inferInstance
instance {n m : ℕ} : MeasurableSpace (EqualityData n m) :=
  MeasurableSpace.comap (fun D =>
    (D.leaves, (fun i : Fin n => decide (i ∈ D.bases)), D.row)) inferInstance
instance : MeasurableSpace HelperObservation :=
  MeasurableSpace.comap (fun o => (o.placement,
    (⟨o.horizon, o.moves⟩ : Σ n, Fin n → Fin 2 × ℤ), o.filling,
      o.center, o.circumference)) inferInstance
instance {d : ℕ} : MeasurableSpace (WitnessObservation d) :=
  MeasurableSpace.comap (fun o => (o.main, o.base, o.helper)) inferInstance

example {R J n A B : ℕ} (s : Set (AddressCode R J n A B)) : MeasurableSet s := trivial
example {n : ℕ} (s : Set (Leaves n)) : MeasurableSet s := trivial

end CriticalFK.S21
