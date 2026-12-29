import CriticalFK.P1704Marks

/-! P1833: the limits of the mosaics do not see the marks of the finite maps. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1833
open I01 P1704

section one
variable (z : PalmSample) (m : Marks z) (P : ℝ) (h : ℕ) (w : MosaicMarks)

/-- A reading of the i-th piece which does not see the change of the marks. -/
theorem read_piece {A : Type*} (d : A) (i : ℕ) (f : MosaicPiece (remark z m) → A) (g : MosaicPiece z → A)
    (hfg : ∀ q : MosaicPiece z, f (P564.conv (M := z.2.1.1.1) (t := z.2.2) (z.2.1.1.2,z.2.1.2) (m,z.2.1.2) q) = g q) :
    ((mosaicPieceAt (remark z m) P h w i).map f).getD d = ((mosaicPieceAt z P h w i).map g).getD d := by
  refine (congrArg (fun l : List (MosaicPiece (remark z m)) => ((l[i]?).map f).getD d) (pieces_eq z m P h w)).trans ?_
  refine (congrArg (fun o : Option (MosaicPiece (remark z m)) => (o.map f).getD d) List.getElem?_map).trans ?_
  change _ = (((finiteMosaicPieces z P h w)[i]?).map g).getD d
  cases (finiteMosaicPieces z P h w)[i]? with
  | none => rfl
  | some q => exact hfg q

theorem cell_same (q : MosaicPiece z) :
    (P564.conv (M := z.2.1.1.1) (t := z.2.2) (z.2.1.1.2,z.2.1.2) (m,z.2.1.2) q).cell = q.cell :=
  P1115.cell_conv (M := z.2.1.1.1) (t := z.2.2) (u := (z.2.1.1.2,z.2.1.2)) (v := (m,z.2.1.2)) q

theorem agree : P1115.Agree (k := z.1) (M := z.2.1.1.1) h (m,z.2.1.2) (z.2.1.1.2,z.2.1.2) z.2.2 where
  data q _ := (data_eq z m q.address).symm
  source q _ := source_eq z m q.address
  caller q _ i _ := (congrArg Prod.fst (data_eq z m (q.address.take i))).symm

theorem admissible_same : finiteMosaicAdmissible (remark z m) P h w = finiteMosaicAdmissible z P h w :=
  P1115.admissible_congr (k := z.1) (M := z.2.1.1.1) (t := z.2.2) (agree z m h) P w

end one

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {m : ∀ j ω, Marks (p.finite j ω)}

theorem retained_cell (j : ℕ) (ω : Ω) (h : ℕ) (w : MosaicMarks) (i : ℕ) :
    retainedCell (remarked p m) j ω h w i = retainedCell p j ω h w i :=
  read_piece (p.finite j ω) (m j ω) (p.scale j) h w ∅ i (fun q => p.placement ω j '' q.cell) (fun q => p.placement ω j '' q.cell)
    fun q => congrArg _ (cell_same _ _ q)

theorem retained_star (j : ℕ) (ω : Ω) (h : ℕ) (w : MosaicMarks) (i : ℕ) :
    retainedStar (remarked p m) j ω h w i = retainedStar p j ω h w i :=
  read_piece (p.finite j ω) (m j ω) (p.scale j) h w ∅ i (fun q => p.placement ω j '' q.star) (fun q => p.placement ω j '' q.star)
    fun q => congrArg (fun C : Set (ST1.FlagSphere (ST1.representative (p.finite j ω).2.1.1.1).1.val) => p.placement ω j ''
      ⋃ t, ⋃ (_ : ∃ i, ST1.flagInclusion (ST1.representative (p.finite j ω).2.1.1.1).1.val t (ST1.triangleCorner i) ∈ C),
        range (ST1.flagInclusion (ST1.representative (p.finite j ω).2.1.1.1).1.val t)) (cell_same _ (m j ω) q)

theorem retained_area (j : ℕ) (ω : Ω) (h : ℕ) (w : MosaicMarks) (i : ℕ) :
    retainedArea (remarked p m) j ω h w i = retainedArea p j ω h w i :=
  read_piece (p.finite j ω) (m j ω) (p.scale j) h w 0 i (MosaicPiece.area (p.scale j)) (MosaicPiece.area (p.scale j))
    fun q => congrArg (fun C : Set (ST1.FlagSphere (ST1.representative (p.finite j ω).2.1.1.1).1.val) =>
      ENNReal.ofReal (pairAreaUnit (p.scale j) * (Finset.univ.filter fun t : ST1.Flag (ST4.size (p.finite j ω).1) =>
        range (ST1.flagInclusion (ST1.representative (p.finite j ω).2.1.1.1).1.val t) ⊆ C).card / 2)) (cell_same _ (m j ω) q)

theorem retained_perimeter (j : ℕ) (ω : Ω) (h : ℕ) (w : MosaicMarks) (i : ℕ) :
    retainedPerimeter (remarked p m) j ω h w i = retainedPerimeter p j ω h w i := by
  have key : ∀ (z : PalmSample) (P : ℝ), (((mosaicPieceAt z P h w i).bind (·.after)).map (fun y => (y.disk.filling.1:ℝ) / P)).getD 0 =
      ((mosaicPieceAt z P h w i).map fun q => ((q.after).map fun y => (y.disk.filling.1:ℝ) / P).getD 0).getD 0 := fun z P => by
    cases mosaicPieceAt z P h w i <;> rfl
  unfold retainedPerimeter
  rw [key, key]
  exact read_piece (p.finite j ω) (m j ω) (p.scale j) h w 0 i _ _ fun q => rfl

/-- **The mosaics with other marks converge as before.** -/
theorem mosaics_remarked (h : HasMosaicLimits p) : HasMosaicLimits (remarked p m) := by
  intro k
  change ∀ᵐ ω ∂p.law, _
  filter_upwards [h k] with ω h1
  filter_upwards [h1] with w h2 hadm i hi
  have h3 : eventuallyAdmissible p ω k w := hadm.mono fun j hj => by
    rw [← admissible_same (p.finite j ω) (m j ω)]; exact hj
  simp only [retained_cell, retained_star, retained_area, retained_perimeter]
  exact h2 h3 i hi

end CriticalFK.P1833
#print axioms CriticalFK.P1833.mosaics_remarked
