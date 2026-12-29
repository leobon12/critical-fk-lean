import CriticalFK.P1641Hits

/-! P1651: smallness of all sets of a family, in a map which is continuous in the point and Borel in the sample. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace CriticalFK.P1651
open I01 P1641

theorem family_measurable {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace Y]
    (f : Y → X → ST1.Sphere) (hf : ∀ y, Continuous (f y)) (hm : ∀ x, Measurable fun y => f y x)
    (A : Set (Set X)) (δ : ℝ) :
    MeasurableSet {y | ∀ C ∈ A, ∀ p ∈ C, ∀ q ∈ C, dist (f y p) (f y q) ≤ δ} := by
  let R : Set (X × X) := {r | ∃ C ∈ A, r.1 ∈ C ∧ r.2 ∈ C}
  obtain ⟨D,hc,hd⟩ := TopologicalSpace.exists_countable_dense R
  have e : {y | ∀ C ∈ A, ∀ p ∈ C, ∀ q ∈ C, dist (f y p) (f y q) ≤ δ} =
      ⋂ r ∈ D, {y | dist (f y r.1.1) (f y r.1.2) ≤ δ} := by
    ext y
    simp only [mem_ofPred_eq, mem_iInter₂]
    constructor
    · rintro h ⟨r,C,hC,h1,h2⟩ -
      exact h C hC _ h1 _ h2
    · intro h C hC p hp q hq
      have hcl : IsClosed {r : R | dist (f y r.1.1) (f y r.1.2) ≤ δ} :=
        isClosed_le (((hf y).comp (continuous_fst.comp continuous_subtype_val)).dist
          ((hf y).comp (continuous_snd.comp continuous_subtype_val))) continuous_const
      exact closure_minimal (fun r hr => h r hr) hcl (hd ⟨(p,q),C,hC,hp,hq⟩)
  rw [e]
  exact MeasurableSet.biInter hc fun r _ => measurableSet_le ((hm r.1.1).dist (hm r.1.2)) measurable_const

theorem class_family_measurable (c : Cls) (A : Set (Set (ST1.FlagSphere c.map.1.val))) (δ : ℝ) :
    MeasurableSet {s : Stage | ∀ C ∈ A, ∀ p ∈ C, ∀ q ∈ C, dist (move c s p) (move c s q) ≤ δ} :=
  family_measurable (move c) (move_continuous c) (move_measurable c) A δ

variable {Ω : Type} [MeasurableSpace Ω]

/-- Finite map and chart of a stage of a primary experiment. -/
def part (p : PrimaryData Ω) (ω : Ω) (j : ℕ) : Stage := (p.finite j ω,pairOf (primaryCoordinate p ω j))

theorem move_part (p : PrimaryData Ω) (ω : Ω) (j : ℕ) (q) :
    move (cls (p.finite j ω)) (part p ω j) q = p.placement ω j q := by
  refine (move_cls (part p ω j) q).trans ?_
  change (homeo (pairOf (primaryCoordinate p ω j))).symm (P539.unif (p.finite j ω) q) = _
  rw [homeo_pairOf, Homeomorph.symm_apply_eq, P539.coordinate_eq]
  refine (P539.unif_eq _ q).trans (congrArg _ ?_)
  exact ((p.placement ω j).symm_apply_apply q).symm

end CriticalFK.P1651
