import CriticalFK.P70SegmentGluing

noncomputable section
open scoped Classical
open Set Topology
namespace CriticalFK.P70
open ST1 S03

theorem segmentPoint_parameter {n : ℕ+} (A : Finset (Edge n)) (t u : ST1.Flag n)
    (s r : unitInterval) (h : segmentPoint A t s = segmentPoint A u r) : s = r := by
  have hx := congrArg (fun p : Triangle => p.val.1) h
  have hy := congrArg (fun p : Triangle => p.val.2) h
  apply Subtype.ext
  unfold segmentPoint at hx hy
  by_cases ht : t.1.1 ∈ A <;> by_cases hu : u.1.1 ∈ A <;>
    simp only [ht, hu, ite_true, ite_false] at hx hy <;> linarith

theorem gluing_interior {n : ℕ+} (σ : Rotation n) (p : Triangle)
    (hp : ∀ i, barycentric p i ≠ 0)
    {x y : ST1.Flag n × Triangle} (h : Relation.EqvGen (FlagGluing σ) x y)
    (hx : x.2 = p) : x = y := by
  induction h with
  | rel x y h =>
    obtain ⟨i, hi, _⟩ := h
    exact (hp i (hx ▸ hi)).elim
  | refl => rfl
  | symm x y h ih => exact (ih ((flagGluing_point σ h).trans hx)).symm
  | trans x y z h h' ih ih' => exact (ih hx).trans (ih' ((flagGluing_point σ h).symm.trans hx))

theorem segment_zero_glued {n : ℕ+} (M : Decorated n) (t : ST1.Flag n) :
    flagInclusion M.1.val t (segmentPoint M.2 t 0) =
      flagInclusion M.1.val (across M.1.val 1 t) (segmentPoint M.2 (across M.1.val 1 t) 0) := by
  rw [segmentPoint_zero, segmentPoint_zero]
  exact Quotient.sound (Relation.EqvGen.rel _ _ ⟨1, by norm_num [barycentric], rfl⟩)

theorem segmentPoint_seam {n : ℕ+} (M : Decorated n) (t : ST1.Flag n) (s : unitInterval) :
    segmentPoint M.2 (seam M t) s = segmentPoint M.2 t s := by
  unfold segmentPoint
  have he := seam_edge M t
  simp only [he]

theorem segment_one_glued {n : ℕ+} (M : Decorated n) (t : ST1.Flag n) :
    flagInclusion M.1.val t (segmentPoint M.2 t 1) =
      flagInclusion M.1.val (seam M t) (segmentPoint M.2 (seam M t) 1) := by
  rw [segmentPoint_seam]
  apply Quotient.sound
  apply Relation.EqvGen.rel
  refine ⟨if t.1.1 ∈ M.2 then 0 else 2, ?_, rfl⟩
  exact (segmentPoint_barycentric_zero M.2 t 1 _).mpr (Or.inr ⟨rfl, rfl⟩)

theorem segment_fibers {n : ℕ+} (M : Decorated n) (t u : ST1.Flag n) (s r : unitInterval) :
    flagInclusion M.1.val t (segmentPoint M.2 t s) =
      flagInclusion M.1.val u (segmentPoint M.2 u r) ↔
    s = r ∧ (t = u ∨ (s = 0 ∧ across M.1.val 1 t = u) ∨ (s = 1 ∧ seam M t = u)) := by
  constructor
  · intro h
    have hp : segmentPoint M.2 t s = segmentPoint M.2 u r := congrArg (barycentricProjection M.1.val) h
    have hs := segmentPoint_parameter M.2 t u s r hp
    refine ⟨hs, ?_⟩
    have hh := Quotient.exact h
    by_cases hz : s = 0
    · obtain ⟨_, ht | ht⟩ := gluing_single_side M.1.val 1 (segmentPoint M.2 t s) (by
        intro j hj
        rcases (segmentPoint_barycentric_zero M.2 t s j).mp hj with hj | hj
        · exact hj.2
        · have : (0 : unitInterval) = 1 := hz.symm.trans hj.1
          exact (zero_ne_one this).elim) hh rfl
      · exact Or.inl ht
      · exact Or.inr (Or.inl ⟨hz, ht⟩)
    · by_cases ho : s = 1
      · obtain ⟨_, ht | ht⟩ := gluing_single_side M.1.val
          (if t.1.1 ∈ M.2 then 0 else 2) (segmentPoint M.2 t s) (by
          intro j hj
          rcases (segmentPoint_barycentric_zero M.2 t s j).mp hj with hj | hj
          · exact (hz hj.1).elim
          · exact hj.2) hh rfl
        · exact Or.inl ht
        · exact Or.inr (Or.inr ⟨ho, ht⟩)
      · left
        exact congrArg Prod.fst (gluing_interior M.1.val (segmentPoint M.2 t s) (by
          intro i hi
          rcases (segmentPoint_barycentric_zero M.2 t s i).mp hi with hi | hi
          · exact hz hi.1
          · exact ho hi.1) hh rfl)
  · rintro ⟨rfl, h⟩
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact segment_zero_glued M t
    · exact segment_one_glued M t

#print axioms segment_fibers
end CriticalFK.P70
