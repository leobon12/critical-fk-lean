import CriticalFK.P70FlagHausdorff
import CriticalFK.P70Perimeters

noncomputable section
open scoped Classical
open Set Topology
namespace CriticalFK.P70
open ST1 S03

theorem flagGluing_point {n : ℕ+} (σ : Rotation n) {x y : ST1.Flag n × Triangle}
    (h : Relation.EqvGen (FlagGluing σ) x y) : x.2 = y.2 := by
  exact congrArg (barycentricProjection σ) (Quotient.sound h)

theorem gluing_single_side {n : ℕ+} (σ : Rotation n) (i : Fin 3) (p : Triangle)
    (hp : ∀ j, barycentric p j = 0 → j = i)
    {x y : ST1.Flag n × Triangle} (h : Relation.EqvGen (FlagGluing σ) x y)
    (hx : x.2 = p) : y.2 = p ∧ (x.1 = y.1 ∨ across σ i x.1 = y.1) := by
  induction h with
  | rel x y h =>
    obtain ⟨j, hj, rfl⟩ := h
    have he := hp j (hx ▸ hj)
    subst j
    exact ⟨hx, Or.inr rfl⟩
  | refl => exact ⟨hx, Or.inl rfl⟩
  | symm x y h ih =>
    have hy := (flagGluing_point σ h).trans hx
    obtain ⟨_, he | he⟩ := ih hy
    · exact ⟨hy, Or.inl he.symm⟩
    · exact ⟨hy, Or.inr (by rw [← he]; exact across_involutive σ i _)⟩
  | trans x y z h h' ih ih' =>
    obtain ⟨hy, he⟩ := ih hx
    obtain ⟨hz, hf⟩ := ih' hy
    refine ⟨hz, ?_⟩
    rcases he with he | he <;> rcases hf with hf | hf
    · exact Or.inl (he.trans hf)
    · exact Or.inr (by rw [he, hf])
    · exact Or.inr (he.trans hf)
    · exact Or.inl (by rw [← hf, ← he, across_involutive])

theorem segmentPoint_continuous {n : ℕ+} (A : Finset (Edge n)) (t : ST1.Flag n) :
    Continuous (segmentPoint A t) := by
  unfold segmentPoint
  split <;> fun_prop

theorem segmentPoint_injective {n : ℕ+} (A : Finset (Edge n)) (t : ST1.Flag n) :
    Function.Injective (segmentPoint A t) := by
  intro s r h
  have he := congrArg (fun p : Triangle => p.val.1) h
  apply Subtype.ext
  unfold segmentPoint at he
  split at he <;> dsimp at he <;> linarith

theorem segmentPoint_zero {n : ℕ+} (A : Finset (Edge n)) (t : ST1.Flag n) :
    segmentPoint A t 0 = ⟨(0, 1/3), by norm_num [triangleSet]⟩ := by
  unfold segmentPoint
  split <;> apply Subtype.ext <;> norm_num

theorem segmentPoint_barycentric_zero {n : ℕ+} (A : Finset (Edge n))
    (t : ST1.Flag n) (s : unitInterval) (i : Fin 3) :
    barycentric (segmentPoint A t s) i = 0 ↔
      (s = 0 ∧ i = 1) ∨ (s = 1 ∧ i = if t.1.1 ∈ A then 0 else 2) := by
  have h0 := s.property.1
  have h1 := s.property.2
  have hz : s = 0 ↔ s.val = 0 := Subtype.ext_iff
  have ho : s = 1 ↔ s.val = 1 := Subtype.ext_iff
  rw [hz, ho]
  unfold segmentPoint
  split <;> fin_cases i <;> simp [barycentric]
  all_goals try simp only [hz, ho]
  all_goals first | (constructor <;> intro h <;> linarith) | (intro h; linarith)

#print axioms segmentPoint_barycentric_zero
end CriticalFK.P70
