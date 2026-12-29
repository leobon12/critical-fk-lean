import CriticalFK.P32RangeCoding
import CriticalFK.P32BrownianAffine

/-! Borel coding of avoidance by translated and reflected closed ranges. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical

namespace CriticalFK.P32.RangeCoding

def transform (a : ℝ) (e : Bool) (x : Seq) : Seq := fun p => Affine.map a e (x p)

lemma measurable_transform (a : ℝ) (e : Bool) : Measurable (transform a e) :=
  measurable_pi_iff.2 fun p => (Affine.measurable_map a e).comp (measurable_pi_apply p)

lemma closure_transform (a : ℝ) (e : Bool) (x : Seq) :
    closure (range (transform a e x)) = Affine.map a e '' closure (range x) := by
  change closure (range (Affine.map a e ∘ x)) = _
  rw [range_comp, Affine.closure_image]

def bothTransform (a b : ℝ) (e₁ e₂ : Bool) (z : Seq × Seq) : Seq × Seq :=
  (transform a e₁ z.1, transform b e₂ z.2)

lemma measurable_bothTransform (a b : ℝ) (e₁ e₂ : Bool) :
    Measurable (bothTransform a b e₁ e₂) :=
  ((measurable_transform a e₁).comp measurable_fst).prodMk
    ((measurable_transform b e₂).comp measurable_snd)

def onlyPoint (c : ℝ) : Set (Seq × Seq) :=
  bothTransform (-c) (-c) false false ⁻¹' avoidsPositive ∩
  bothTransform c c true true ⁻¹' avoidsPositive

lemma measurableSet_onlyPoint (c : ℝ) : MeasurableSet (onlyPoint c) :=
  ((measurable_bothTransform _ _ _ _) measurableSet_avoidsPositive).inter
    ((measurable_bothTransform _ _ _ _) measurableSet_avoidsPositive)

lemma mem_onlyPoint_iff (c : ℝ) (x y : Seq) :
    (x, y) ∈ onlyPoint c ↔ closure (range x) ∩ closure (range y) ⊆ {c} := by
  change (bothTransform (-c) (-c) false false (x, y) ∈ avoidsPositive ∧
    bothTransform c c true true (x, y) ∈ avoidsPositive) ↔ _
  simp only [bothTransform, mem_avoidsPositive_iff, closure_transform]
  constructor
  · rintro ⟨hlo, hhi⟩ z hz
    have h₁ := hlo (Affine.map (-c) false z) ⟨⟨z, hz.1, rfl⟩, ⟨z, hz.2, rfl⟩⟩
    have h₂ := hhi (Affine.map c true z) ⟨⟨z, hz.1, rfl⟩, ⟨z, hz.2, rfl⟩⟩
    simp only [Affine.map, Bool.false_eq_true, ↓reduceIte] at h₁ h₂
    exact mem_singleton_iff.2 (by linarith)
  · intro h
    constructor
    · rintro z ⟨⟨u, hu, rfl⟩, ⟨v, hv, he⟩⟩
      have huv : v = u := by
        simp only [Affine.map, Bool.false_eq_true, ↓reduceIte] at he
        linarith
      subst v
      have heq := mem_singleton_iff.1 (h ⟨hu, hv⟩)
      simp [Affine.map, heq]
    · rintro z ⟨⟨u, hu, rfl⟩, ⟨v, hv, he⟩⟩
      have huv : v = u := by
        simp only [Affine.map, ↓reduceIte] at he
        linarith
      subst v
      have heq := mem_singleton_iff.1 (h ⟨hu, hv⟩)
      simp [Affine.map, heq]

def affineGood (a b : ℝ) (e₁ e₂ : Bool) : Set (Seq × Seq) :=
  bothTransform a b e₁ e₂ ⁻¹' (onlyPoint a ∩ onlyPoint b)

lemma measurableSet_affineGood (a b : ℝ) (e₁ e₂ : Bool) :
    MeasurableSet (affineGood a b e₁ e₂) :=
  (measurable_bothTransform _ _ _ _)
    ((measurableSet_onlyPoint _).inter (measurableSet_onlyPoint _))

lemma mem_affineGood_iff (a b : ℝ) (e₁ e₂ : Bool) (x y : Seq) :
    (x, y) ∈ affineGood a b e₁ e₂ ↔
      Affine.map a e₁ '' closure (range x) ∩ Affine.map b e₂ '' closure (range y)
        ⊆ {z | z = a ∧ z = b} := by
  change ((transform a e₁ x, transform b e₂ y) ∈ onlyPoint a ∧
    (transform a e₁ x, transform b e₂ y) ∈ onlyPoint b) ↔ _
  rw [mem_onlyPoint_iff, mem_onlyPoint_iff, closure_transform, closure_transform]
  constructor
  · rintro ⟨ha, hb⟩ z hz
    exact ⟨mem_singleton_iff.1 (ha hz), mem_singleton_iff.1 (hb hz)⟩
  · intro h
    exact ⟨fun _ hz => (h hz).1, fun _ hz => (h hz).2⟩

#print axioms mem_affineGood_iff

end CriticalFK.P32.RangeCoding
