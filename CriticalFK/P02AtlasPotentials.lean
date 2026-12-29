import CriticalFK.P02LocalComparison

/-! Compatible length metrics on an open atlas admit bounded distance potentials.
These potentials exclude shortcuts through other charts in a finite-chain metric. -/
noncomputable section
open Set Filter Topology IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P02
namespace Atlas

structure Data (U : Window) where
  Index : Type
  window : Index → Window
  sub : ∀ i, window i ≤ U
  distance : ∀ i, Distance (window i)
  regular : ∀ i, IsLocalLengthMetric (distance i)
  compatible : ∀ i j (x : window i), (x : ℂ) ∈ (window j : Set ℂ) →
    ∃ O : Set ℂ, IsOpen O ∧ (x : ℂ) ∈ O ∧
      ∃ (hi : O ⊆ (window i : Set ℂ)) (hj : O ⊆ (window j : Set ℂ)),
      ∀ (y : ℂ) (hy : y ∈ O) (z : ℂ) (hz : z ∈ O),
        distance i (⟨y, hi hy⟩, ⟨z, hi hz⟩) = distance j (⟨y, hj hy⟩, ⟨z, hj hz⟩)


namespace Data
variable {U : Window} (A : Data U)

def inclusion (i : A.Index) : C(A.window i, U) :=
  ⟨fun x => ⟨x.1, A.sub i x.2⟩, continuous_subtype_val.subtype_mk _⟩

def potential (i : A.Index) (x : A.window i) (b : ℝ≥0∞) (z : U) : ℝ≥0∞ :=
  if hz : z.1 ∈ (A.window i : Set ℂ) then min b (A.distance i (x, ⟨z, hz⟩)) else b

@[simp] theorem potential_inclusion (i : A.Index) (x y : A.window i) (b : ℝ≥0∞) :
    A.potential i x b (A.inclusion i y) = min b (A.distance i (x, y)) := by
  dsimp [potential, inclusion]
  split_ifs with hy
  · rfl
  · exact (hy y.2).elim

@[simp] theorem potential_self (i : A.Index) (x : A.window i) (b : ℝ≥0∞) :
    A.potential i x b (A.inclusion i x) = 0 := by
  simp [A.regular i |>.metric.1]

theorem potential_eq_of_not_mem (i : A.Index) (x : A.window i) (b : ℝ≥0∞)
    (K : Set ℂ) (hball : ∀ z : A.window i, A.distance i (x, z) < b → (z : ℂ) ∈ K)
    {z : U} (hz : (z : ℂ) ∉ K) : A.potential i x b z = b := by
  unfold potential
  split_ifs with hm
  · exact min_eq_left (le_of_not_gt (fun hh => hz (hball ⟨z, hm⟩ hh)))
  · rfl

theorem potential_step (i : A.Index) (x : A.window i) (b : ℝ≥0∞)
    (K : Set ℂ) (hK : IsClosed K) (hKW : K ⊆ (A.window i : Set ℂ))
    (hball : ∀ z : A.window i, A.distance i (x, z) < b → (z : ℂ) ∈ K)
    (j : A.Index) (u v : A.window j) :
    A.potential i x b (A.inclusion j v) ≤
      A.potential i x b (A.inclusion j u) + A.distance j (u, v) := by
  apply potential_le_add_distance_of_local (A.distance j) (A.regular j)
    (fun z => A.potential i x b (A.inclusion j z)) _ u v
  intro z
  by_cases hz : (z : ℂ) ∈ (A.window i : Set ℂ)
  · obtain ⟨O, ho, hzO, hOi, hOj, he⟩ := A.compatible i j ⟨z, hz⟩ z.2
    refine ⟨Subtype.val ⁻¹' O, (ho.preimage continuous_subtype_val).mem_nhds hzO,
      fun y hy w hw => ?_⟩
    have hyy : (A.inclusion j y).1 ∈ (A.window i : Set ℂ) := hOi hy
    have hww : (A.inclusion j w).1 ∈ (A.window i : Set ℂ) := hOi hw
    simp only [potential, dif_pos hyy, dif_pos hww]
    change min b (A.distance i (x, ⟨w.1, hww⟩)) ≤
      min b (A.distance i (x, ⟨y.1, hyy⟩)) + A.distance j (y, w)
    by_cases hmin : b ≤ A.distance i (x, ⟨y, hyy⟩)
    · rw [min_eq_left hmin]
      exact (min_le_left _ _).trans le_self_add
    · rw [min_eq_right (le_of_not_ge hmin)]
      apply (min_le_right _ _).trans
      have ht := (A.regular i).metric.2.2.2 x ⟨y, hyy⟩ ⟨w, hww⟩
      rwa [he y hy w hw] at ht
  · have hzK : (z : ℂ) ∉ K := fun h => hz (hKW h)
    refine ⟨Subtype.val ⁻¹' Kᶜ,
      (hK.isOpen_compl.preimage continuous_subtype_val).mem_nhds hzK,
      fun y hy w hw => ?_⟩
    rw [A.potential_eq_of_not_mem i x b K hball (z := A.inclusion j y) hy,
      A.potential_eq_of_not_mem i x b K hball (z := A.inclusion j w) hw]
    exact le_self_add

/-- The only property of chains used for the lower bound. -/
def DominatesPotentials (k : U → U → ℝ≥0∞) : Prop :=
  ∀ φ : U → ℝ≥0∞,
    (∀ i (x y : A.window i), φ (A.inclusion i y) ≤
      φ (A.inclusion i x) + A.distance i (x, y)) →
    ∀ x y, φ y ≤ φ x + k x y

theorem potential_le (k : U → U → ℝ≥0∞) (hk : A.DominatesPotentials k)
    (i : A.Index) (x : A.window i) (b : ℝ≥0∞)
    (K : Set ℂ) (hK : IsClosed K) (hKW : K ⊆ (A.window i : Set ℂ))
    (hball : ∀ z : A.window i, A.distance i (x, z) < b → (z : ℂ) ∈ K)
    (z : U) : A.potential i x b z ≤ k (A.inclusion i x) z := by
  simpa only [A.potential_self, zero_add] using
    hk (A.potential i x b) (A.potential_step i x b K hK hKW hball) (A.inclusion i x) z

end Data
end Atlas
end CriticalFK.P02
