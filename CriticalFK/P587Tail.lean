import CriticalFK.P587Product

/-! The tail of the main word is independent of the disk, its coins and the helpers. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P587
open I01 S08 P574

/-- The main word with a given tail. -/
def mainInc (w : F14.Word) {H : ℕ} (τ : Fin H → RawMove) (i : Fin H) : RawMove :=
  match w[i.val]? with
  | some a => S08.forgetStep a
  | none => (List.ofFn τ)[i.val-w.length]?.getD (.left,0)

def sampleOf (p : ℕ) (z : (S03.Disk p × (ℕ → Bool)) × (Fin (F14.segmentBudget p) → RawMove)) :
    FiniteBalancedSample :=
  ⟨p, (z.1.1, List.ofFn (fun i : Fin (S03.diskLoops z.1.1) => z.1.2 i)), List.ofFn z.2⟩

lemma measurable_sampleOf (p : ℕ) : Measurable (sampleOf p) := by
  refine (measurable_from_prod_countable_left fun w => ?_)
  refine measurable_from_prod_countable_right fun D => ?_
  exact (measurable_of_countable (fun b : Fin (S03.diskLoops D) → Bool =>
    (⟨p,(D,List.ofFn b),List.ofFn w⟩ : FiniteBalancedSample))).comp
    (Measurable.of_eval fun i => measurable_pi_apply i.val)

lemma law_sampleOf (p : ℕ) : finiteBalancedLaw p = ((diskLaw p).prod
    (rawWordLaw S03.cStar S03.f S03.gTilde (F14.segmentBudget p))).map (sampleOf p) := rfl

/-- Factorization of an integral over the main sample. -/
lemma head_tail (p : ℕ) (F : FiniteBalancedSample → ℝ≥0∞)
    (hF : ∀ (z : FiniteBalancedSample) (l : List RawMove), F z = F ⟨z.1,z.2.1,l⟩)
    (B : Set (Fin (F14.segmentBudget p) → RawMove)) (S : Set FiniteBalancedSample)
    (hS : ∀ z, F (sampleOf p z) ≠ 0 → (sampleOf p z ∈ S ↔ z.2 ∈ B)) :
    ∫⁻ z, S.indicator F z ∂finiteBalancedLaw p =
      (∫⁻ z, F z ∂finiteBalancedLaw p) *
        rawWordLaw S03.cStar S03.f S03.gTilde (F14.segmentBudget p) B := by
  set τ₀ : Fin (F14.segmentBudget p) → RawMove := fun _ => (.left,0) with hτ₀
  have hm : ∀ G : FiniteBalancedSample → ℝ≥0∞, Measurable G := fun G => measurable_of_countable G
  have hf : Measurable fun D : S03.Disk p × (ℕ → Bool) => F (sampleOf p (D,τ₀)) :=
    (hm F).comp ((measurable_sampleOf p).comp (by fun_prop))
  have h0 : ∀ z : (S03.Disk p × (ℕ → Bool)) × (Fin (F14.segmentBudget p) → RawMove),
      F (sampleOf p z) = F (sampleOf p (z.1,τ₀)) := fun z => by
    rw [hF (sampleOf p z) (List.ofFn τ₀)]; rfl
  rw [law_sampleOf, lintegral_map (hm _) (measurable_sampleOf p),
    lintegral_map (hm _) (measurable_sampleOf p)]
  have e1 : ∀ z : (S03.Disk p × (ℕ → Bool)) × (Fin (F14.segmentBudget p) → RawMove),
      S.indicator F (sampleOf p z) = F (sampleOf p (z.1,τ₀)) * B.indicator 1 z.2 := by
    intro z
    by_cases hz : F (sampleOf p z) = 0
    · rw [← h0 z, hz, zero_mul]
      unfold Set.indicator
      split_ifs <;> simp [hz]
    · by_cases hB : z.2 ∈ B
      · rw [Set.indicator_of_mem ((hS z hz).2 hB), Set.indicator_of_mem hB, ← h0 z]; simp
      · rw [Set.indicator_of_notMem (fun h => hB ((hS z hz).1 h)), Set.indicator_of_notMem hB,
          mul_zero]
  simp_rw [e1]
  rw [lintegral_prod_mul hf.aemeasurable (measurable_one.indicator .of_discrete).aemeasurable,
    lintegral_indicator_one .of_discrete]
  congr 1
  simp_rw [h0]
  have := lintegral_prod_mul (μ := diskLaw p)
    (ν := rawWordLaw S03.cStar S03.f S03.gTilde (F14.segmentBudget p)) hf.aemeasurable
    (g := fun _ => 1) aemeasurable_const
  simpa using this.symm

/-- Given the main word, an event of the helpers is independent of the main increments. -/
theorem main_independent {d p : ℕ} (A : Set HelperSample) (w : F14.Word)
    (hA : ∀ (z : FiniteBalancedSample) (l : List RawMove) (ω : Tapes),
      withTapes d z ω ∈ A ↔ withTapes d ⟨z.1,z.2.1,l⟩ ω ∈ A)
    (E : Set (Fin (F14.segmentBudget p) → RawMove)) :
    helperLaw d p {x | x.main.word = w ∧ x ∈ A ∧
        (fun i : Fin (F14.segmentBudget p) => x.main.increment i) ∈ E} =
      helperLaw d p {x | x.main.word = w ∧ x ∈ A} *
        rawWordLaw S03.cStar S03.f S03.gTilde (F14.segmentBudget p) {τ | mainInc w τ ∈ E} := by
  rw [helperLaw_apply, helperLaw_apply]
  set F : FiniteBalancedSample → ℝ≥0∞ := fun z =>
    tapeLaw (withTapes d z ⁻¹' {x | x.main.word = w ∧ x ∈ A}) with hFd
  set S : Set FiniteBalancedSample :=
    {z | (fun i : Fin (F14.segmentBudget p) => z.increment i) ∈ E} with hSd
  rw [← head_tail p F ?_ {τ | mainInc w τ ∈ E} S ?_]
  · refine lintegral_congr fun z => ?_
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      exact congrArg (fun S : Set Tapes => tapeLaw S) (Set.ext fun ω => ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,hz⟩⟩)
    · rw [Set.indicator_of_notMem hz]
      have : withTapes d z ⁻¹' {x | x.main.word = w ∧ x ∈ A ∧
          (fun i : Fin (F14.segmentBudget p) => x.main.increment i) ∈ E} = ∅ :=
        eq_empty_of_forall_notMem fun ω h => hz h.2.2
      rw [this, measure_empty]
  · intro z l
    exact congrArg (fun S : Set Tapes => tapeLaw S) (Set.ext fun ω => and_congr Iff.rfl (hA z l ω))
  · intro z hz
    have hw : (sampleOf p z).word = w := by
      by_contra hc
      refine hz ?_
      have : withTapes d (sampleOf p z) ⁻¹' {x | x.main.word = w ∧ x ∈ A} = ∅ :=
        eq_empty_of_forall_notMem fun ω h => hc h.1
      rw [hFd]; dsimp only; rw [this, measure_empty]
    have : (fun i : Fin (F14.segmentBudget p) => (sampleOf p z).increment i) = mainInc w z.2 := by
      funext i
      unfold FiniteBalancedSample.increment mainInc
      rw [hw]; rfl
    change (fun i : Fin (F14.segmentBudget p) => (sampleOf p z).increment i) ∈ E ↔ _
    rw [this]; rfl

end CriticalFK.P587
