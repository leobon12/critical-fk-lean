import CriticalFK.P1498
import CriticalFK.P1829Seeds
import CriticalFK.P660Resample

/-! P2065: one coin of the list, one sign of the loops. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P2065
open I01 S03 F14 P1498

instance fair_prob : IsProbabilityMeasure S08.fairSide := by
  constructor
  simp [S08.fairSide, ENNReal.inv_two_add_inv_two]

theorem fair_int (f : Bool → ℝ≥0∞) : ∫⁻ b, f b ∂S08.fairSide = 1/2 * f false + 1/2 * f true := by
  rw [S08.fairSide, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac, lintegral_dirac]; rfl

/-- The law of the signs of the loops. -/
def signLaw : Measure (ℕ → Bool) := Measure.infinitePi fun _ : ℕ => S08.fairSide

instance : IsProbabilityMeasure signLaw := by unfold signLaw; infer_instance

/-- Seeds with prescribed signs. -/
def seedOf (s : ℕ → Bool) : Seeds := fun q => if s q.2.2 then 0 else 1

theorem sign_seedOf (s : ℕ → Bool) (i : ℕ) : loopSign (seedOf s) i = s i := by
  unfold loopSign seedOf; cases s i <;> norm_num

theorem seedOf_measurable : Measurable seedOf :=
  measurable_pi_iff.2 fun q => (Measurable.of_discrete (f := fun b : Bool => if b then (0:ℝ) else 1)).comp (measurable_pi_apply q.2.2)

/-- Draw one sign anew. -/
theorem sign_split (i : ℕ) {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    signLaw A = 1/2 * signLaw {s | Function.update s i false ∈ A} + 1/2 * signLaw {s | Function.update s i true ∈ A} := by
  have h := P660.resample_one S08.fairSide i
  have hm : Measurable fun p : (ℕ → Bool) × Bool => Function.update p.1 i p.2 := by
    refine measurable_pi_iff.2 fun j => ?_
    by_cases hj : j = i
    · subst hj; simpa using measurable_snd
    · simp only [Function.update_of_ne hj]; exact (measurable_pi_apply j).comp measurable_fst
  have h2 : signLaw A = (signLaw.prod S08.fairSide) ((fun p : (ℕ → Bool) × Bool => Function.update p.1 i p.2) ⁻¹' A) := by
    conv_lhs => rw [signLaw, ← h, Measure.map_apply hm hA]
    rfl
  rw [h2, Measure.prod_apply_symm (hm hA), fair_int]; rfl

/-- The first coin of the list. -/
theorem tape_split (m : ℕ) (A : Set (List Bool)) :
    tape (m+1) A = 1/2 * tape m {c | false :: c ∈ A} + 1/2 * tape m {c | true :: c ∈ A} := by
  have key : ∀ b, tape m {c | b :: c ∈ A} * (1/2) = (Measure.pi fun _ : Fin (m+1) => coinLaw) {u | u 0 = b ∧ List.ofFn u ∈ A} := by
    intro b
    rw [tape, Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete)]
    have h := measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => coinLaw) 0
    have h2 : {u : Fin (m+1) → Bool | u 0 = b ∧ List.ofFn u ∈ A} = MeasurableEquiv.piFinSuccAbove (fun _ => Bool) 0 ⁻¹'
        ({b} ×ˢ (List.ofFn ⁻¹' {c | b :: c ∈ A})) := by
      ext u
      simp only [MeasurableEquiv.piFinSuccAbove, List.ofFn_succ, mem_ofPred_eq, mem_preimage, mem_prod, mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h1]; exact h2⟩
      · rintro ⟨h1, h2⟩
        have h1 : u 0 = b := h1
        exact ⟨h1, by rw [h1]; exact h2⟩
    rw [h2, h.measure_preimage (MeasurableSet.of_discrete).nullMeasurableSet, Measure.prod_prod, coin_atom, mul_comm]
  rw [mul_comm, key, mul_comm (1/2 : ℝ≥0∞), key, tape, Measure.map_apply (measurable_of_countable _) (MeasurableSet.of_discrete),
    ← measure_union (Set.disjoint_left.2 fun u h1 h2 => by have := h1.1.symm.trans h2.1; cases this) (MeasurableSet.of_discrete)]
  congr 1
  ext u
  simp only [mem_preimage, mem_union, mem_ofPred_eq]
  cases u 0 <;> simp

/-- One more letter in front. -/
theorem cons_le {A B L : Type*} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure A) (ν : Measure B) (f : A → List L) (g : B → List L)
    (h : ∀ w, μ {a | f a = w} ≤ ν {b | g b = w}) (x : L) (w : List L) : μ {a | x :: f a = w} ≤ ν {b | x :: g b = w} := by
  cases w with
  | nil => simp
  | cons y w =>
    by_cases hx : x = y
    · subst hx; simpa using h w
    · simp [hx]

end CriticalFK.P2065
