import CriticalFK.P395Kernel
import CriticalFK.P573Mixing

/-! P1401: revelations one after the other. If under the reference every new observation has a
kernel which reads only the retained prior, the conditional costs add up to at most the full
relative entropy. All spaces are countable and discrete. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set InformationTheory
open scoped Classical ENNReal
namespace CriticalFK.P1401

/-- Given `X`, the law of `Y` is `K`. -/
def Cond {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    (R : Measure Ω) (X : Ω → A) (Y : Ω → B) (K : Kernel A B) : Prop :=
  R.map (fun ω => (X ω, Y ω)) = R.map X ⊗ₘ K

section
variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  [Countable Ω] [DiscreteMeasurableSpace Ω]
  [Countable A] [DiscreteMeasurableSpace A] [Countable B] [DiscreteMeasurableSpace B]

theorem cond_iff (R : Measure Ω) [IsProbabilityMeasure R] (X : Ω → A) (Y : Ω → B) (K : Kernel A B)
    [IsMarkovKernel K] :
    Cond R X Y K ↔ ∀ a b, R {ω | X ω = a ∧ Y ω = b} = R {ω | X ω = a} * K a {b} := by
  have h1 : ∀ a b, R.map (fun ω => (X ω, Y ω)) {(a,b)} = R {ω | X ω = a ∧ Y ω = b} := fun a b => by
    rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    congr 1; ext ω; simp
  have : IsProbabilityMeasure (R.map X) := P397.map_probability (measurable_of_countable _).aemeasurable
  have h2 : ∀ a b, (R.map X ⊗ₘ K) {(a,b)} = R {ω | X ω = a} * K a {b} := fun a b => by
    rw [P573.compProd_atom, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    rfl
  constructor
  · intro h a b
    rw [← h1, ← h2, h]
  · intro h
    refine Measure.ext_of_singleton ?_
    rintro ⟨a,b⟩
    rw [h1, h2, h]

/-- A richer prior may be forgotten: it is enough to test the classes of any reader `S` which
determines `X` up to a null set. -/
theorem cond_coarsen {σ : Type*} (R : Measure Ω) [IsProbabilityMeasure R] (S : Ω → σ) (X : Ω → A)
    (Y : Ω → B) (K : Kernel A B) [IsMarkovKernel K] (N : Set Ω) (hN : R Nᶜ = 0)
    (hX : ∀ x ∈ N, ∀ y ∈ N, S x = S y → X x = X y)
    (h : ∀ x₀ ∈ N, ∀ b, R {x | S x = S x₀ ∧ Y x = b} = R {x | S x = S x₀} * K (X x₀) {b}) :
    Cond R X Y K := by
  rw [cond_iff]
  intro a b
  let T := Quotient (Setoid.ker S)
  have hsum : ∀ E : Set Ω, R E = ∑' q : T, R {x | x ∈ E ∧ (Quotient.mk (Setoid.ker S) x) = q} := by
    intro E
    rw [← measure_iUnion ?_ fun _ => .of_discrete]
    · congr 1; ext x; simp
    · intro q q' hq
      rw [Function.onFun, Set.disjoint_left]
      exact fun x h1 h2 => hq (h1.2.symm.trans h2.2)
  rw [hsum {ω | X ω = a ∧ Y ω = b}, hsum {ω | X ω = a}, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun q => ?_
  have hae : ∀ᵐ x ∂ R, x ∈ N := hN
  by_cases hq : ∃ x₀ ∈ N, (Quotient.mk (Setoid.ker S) x₀) = q ∧ X x₀ = a
  · obtain ⟨x₀,h0,rfl,rfl⟩ := hq
    have e : ∀ x ∈ N, (Quotient.mk (Setoid.ker S) x = Quotient.mk (Setoid.ker S) x₀ ↔ S x = S x₀) :=
      fun x _ => Quotient.eq (r := Setoid.ker S)
    have e1 : R {x | x ∈ {ω | X ω = X x₀ ∧ Y ω = b} ∧
        Quotient.mk (Setoid.ker S) x = Quotient.mk (Setoid.ker S) x₀} =
        R {x | S x = S x₀ ∧ Y x = b} := by
      refine measure_congr ?_
      filter_upwards [hae] with x hx
      refine propext ?_
      change (X x = X x₀ ∧ Y x = b) ∧ _ ↔ _ ∧ Y x = b
      rw [e x hx]
      exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hX x hx x₀ h0 h.1,h.2⟩,h.1⟩⟩
    have e2 : R {x | x ∈ {ω | X ω = X x₀} ∧
        Quotient.mk (Setoid.ker S) x = Quotient.mk (Setoid.ker S) x₀} = R {x | S x = S x₀} := by
      refine measure_congr ?_
      filter_upwards [hae] with x hx
      refine propext ?_
      change X x = X x₀ ∧ _ ↔ _
      rw [e x hx]
      exact ⟨fun h => h.2, fun h => ⟨hX x hx x₀ h0 h,h⟩⟩
    rw [e1, e2, h x₀ h0]
  · have h0 : R {x | x ∈ {ω | X ω = a} ∧ Quotient.mk (Setoid.ker S) x = q} = 0 := by
      refine measure_mono_null (fun x hx => ?_) hN
      exact fun hxN => hq ⟨x,hxN,hx.2,hx.1⟩
    rw [h0, zero_mul]
    refine measure_mono_null ?_ h0
    rintro x ⟨⟨h1,-⟩,h2⟩
    exact ⟨h1,h2⟩

/-- Add an independent variable `T` which may be read by the observations. -/
theorem cond_prod {T : Type*} [MeasurableSpace T] [Countable T] [DiscreteMeasurableSpace T]
    (R : Measure Ω) [IsProbabilityMeasure R] (ν : Measure T) [IsProbabilityMeasure ν]
    (X : Ω × T → A) (Y : Ω × T → B) (K : Kernel A B) [IsMarkovKernel K]
    (h : ∀ t, Cond R (fun x => X (x,t)) (fun x => Y (x,t)) K) : Cond (R.prod ν) X Y K := by
  rw [cond_iff]
  intro a b
  rw [Measure.prod_apply_symm .of_discrete, Measure.prod_apply_symm .of_discrete,
    ← lintegral_mul_const _ (measurable_of_countable _)]
  exact lintegral_congr fun t => (cond_iff R _ _ K).1 (h t) a b

/-! ### Chain rule -/

/-- One revelation. -/
theorem chain_step (Q R : Measure (A × B)) [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (K : Kernel A B) [IsMarkovKernel K] (hR : R = R.map Prod.fst ⊗ₘ K) :
    klDiv Q R = klDiv (Q.map Prod.fst) (R.map Prod.fst) + klDiv Q (Q.map Prod.fst ⊗ₘ K) := by
  obtain ⟨z⟩ : Nonempty (A × B) := nonempty_of_isProbabilityMeasure Q
  have : Nonempty B := ⟨z.2⟩
  have i1 : IsProbabilityMeasure (Q.map Prod.fst) :=
    P397.map_probability (measurable_of_countable _).aemeasurable
  have i2 : IsProbabilityMeasure (R.map Prod.fst) :=
    P397.map_probability (measurable_of_countable _).aemeasurable
  have hQ : Q = Q.map Prod.fst ⊗ₘ Q.condKernel := (Q.disintegrate Q.condKernel).symm
  have h := klDiv_compProd_eq_add (Q.map Prod.fst) (R.map Prod.fst) Q.condKernel K
  rw [← hQ, ← hR] at h
  exact h

/-- Forget the part of the prior which the kernel does not read. -/
theorem forget_prior {H : Type*} [MeasurableSpace H] [Countable H] [DiscreteMeasurableSpace H]
    (Q : Measure Ω) [IsProbabilityMeasure Q] (P : Ω → H) (X : Ω → A) (Y : Ω → B)
    (K : Kernel A B) [IsMarkovKernel K] :
    klDiv (Q.map fun ω => (X ω, Y ω)) (Q.map X ⊗ₘ K) ≤
      klDiv (Q.map fun ω => ((P ω, X ω), Y ω))
        (Q.map (fun ω => (P ω, X ω)) ⊗ₘ K.comap Prod.snd measurable_snd) := by
  let g : (H × A) × B → A × B := fun z => (z.1.2, z.2)
  have i1 : IsProbabilityMeasure (Q.map fun ω => ((P ω, X ω), Y ω)) :=
    P397.map_probability (measurable_of_countable _).aemeasurable
  have i2 : IsProbabilityMeasure (Q.map fun ω => (P ω, X ω)) :=
    P397.map_probability (measurable_of_countable _).aemeasurable
  have h := klDiv_map_le (Q.map fun ω => ((P ω, X ω), Y ω))
    (Q.map (fun ω => (P ω, X ω)) ⊗ₘ K.comap Prod.snd measurable_snd)
    (g := g) (measurable_of_countable _)
  have e1 : (Q.map fun ω => ((P ω, X ω), Y ω)).map g = Q.map fun ω => (X ω, Y ω) := by
    rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]; rfl
  have e2 : (Q.map (fun ω => (P ω, X ω)) ⊗ₘ K.comap Prod.snd measurable_snd).map g =
      Q.map X ⊗ₘ K := by
    refine Measure.ext fun s hs => ?_
    have : IsProbabilityMeasure (Q.map X) :=
      P397.map_probability (measurable_of_countable _).aemeasurable
    rw [Measure.map_apply (measurable_of_countable _) hs, Measure.compProd_apply .of_discrete,
      Measure.compProd_apply hs, lintegral_map (measurable_of_countable _)
        (measurable_of_countable _), lintegral_map (measurable_of_countable _)
        (measurable_of_countable _)]
    rfl
  rwa [e1, e2] at h

end

/-! ### Many revelations -/

/-- A list of earlier revelations, as a discrete space. -/
def Hist (C : Type*) := List C
instance {C : Type*} : MeasurableSpace (Hist C) := ⊤
instance {C : Type*} : DiscreteMeasurableSpace (Hist C) := ⟨fun _ => trivial⟩
instance {C : Type*} [Countable C] : Countable (Hist C) := inferInstanceAs (Countable (List C))

variable {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  [Countable Ω] [DiscreteMeasurableSpace Ω]
  [Countable A] [DiscreteMeasurableSpace A] [Countable B] [DiscreteMeasurableSpace B]

def hist (X : ℕ → Ω → A) (Y : ℕ → Ω → B) : ℕ → Ω → Hist (A × B)
  | 0, _ => ([] : List _)
  | n+1, ω => ((X n ω, Y n ω) :: (hist X Y n ω : List _) : List _)

omit [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] [Countable Ω]
  [DiscreteMeasurableSpace Ω] [Countable A] [DiscreteMeasurableSpace A] [Countable B]
  [DiscreteMeasurableSpace B] in
theorem hist_congr (X : ℕ → Ω → A) (Y : ℕ → Ω → B) {n : ℕ} {x y : Ω}
    (h : ∀ j < n, X j x = X j y ∧ Y j x = Y j y) : hist X Y n x = hist X Y n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [hist, (h n (by omega)).1, (h n (by omega)).2, ih fun j hj => h j (by omega)]
    rfl

theorem chain (Q R : Measure Ω) [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (X : ℕ → Ω → A) (Y : ℕ → Ω → B) (K : Kernel A B) [IsMarkovKernel K] (n : ℕ)
    (h : ∀ j < n, Cond R (fun ω => (hist X Y j ω, X j ω)) (Y j)
      (K.comap Prod.snd measurable_snd)) :
    ∑ j ∈ Finset.range n, klDiv (Q.map fun ω => (X j ω, Y j ω)) (Q.map (X j) ⊗ₘ K) ≤
      klDiv (Q.map (hist X Y n)) (R.map (hist X Y n)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : ∀ {D : Type _} [MeasurableSpace D] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (f : Ω → D), IsProbabilityMeasure (μ.map f) := fun μ _ f =>
      P397.map_probability (measurable_of_countable _).aemeasurable
    let Z : Ω → (Hist (A × B) × A) × B := fun ω => ((hist X Y n ω, X n ω), Y n ω)
    let g : Hist (A × B) → Option ((Hist (A × B) × A) × B) := fun l => match (l : List (A × B)) with
      | [] => none
      | c :: l => some (((l : List _), c.1), c.2)
    let k : (Hist (A × B) × A) × B → Hist (A × B) := fun z => ((z.1.2,z.2) :: (z.1.1 : List _) : List _)
    let _ : MeasurableSpace (Option ((Hist (A × B) × A) × B)) := ⊤
    have : DiscreteMeasurableSpace (Option ((Hist (A × B) × A) × B)) := ⟨fun _ => trivial⟩
    obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure Q
    let g' : Hist (A × B) → (Hist (A × B) × A) × B := fun l => (g l).getD (Z ω₀)
    have hg : ∀ ω, g' (hist X Y (n+1) ω) = Z ω := fun ω => rfl
    have e : ∀ μ : Measure Ω, (μ.map (hist X Y (n+1))).map g' = μ.map Z := fun μ => by
      rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]; rfl
    have i1 := hm Q (hist X Y (n+1))
    have i2 := hm R (hist X Y (n+1))
    have i3 := hm Q Z
    have i4 := hm R Z
    have h1 := klDiv_map_le (Q.map (hist X Y (n+1))) (R.map (hist X Y (n+1)))
      (g := g') (measurable_of_countable _)
    rw [e, e] at h1
    have f1 : ∀ μ : Measure Ω, (μ.map Z).map Prod.fst = μ.map fun ω => (hist X Y n ω, X n ω) :=
      fun μ => by
        rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]; rfl
    have h2 := chain_step (Q.map Z) (R.map Z) (K.comap Prod.snd measurable_snd) (by
      rw [f1]; exact h n (by omega))
    rw [f1, f1] at h2
    have i5 := hm Q fun ω => (hist X Y n ω, X n ω)
    have i6 := hm R fun ω => (hist X Y n ω, X n ω)
    have h3 := klDiv_map_le (Q.map fun ω => (hist X Y n ω, X n ω))
      (R.map fun ω => (hist X Y n ω, X n ω)) (g := Prod.fst) (measurable_of_countable _)
    have f2 : ∀ μ : Measure Ω, (μ.map fun ω => (hist X Y n ω, X n ω)).map Prod.fst =
        μ.map (hist X Y n) := fun μ => by
      rw [Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]; rfl
    rw [f2, f2] at h3
    rw [Finset.sum_range_succ]
    refine le_trans (add_le_add ((ih fun j hj => h j (by omega)).trans h3)
      (forget_prior Q (hist X Y n) (X n) (Y n) K)) (le_of_eq_of_le h2.symm h1)

theorem chain_le (Q R : Measure Ω) [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    (X : ℕ → Ω → A) (Y : ℕ → Ω → B) (K : Kernel A B) [IsMarkovKernel K] (n : ℕ)
    (h : ∀ j < n, Cond R (fun ω => (hist X Y j ω, X j ω)) (Y j)
      (K.comap Prod.snd measurable_snd)) :
    ∑ j ∈ Finset.range n, klDiv (Q.map fun ω => (X j ω, Y j ω)) (Q.map (X j) ⊗ₘ K) ≤
      klDiv Q R :=
  (chain Q R X Y K n h).trans (klDiv_map_le _ _ (measurable_of_countable _))

end CriticalFK.P1401
