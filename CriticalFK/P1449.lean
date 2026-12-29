import CriticalFK.P1449Tapes

/-! P1449: the main experiment as a mixture of isolated children (Gap3 of P573, p.182).
No hypotheses. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1449
open I01 F14 S19 P574 P573

/-- Sum over the local history. -/
lemma sum_history {X : Type*} [MeasurableSpace X] [DiscreteMeasurableSpace X] (μ : Measure X)
    (H : X → S20.HelperHistory) (g : S20.HelperHistory → S20.HelperHistory)
    (h : S20.HelperHistory) (Q : X → Prop) (a : ℝ≥0∞) :
    (∑' η, if g η = h then a * μ {x | H x = η ∧ Q x} else 0) =
      a * μ {x | g (H x) = h ∧ Q x} := by
  have h1 : {x | g (H x) = h ∧ Q x} = ⋃ η, {x | H x = η ∧ g η = h ∧ Q x} := by
    ext x; simp
  rw [h1, measure_iUnion ?_ fun η => MeasurableSet.of_discrete, ← ENNReal.tsum_mul_left]
  · refine tsum_congr fun η => ?_
    by_cases hη : g η = h <;> simp [hη]
  · intro η η' hne
    rw [Function.onFun, Set.disjoint_left]
    rintro x ⟨hx,-⟩ ⟨hx',-⟩
    exact hne (hx.symm.trans hx')

/-- All three transfers at once: `Q` is any further reading of the isolated child. -/
theorem transfer {d p : ℕ} (hp : 0 < p) (t : Fin d → ℤ) (u : ℕ) {k : ℕ} (hk : k < 2*d)
    (h : S20.HelperHistory) (Q' : HelperSample → Prop)
    (Q : LocalSample → (ℕ → Option ℕ) → Prop)
    (hQ : ∀ z ω, Q' (withTapes d z ω) ↔ Q (child (d := d) z ω u) (outerSeed z t u)) :
    helperLaw d p {x | helperHistory x t u k = h ∧ Q' x} =
      mixAt p t u h (fun z η => localLaw d (outerPerimeter z u)
        {x | localHistory x (outerSeed z t u) k = η ∧ Q x (outerSeed z t u)}) := by
  let A : SegmentTrace → Set LocalSample := fun T =>
    {x | decT T t u (localHistory x (seedT T t u) k) = h ∧ Q x (seedT T t u)}
  let Φ : SegmentTrace → S08.Filling → ℝ≥0∞ := fun T J => localTapes d J (A T)
  have hΦ : ∀ T T' J, Outside u T T' → Φ T J = Φ T' J := fun T T' J ho => by
    simp only [Φ, A, outside_seed ho t, outside_dec ho t]
  have h1 : ∀ z, tapeLaw (withTapes d z ⁻¹' {x | helperHistory x t u k = h ∧ Q' x}) =
      Φ (balancedTrace z.code) ((balancedTrace z.code).fillingAt u) := fun z => by
    simp only [Φ]
    rw [localTapes_eq, Measure.map_apply (measurable_localWith _ _) .of_discrete]
    conv_rhs => rw [← shift_law (u*(2*d))]
    rw [Measure.map_apply (measurable_shift _) (measurable_localWith _ _ .of_discrete)]
    congr 1
    ext ω
    simp only [mem_preimage, mem_ofPred_eq, history_agree z ω t u hk, hQ, A]
    rfl
  have h2 : ∀ z : FiniteBalancedSample,
      avg (Φ (balancedTrace z.code)) ((balancedTrace z.code).fillingAt u).1 =
        localLaw d (outerPerimeter z u) (A (balancedTrace z.code)) := fun z => by
    unfold localLaw
    rw [Measure.bind_apply .of_discrete (measurable_of_countable _).aemeasurable]
    rfl
  rw [helperLaw_apply]
  simp only [h1]
  rw [main_redraw p hp u Φ hΦ, lintegral_countable']
  simp only [h2]
  unfold mixAt
  refine tsum_congr fun z => ?_
  rw [mul_comm]
  exact (sum_history (localLaw d (outerPerimeter z u))
    (fun x => localHistory x (outerSeed z t u) k) (decorateHistory z t u) h
    (fun x => Q x (outerSeed z t u)) _).symm

theorem Gap3_of : CriticalFK.P573.Gap3 := by
  intro d p t u k hp
  refine ⟨fun h => ?_, fun h F => ?_, fun h w => ?_⟩
  · simpa only [and_true] using transfer hp t u k.isLt h (fun _ => True) (fun _ _ => True)
      fun _ _ => Iff.rfl
  · exact transfer hp t u k.isLt h (fun x => fillingState (unusedPolygons x t u k) = F)
      (fun x s => localUnused x s k = F) fun z ω => by rw [unused_agree z ω t u k.isLt]
  · exact transfer hp t u k.isLt h (fun x => helperAugmentedWord x t u k = w)
      (fun x s => localAugmented x s k = w) fun z ω => by rw [augmented_agree z ω t u k.isLt]

#print axioms Gap3_of
end CriticalFK.P1449
