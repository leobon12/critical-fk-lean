import CriticalFK.P956Resample
import CriticalFK.P956Slot

/-! P956: putting inherited lists into independent tapes gives independent tapes. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P956
open I01 P842

/-- Root key, perimeter and eligible slots of an inherited child. -/
structure Plan where
  key : List ℕ
  p : ℕ
  E : Finset ℕ

def Plan.Good (P : Plan) : Prop := 0 < P.p ∧ P.E.Nonempty ∧ ∀ e ∈ P.E, e < P.p

def applyPlan : Option Plan → (ℕ → ℕ) → Seeds → Seeds
  | none, _, u => u
  | some P, s, u => fun q =>
    if q.1 = 2 ∧ q.2.1 = P.key then splice P.p P.E s (targetSeed u P.key) q.2.2 else u q

def planLaw : Option Plan → Measure (ℕ → ℕ)
  | none => Measure.dirac 0
  | some P => Measure.infinitePi fun _ : ℕ => uniformOn P.E

theorem planLaw_prob {o : Option Plan} (h : ∀ P, o = some P → P.Good) :
    IsProbabilityMeasure (planLaw o) := by
  cases o with
  | none => simp only [planLaw]; infer_instance
  | some P =>
    have := uniformOn_prob (h P rfl).2.1
    simp only [planLaw]; infer_instance

theorem splice_eq (p : ℕ) (E : Finset ℕ) (s : ℕ → ℕ) (r : ℕ → ℝ) (j : ℕ) :
    splice p E s r j = redraw p E (s (visits p E r j), r j) := rfl

theorem visits_measurable (p : ℕ) (E : Finset ℕ) (j : ℕ) :
    Measurable fun r : ℕ → ℝ => visits p E r j := by
  have : (fun r : ℕ → ℝ => visits p E r j) =
      fun r => ∑ n ∈ Finset.range j, if slot p (r n) ∈ E then 1 else 0 := by
    funext r; exact Finset.card_filter _ _
  rw [this]
  exact Finset.measurable_sum _ fun n _ => Measurable.ite
    (((slot_measurable p).comp (measurable_pi_apply n)) (.of_discrete (s := {n | n ∈ E})))
    measurable_const measurable_const

theorem read_measurable {X : Type*} [MeasurableSpace X] {f : X → ℕ → ℕ} {n : X → ℕ}
    (hf : Measurable f) (hn : Measurable n) : Measurable fun x => f x (n x) := by
  have : Measurable fun p : (ℕ → ℕ) × ℕ => p.1 p.2 :=
    measurable_from_prod_countable_left fun m => measurable_pi_apply m
  exact this.comp (hf.prodMk hn)

theorem targets_measurable (key : List ℕ) : Measurable fun u : Seeds => targetSeed u key :=
  measurable_pi_iff.2 fun _ => measurable_pi_apply _

theorem applyPlan_measurable (o : Option Plan) :
    Measurable fun q : (ℕ → ℕ) × Seeds => applyPlan o q.1 q.2 := by
  cases o with
  | none => exact measurable_snd
  | some P =>
    refine measurable_pi_iff.2 fun q => ?_
    by_cases h : q.1 = 2 ∧ q.2.1 = P.key
    · simp only [applyPlan, ite_eq_left h, splice_eq]
      refine (redraw_measurable P.p P.E).comp (Measurable.prodMk ?_ ?_)
      · exact read_measurable measurable_fst
          ((visits_measurable P.p P.E _).comp ((targets_measurable P.key).comp measurable_snd))
      · exact (measurable_pi_apply _).comp measurable_snd
    · simp only [applyPlan, ite_eq_right h]
      exact (measurable_pi_apply q).comp measurable_snd

theorem replace_measurable (o : ℕ → Option Plan) :
    Measurable fun (q : (ℕ → ℕ → ℕ) × Tapes) (i : ℕ) => applyPlan (o i) (q.1 i) (q.2 i) := by
  refine measurable_pi_iff.2 fun i => ?_
  have h : Measurable fun q : (ℕ → ℕ → ℕ) × Tapes => (q.1 i, q.2 i) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact Measurable.comp (g := fun p : (ℕ → ℕ) × Seeds => applyPlan (o i) p.1 p.2)
    (applyPlan_measurable (o i)) h

theorem visits_inj (p : ℕ) (E : Finset ℕ) (r : ℕ → ℝ) :
    InjOn (visits p E r) {j | slot p (r j) ∈ E} := by
  have key : ∀ i j, i < j → slot p (r i) ∈ E → visits p E r i < visits p E r j := by
    intro i j hij hi
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨i, ?_, ?_⟩)
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      exact ⟨by omega, hn.2⟩
    · simp [hij, hi]
    · simp
  intro i hi j hj h
  rcases lt_trichotomy i j with hl | hl | hl
  · exact absurd h (key i j hl hi).ne
  · exact hl
  · exact absurd h (key j i hl hj).ne'

theorem applyPlan_law {o : Option Plan} (h : ∀ P, o = some P → P.Good) :
    ((planLaw o).prod seedsLaw).map (fun q => applyPlan o q.1 q.2) = seedsLaw := by
  have := planLaw_prob h
  have hsd : IsProbabilityMeasure seedLaw := P657.seed_probability
  cases o with
  | none =>
    change ((planLaw none).prod seedsLaw).map Prod.snd = seedsLaw
    simp
  | some P =>
    obtain ⟨hp, hE, hEp⟩ := h P rfl
    have := uniformOn_prob hE
    let L : Set SeedKey := {q | q.1 = 2 ∧ q.2.1 = P.key}
    let T : SeedKey → Set ℝ := fun q => if q ∈ L then {r | slot P.p r ∈ P.E} else ∅
    have hT : ∀ q, MeasurableSet (T q) := fun q => by
      by_cases hq : q ∈ L
      · simp only [T, ite_eq_left hq]
        exact slot_measurable P.p (.of_discrete (s := {n | n ∈ P.E}))
      · simp only [T, ite_eq_right hq]; exact .empty
    let φ : Seeds → SeedKey → ℕ := fun u q => visits P.p P.E (targetSeed u P.key) q.2.2
    have hφ : ∀ u, InjOn (φ u) {q | u q ∈ T q} := by
      intro u a ha b hb hab
      have hm : ∀ q : SeedKey, u q ∈ T q → q = (2, P.key, q.2.2) ∧
          slot P.p (targetSeed u P.key q.2.2) ∈ P.E := by
        intro q hq
        by_cases hL : q ∈ L
        · obtain ⟨q1, q2, q3⟩ := q
          obtain ⟨h1, h2⟩ : q1 = 2 ∧ q2 = P.key := hL
          subst h1 h2
          have hL : ((2, P.key, q3) : SeedKey) ∈ L := ⟨rfl, rfl⟩
          simp only [T, ite_eq_left hL] at hq
          exact ⟨rfl, hq⟩
        · simp [T, hL] at hq
      obtain ⟨ea, ha⟩ := hm a ha
      obtain ⟨eb, hb⟩ := hm b hb
      rw [ea, eb, visits_inj P.p P.E _ ha hb hab]
    let g : SeedKey → ℕ → ℝ → ℝ := fun _ e r => ((e : ℝ) + Int.fract (r * P.p)) / P.p
    have hg : ∀ q, Measurable fun p : ℕ × ℝ => g q p.1 p.2 := fun q =>
      (((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_fst).add
        (measurable_fract.comp (measurable_snd.mul_const _))).div_const _
    have he : (fun (p : (ℕ → ℕ) × Seeds) (q : SeedKey) =>
        if p.2 q ∈ T q then g q (p.1 (φ p.2 q)) (p.2 q) else p.2 q) =
        fun p => applyPlan (some P) p.1 p.2 := by
      funext p q
      by_cases hL : q ∈ L
      · obtain ⟨q1, q2, q3⟩ := q
        obtain ⟨h1, h2⟩ : q1 = 2 ∧ q2 = P.key := hL
        subst h1 h2
        have hL : ((2, P.key, q3) : SeedKey) ∈ L := ⟨rfl, rfl⟩
        simp only [T, ite_eq_left hL, applyPlan, splice, targetSeed, g, φ]
        by_cases hs : slot P.p (p.2 (2, P.key, q3)) ∈ P.E
        · refine Eq.trans (ite_eq_left hs) (Eq.symm ?_)
          exact (ite_eq_left (by simp)).trans (ite_eq_left hs)
        · refine Eq.trans (ite_eq_right hs) (Eq.symm ?_)
          exact (ite_eq_left (by simp)).trans (ite_eq_right hs)
      · have hL' : ¬ (q.1 = 2 ∧ q.2.1 = P.key) := hL
        simp only [T, ite_eq_right hL, applyPlan, ite_eq_right hL', mem_empty_iff_false, ite_false]
    have hr := resample (uniformOn P.E) (fun _ : SeedKey => seedLaw) T hT φ hφ g hg (by
      rw [he]; exact applyPlan_measurable _)
    rw [he] at hr
    refine hr.trans (congrArg _ (funext fun q => ?_))
    by_cases hL : q ∈ L
    · simp only [T, ite_eq_left hL, g]
      exact redraw_law hp hE hEp
    · simp only [T, ite_eq_right hL, mem_empty_iff_false, ite_false]
      simp

theorem tapes_law {o : ℕ → Option Plan} (h : ∀ i P, o i = some P → P.Good) :
    ((Measure.infinitePi fun i => planLaw (o i)).prod tapesLaw).map
      (fun q i => applyPlan (o i) (q.1 i) (q.2 i)) = tapesLaw := by
  have := fun i => planLaw_prob (h i)
  have hz : Measurable fun (p : (ℕ → ℕ → ℕ) × Tapes) (i : ℕ) => (p.1 i, p.2 i) :=
    measurable_pi_iff.2 fun q => ((measurable_pi_apply q).comp measurable_fst).prodMk
      ((measurable_pi_apply q).comp measurable_snd)
  have hc : Measurable fun (z : ℕ → (ℕ → ℕ) × Seeds) (i : ℕ) => applyPlan (o i) (z i).1 (z i).2 :=
    measurable_pi_iff.2 fun i => (applyPlan_measurable (o i)).comp (measurable_pi_apply i)
  have hz' := P223.infinitePi_zip (fun i => planLaw (o i)) (fun _ : ℕ => seedsLaw)
  have h2 := congrArg (Measure.map
    (fun (z : ℕ → (ℕ → ℕ) × Seeds) (i : ℕ) => applyPlan (o i) (z i).1 (z i).2)) hz'
  rw [Measure.map_map hc hz, Measure.infinitePi_map_pi _ (fun i => applyPlan_measurable (o i))] at h2
  refine Eq.trans h2 (congrArg _ (funext fun i => applyPlan_law (h i)))

end CriticalFK.P956

#print axioms CriticalFK.P956.tapes_law
