import CriticalFK.P1911Defs

/-! P1911: **`Same` is an equivalence on the loops of a simple disjoint collection**, and `colour` is its class (`colour_iff`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1911
open ST3 (Loop LoopCollection Occurrence occurrenceLoop)
open S08

theorem interior_eq (l : Loop) : sideDomain l false = ST3.loopInterior l := rfl
theorem outer_eq (l : Loop) : sideDomain l true = connectedComponentIn l.traceᶜ (OnePoint.infty : ST3.Sphere) := rfl

/-- `Out` is seen at one point of the trace. -/
theorem out_iff {l i : Loop} (hd : Disjoint i.trace l.trace) {P : ST3.Sphere} (hP : P ∈ i.trace) :
    Out l i ↔ P ∈ connectedComponentIn l.traceᶜ (OnePoint.infty : ST3.Sphere) := by
  have h : Out l i ↔ ¬ i.trace ⊆ ST3.loopInterior l := Iff.rfl
  rw [h]
  constructor
  · intro h1
    by_contra h2
    refine h1 (P170.subset_inner (P170.trace_connected i) hd ⟨P, hP, ?_⟩)
    rintro (h3 | h3)
    · exact disjoint_left.1 hd hP h3
    · exact h2 h3
  · intro h1 h2
    exact h2 hP (Or.inr h1)

variable {Γ : LoopCollection}

/-- The loops between two loops. -/
def sep (i j : Occurrence Γ) : Set (Occurrence Γ) := {k | Between (occurrenceLoop i) (occurrenceLoop j) (occurrenceLoop k)}

section facts
variable (hD : Γ.IsSimpleDisjoint)
include hD

theorem loop_inj {k l : Occurrence Γ} : occurrenceLoop k = occurrenceLoop l ↔ k = l := by
  refine ⟨fun e => ?_, fun e => by rw [e]⟩
  by_contra hn
  have := hD.2 k l hn
  rw [e, disjoint_self] at this
  exact (P170.trace_nonempty _).ne_empty this

/-- **Only finitely many loops are between two loops.** -/
theorem sep_finite (i j : Occurrence Γ) : (sep i j).Finite := by
  have hi : 0 < (occurrenceLoop i).diameter := i.val.1.property
  have hj : 0 < (occurrenceLoop j).diameter := j.val.1.property
  set r := min (occurrenceLoop i).diameter (occurrenceLoop j).diameter / 4 with hr
  have r0 : 0 < r := by have := lt_min hi hj; positivity
  obtain ⟨ε, hε, hsm⟩ := P1828.small_separate r0
  refine (ST3.finite_large_occurrences Γ ε hε).subset fun k hk => ?_
  obtain ⟨h1, h2, h3⟩ := hk
  change ε < _
  by_contra hc
  have d1 := hD.2 i k fun e => h1 (by rw [e])
  have d2 := hD.2 j k fun e => h2 (by rw [e])
  obtain ⟨P, hP⟩ := P170.trace_nonempty (occurrenceLoop i)
  obtain ⟨Q, hQ⟩ := P170.trace_nonempty (occurrenceLoop j)
  have e1 : 2 * r < (occurrenceLoop i).diameter := by rw [hr]; linarith [min_le_left (occurrenceLoop i).diameter (occurrenceLoop j).diameter]
  have e2 : 2 * r < (occurrenceLoop j).diameter := by rw [hr]; linarith [min_le_right (occurrenceLoop i).diameter (occurrenceLoop j).diameter]
  have := hsm _ (not_lt.1 hc) _ _ (P170.trace_connected (occurrenceLoop i)) (P170.trace_connected (occurrenceLoop j)) d1 d2 e1 e2
    (OnePoint.infty : ST3.Sphere) P hP Q hQ
  exact h3 ((out_iff d1 hP).trans (this.trans (out_iff d2 hQ).symm))

theorem between_card (i j : Occurrence Γ) : between Γ (occurrenceLoop i) (occurrenceLoop j) = ((sep i j).ncard : ℝ≥0∞) := by
  refine P192.counting_apply (T := {l | Between (occurrenceLoop i) (occurrenceLoop j) l}) ?_ (sep_finite hD i j)
  exact (by fun_prop : Measurable fun l : Loop => ((Γ, occurrenceLoop i, occurrenceLoop j), l)) between_set

theorem same_parity (i j : Occurrence Γ) : Same Γ (occurrenceLoop i) (occurrenceLoop j) ↔
    (Even (sep i j).ncard ↔ (Out (occurrenceLoop i) (occurrenceLoop j) ↔ Out (occurrenceLoop j) (occurrenceLoop i))) := by
  unfold Same
  rw [between_card hD]
  refine iff_congr ⟨?_, ?_⟩ Iff.rfl
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [← two_mul]; exact_mod_cast hm⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [hm, ← two_mul]; push_cast; rfl⟩

/-- 1 if the loop x lies on the side of ∞ of another loop m. -/
def bit (m x : Occurrence Γ) : ZMod 2 := if m ≠ x ∧ Out (occurrenceLoop m) (occurrenceLoop x) then 1 else 0

theorem same_sum {i j : Occurrence Γ} {F : Finset (Occurrence Γ)} (hF : sep i j ⊆ F) (hi : i ∈ F) (hj : j ∈ F) :
    Same Γ (occurrenceLoop i) (occurrenceLoop j) ↔ ∑ m ∈ F, (bit m i + bit m j) = 0 := by
  rw [same_parity hD]
  by_cases hij : i = j
  · subst hij
    have e : sep i i = ∅ := by ext k; simp [sep, Between]
    have e2 : ∀ x : ZMod 2, x + x = 0 := by decide
    simp [e, e2]
  have h1 : (sep i j) = ↑(F.filter fun k => k ∈ sep i j) := by
    ext k; simpa using fun h => hF h
  have h2 : (((sep i j).ncard : ℕ) : ZMod 2) = ∑ m ∈ F, if m ∈ sep i j then 1 else 0 := by
    rw [h1, Set.ncard_coe_finset, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun m hm => ?_
    simp [hm]
  have h3 : ∀ m ∈ F, bit m i + bit m j = (if m ∈ sep i j then 1 else 0) + ((if m = i then bit i j else 0) + if m = j then bit j i else 0) := by
    intro m _
    have k1 : (m ∈ sep i j) ↔ (m ≠ i ∧ m ≠ j ∧ ¬ (Out (occurrenceLoop m) (occurrenceLoop i) ↔ Out (occurrenceLoop m) (occurrenceLoop j))) := by
      simp only [sep, mem_ofPred_eq, Between, ne_eq, loop_inj hD]
    have two : (1 : ZMod 2) + 1 = 0 := by decide
    by_cases a : m = i
    · subst a; simp [k1, bit, hij]
    · by_cases b : m = j
      · subst b; simp [k1, bit, Ne.symm hij]
      · by_cases c : Out (occurrenceLoop m) (occurrenceLoop i) <;> by_cases d : Out (occurrenceLoop m) (occurrenceLoop j) <;>
          simp [k1, bit, a, b, c, d, two]
  rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' F i, Finset.sum_ite_eq' F j, ← h2]
  simp only [hi, hj, ite_true]
  have h4 : Even (sep i j).ncard ↔ (((sep i j).ncard : ℕ) : ZMod 2) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
  rw [h4]
  have h5 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have two : (1 : ZMod 2) + 1 = 0 := by decide
  have hji : j ≠ i := Ne.symm hij
  by_cases c : Out (occurrenceLoop i) (occurrenceLoop j) <;> by_cases d : Out (occurrenceLoop j) (occurrenceLoop i) <;>
    rcases h5 (((sep i j).ncard : ℕ) : ZMod 2) with e | e <;> simp [bit, hij, hji, c, d, e, two]

/-- Two loops not of the colour of a third one have the same colour, and `Same` is transitive. -/
theorem same_trans (i j k : Occurrence Γ) :
    Same Γ (occurrenceLoop i) (occurrenceLoop j) ↔ (Same Γ (occurrenceLoop i) (occurrenceLoop k) ↔ Same Γ (occurrenceLoop j) (occurrenceLoop k)) := by
  let F : Finset (Occurrence Γ) := (sep_finite hD i j).toFinset ∪ (sep_finite hD i k).toFinset ∪ (sep_finite hD j k).toFinset ∪ {i, j, k}
  have hi : i ∈ F := by simp [F]
  have hj : j ∈ F := by simp [F]
  have hk : k ∈ F := by simp [F]
  rw [same_sum hD (F := F) (fun x hx => by simp [F, hx]) hi hj, same_sum hD (F := F) (fun x hx => by simp [F, hx]) hi hk,
    same_sum hD (F := F) (fun x hx => by simp [F, hx]) hj hk]
  simp only [Finset.sum_add_distrib]
  generalize ∑ m ∈ F, bit m i = a
  generalize ∑ m ∈ F, bit m j = b
  generalize ∑ m ∈ F, bit m k = c
  revert a b c; decide

theorem same_refl (i : Occurrence Γ) : Same Γ (occurrenceLoop i) (occurrenceLoop i) := by
  rw [same_trans hD i i i]

/-- **There is a reference loop.** -/
theorem alone_exists (r : Occurrence Γ) : ∃ n, Alone Γ n := by
  have d0 : 0 < (occurrenceLoop r).diameter := r.val.1.property
  have hG := ST3.finite_large_occurrences Γ ((occurrenceLoop r).diameter / 2) (half_pos d0)
  let G := hG.toFinset.erase r
  have hU : ∀ᶠ l in 𝓝 (occurrenceLoop r), (occurrenceLoop r).diameter / 2 < l.diameter ∧ ∀ k ∈ G, l ≠ occurrenceLoop k := by
    refine Filter.Eventually.and ?_ ((Finset.eventually_all _).2 fun k hk => ?_)
    · filter_upwards [Metric.ball_mem_nhds (occurrenceLoop r) (show 0 < (occurrenceLoop r).diameter / 4 by positivity)] with l hl
      linarith [(abs_lt.1 (P1828.diam_near _ _ hl)).1]
    · exact isOpen_ne.mem_nhds fun e => (Finset.ne_of_mem_erase hk) ((loop_inj hD).1 e).symm
  obtain ⟨_, ⟨n, rfl⟩, h1, h2⟩ := basis_spec.mem_nhds_iff.1 hU
  refine ⟨n, ?_⟩
  have e : {i : Occurrence Γ | occurrenceLoop i ∈ basis n} = {r} := by
    ext k
    simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun hk => ?_, fun hk => hk ▸ h1⟩
    by_contra hn
    obtain ⟨h3, h4⟩ := h2 hk
    exact h4 k (Finset.mem_erase.2 ⟨hn, hG.mem_toFinset.2 h3⟩) rfl
  unfold Alone
  rw [P192.counting_apply (basis_open n).measurableSet (by rw [e]; exact finite_singleton r), e, ncard_singleton, Nat.cast_one]

/-- **`colour` is the class of `Same` which contains the reference loop.** -/
theorem colour_ref (i₀ : Occurrence Γ) : ∃ r : Occurrence Γ, ∀ i : Occurrence Γ, colour Γ (occurrenceLoop i) = true ↔ Same Γ (occurrenceLoop i) (occurrenceLoop r) := by
  have hex := alone_exists hD i₀
  set n := Nat.find hex with hn
  have h1 : Alone Γ n := Nat.find_spec hex
  have h2 : ∀ m < n, ¬ Alone Γ m := fun m hm => Nat.find_min hex hm
  have e : ∀ T : Set Loop, MeasurableSet T → loopCounting Γ T = ∑' k : Occurrence Γ, if occurrenceLoop k ∈ T then 1 else 0 := fun T hT => by
    rw [loopCounting, Measure.sum_apply _ hT]
    refine tsum_congr fun k => ?_
    rw [Measure.dirac_apply' _ hT, indicator_apply]; rfl
  have hu : ∃ r : Occurrence Γ, occurrenceLoop r ∈ basis n := by
    by_contra hc
    push Not at hc
    unfold Alone at h1
    rw [e _ (basis_open n).measurableSet] at h1
    simp [hc] at h1
  obtain ⟨r, hr⟩ := hu
  have uniq : ∀ k : Occurrence Γ, occurrenceLoop k ∈ basis n → k = r := fun k hk => by
    by_contra hkr
    have h3 : ({k, r} : Finset (Occurrence Γ)).sum (fun k => if occurrenceLoop k ∈ basis n then (1 : ℝ≥0∞) else 0) ≤ 1 := by
      have := ENNReal.sum_le_tsum (f := fun k : Occurrence Γ => if occurrenceLoop k ∈ basis n then (1 : ℝ≥0∞) else 0) {k, r}
      rw [← e _ (basis_open n).measurableSet] at this
      exact this.trans h1.le
    rw [Finset.sum_pair hkr] at h3
    simp only [hk, hr, ite_true] at h3
    norm_num at h3
  refine ⟨r, fun i => ?_⟩
  have ms : MeasurableSet {l : Loop | l ∈ basis n ∧ Same Γ (occurrenceLoop i) l} :=
    (basis_open n).measurableSet.inter ((by fun_prop : Measurable fun l : Loop => (Γ, occurrenceLoop i, l)) same_measurable)
  have h3 : loopCounting Γ {l | l ∈ basis n ∧ Same Γ (occurrenceLoop i) l} ≠ 0 ↔ Same Γ (occurrenceLoop i) (occurrenceLoop r) := by
    rw [e _ ms, ne_eq, ENNReal.tsum_eq_zero, not_forall]
    constructor
    · rintro ⟨k, hk⟩
      have h4 : occurrenceLoop k ∈ basis n ∧ Same Γ (occurrenceLoop i) (occurrenceLoop k) := by
        by_contra hc; exact hk (ite_eq_right hc)
      exact uniq k h4.1 ▸ h4.2
    · intro h4
      refine ⟨r, ?_⟩
      have h5 : occurrenceLoop r ∈ {l | l ∈ basis n ∧ Same Γ (occurrenceLoop i) l} := ⟨hr, h4⟩
      simp [h5]
  unfold colour
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨m, ⟨h4, h5⟩, h6⟩
    have : m = n := by
      rcases lt_trichotomy m n with h7 | h7 | h7
      · exact (h2 m h7 h4).elim
      · exact h7
      · exact (h5 n h7 h1).elim
    subst this
    exact h3.1 h6
  · exact fun h4 => ⟨n, ⟨h1, h2⟩, h3.2 h4⟩

/-- **The colours are equal if and only if `Same` holds.** -/
theorem colour_iff (i j : Occurrence Γ) : colour Γ (occurrenceLoop i) = colour Γ (occurrenceLoop j) ↔ Same Γ (occurrenceLoop i) (occurrenceLoop j) := by
  obtain ⟨r, hr⟩ := colour_ref hD i
  rw [same_trans hD i j r, ← hr i, ← hr j, Bool.eq_iff_iff]
end facts

end CriticalFK.P1911
