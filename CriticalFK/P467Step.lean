import CriticalFK.P467Ind

/-! P467, part 19: one step of the induction over the levels. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P467
open S41 S44

variable {μ : Measure Duo} {n : ℕ}

theorem act_ne {n : ℕ} (hn : n ≠ 0) {i : Ix} (hi : Act n i) (hb : i.2.1 = true) : i.2.2.length ≠ 0 := by
  unfold Act at hi; rw [ite_eq_left hb] at hi; omega

theorem ks_act {i : Ix} (hi : Act n i) (x : Duo) : ks i (DD n x) = ko (Wt i) (St i) (lo i x) := by unfold ks; rw [DD_act hi]
theorem lam_none (i : Ix) : lam' i none = fun _ _ => none := by funext s'; unfold lam'; rw [rr_none]; rfl
theorem re_none (i : Ix) (q : Side × ℕ) : re i q none = none := by unfold re; rw [rr_none]; rfl
theorem kq_none (i : Ix) (q : Side × ℕ) : kq i q (fun _ _ => none) = ko (Wq i q) (Sq i q) none := rfl
instance (i : Ix) (q : Side × ℕ) (l : Side → Lns) : IsProbabilityMeasure (kq i q l) := by unfold kq; infer_instance

theorem test_ix (c2 : CriticalFK.S41.C2) (hn : n ≠ 0) {i : Ix} (hi : Act n i) (S : Finset (Side × ℕ)) (F : Side × ℕ → Option Duo → ℝ≥0∞) (g : (Side → Lns) → ℝ≥0∞)
    (hg : Measurable g) (hF : ∀ j, Measurable (F j)) :
    ∀ᵐ p ∂rho (Wt i), Test (kd (Wt i) (St i) p) (fun x => lam' i (some x)) (fun q x => re i q (some x)) (kq i) S F g := by
  obtain ⟨s, b, σ⟩ := i
  cases b
  · exact test_cell s σ S F g hF
  · exact test_bead c2 s (act_ne hn hi rfl) S F g hg hF

/-- The test at the data of `x`. -/
theorem test_at (h : Lev μ n) (c2 : CriticalFK.S41.C2) (hn : n ≠ 0) {i : Ix} (hi : Act n i) (S : Finset (Side × ℕ)) (F : Side × ℕ → Option Duo → ℝ≥0∞) (g : (Side → Lns) → ℝ≥0∞)
    (hg : Measurable g) (hF : ∀ j, Measurable (F j)) : ∀ᵐ x ∂μ, Test (ks i (DD n x)) (lam' i) (re i) (kq i) S F g := by
  have m1 : Measurable fun y => g (lam' i y) * ∏ q ∈ S, F q (re i q y) :=
    (hg.comp (measurable_lam' i)).mul (Finset.measurable_fun_prod _ fun q _ => (hF q).comp (measurable_re i q))
  have m2 : Measurable fun y => g (lam' i y) * ∏ q ∈ S, ∫⁻ z, F q z ∂kq i q (lam' i y) :=
    (hg.comp (measurable_lam' i)).mul (Finset.measurable_fun_prod _ fun q _ => (meas_int (measurable_kq i q) (hF q)).comp (measurable_lam' i))
  filter_upwards [h.av' hi (test_ix c2 hn hi S F g hg hF)] with x hx
  rw [ks_act hi]
  unfold Test
  rcases lo_RR i x with ⟨-, e⟩ | ⟨u, y, e1, e2⟩
  · rw [e, ko_none _ _ m1, ko_none _ _ m2]
    refine congrArg _ (Finset.prod_congr rfl fun q _ => ?_)
    rw [re_none, lam_none, kq_none, ko_none _ _ (hF q)]
  · rw [e2, ko_some _ _ m1, ko_some _ _ m2]
    exact hx y e1

section
attribute [local irreducible] RR lam' re kq ks DD
theorem Lev.step_ci (c2 : CriticalFK.S41.C2) [IsFiniteMeasure μ] (hn : n ≠ 0) (h : Lev μ n) :
    CI μ (DD (n + 1)) (fun j : {j // Act (n + 1) j} => RR j.1) fun j => ks j.1 :=
  step_sub hn (CI.comp (measurable_DD n) (fun (i : {i // Act n i}) => measurable_RR i.1) (fun (i : {i // Act n i}) => measurable_ks i.1) h.ci (lam := fun (i : {i // Act n i}) => lam' i.1) (r := fun (i : {i // Act n i}) q => re i.1 q)
    (κ' := fun (i : {i // Act n i}) q => kq i.1 q) (fun (i : {i // Act n i}) => measurable_lam' i.1) (fun (i : {i // Act n i}) q => measurable_re i.1 q) (fun (i : {i // Act n i}) q => measurable_kq i.1 q)
    (fun (i : {i // Act n i}) q l => (measure_univ (μ := kq i.1 q l)).le) fun (i : {i // Act n i}) S F g hg hF => test_at h c2 hn i.2 S F g hg hF)
end

/-- **One more level.** -/
theorem Lev.step (c2 : CriticalFK.S41.C2) [IsFiniteMeasure μ] (hn : n ≠ 0) (h : Lev μ n) : Lev μ (n + 1) := by
  refine ⟨h.step_ci c2 hn, ?_⟩
  · intro j hj N hN h0
    have hi := act_par hj
    have hk := (par_kernel hj).1
    have e := fun x => re_par hn hj x
    generalize par n j = P at hi hk e
    obtain ⟨⟨s, b, σ⟩, q⟩ := P
    cases b
    · have h1 : Wt j = Wt (s, false, σ) := by rw [← hk]; simp [Wq, Wt]
      rw [h1] at h0
      filter_upwards [h.av _ hi N hN h0] with x hx y hy
      refine hx y ?_
      have e' := e x
      rw [hy] at e'
      simp only [re, rr, Bool.false_eq_true, ite_false] at e'
      split_ifs at e' with h2
      · cases hR : RR (s, false, σ) x with
        | none => rw [hR] at e'; simp at e'
        | some z => rw [hR] at e'; simpa using e'
      · simp at e'
    · have hs : σ.length ≠ 0 := act_ne hn hi rfl
      let N' : Side → Set (ℝ × ℝ) := fun s' => if s' = q.1 then N else ∅
      have mN : ∀ s', MeasurableSet (N' s') := fun s' => by by_cases h : s' = q.1 <;> simp [N', h, hN]
      have z : ∀ s', rho (Wc s s') (N' s') = 0 := fun s' => by
        by_cases h : s' = q.1
        · have : Wc s s' = Wt j := by rw [← hk, h]; simp [Wc, Wq]
          simp only [N', h, ite_true]; rw [← h, this]; exact h0
        · simp [N', h]
      have h1 : ∀ᵐ y ∂LB (s, true, σ), ∀ s', Cut.side 2 s' (y.1, nodeLine s σ.length y.2) ∈ T0 s.opp ∩ (Oc (Wc s s') s.opp ∩ Av s.opp (N' s')) := bead_sides c2 s hs mN z
      have h2 : ∀ᵐ y ∂LB (s, true, σ), NodeOK s σ.length y := node_ok c2 s hs
      filter_upwards [h.transfer hi (h1.and h2)] with x hx y hy
      have e' := e x
      rw [hy] at e'
      cases hR : RR (s, true, σ) x with
      | none => rw [hR] at e'; unfold re at e'; rw [rr_none] at e'; simp at e'
      | some z =>
        obtain ⟨a, b⟩ := hx z hR
        rw [hR] at e'
        unfold re at e'
        rw [rr_bead] at e'
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 e'
        have c := (a q.1).2.2 q.2
        have d := row_can b.gc (a q.1).1 q.2
        rw [hv] at d
        rw [← d] at c
        have : N' q.1 = N := by simp [N']
        rw [this] at c
        exact c

end CriticalFK.P467
