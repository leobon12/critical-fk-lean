import CriticalFK.S17DefsExtraction

/-! P365: the reference path passes finitely many holes; the complete steps have
disjoint times and pay the reference charge. -/
noncomputable section
open Set Metric IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P365
open CriticalFK.S17

variable {O : Window}

/-- One step: stay in the closed inner disc until its boundary is reached. -/
theorem one_step (γ : C(unitInterval, O)) (c : ℂ) (R : ℝ) (t : unitInterval)
    (ht : dist (γ t).1 c ≤ R) : ∃ t' : unitInterval, t ≤ t' ∧
      (∀ u ∈ Icc t t', dist (γ u).1 c ≤ R) ∧ (t' = 1 ∨ R ≤ dist (γ t').1 c) := by
  have hcont : Continuous fun u => dist (γ u).1 c := by fun_prop
  let A : Set unitInterval := {u | t ≤ u ∧ R ≤ dist (γ u).1 c}
  have hA : IsClosed A := (isClosed_le continuous_const continuous_id).inter
    (isClosed_le continuous_const hcont)
  by_cases hne : A.Nonempty
  · obtain ⟨m, hm, hmin⟩ := hA.isCompact.exists_isLeast hne
    refine ⟨m, hm.1, fun u hu => ?_, Or.inr hm.2⟩
    by_contra hcon
    push Not at hcon
    obtain ⟨v, hv, hv'⟩ := (isPreconnected_Icc (a := t) (b := u)).intermediate_value
      (left_mem_Icc.2 hu.1) (right_mem_Icc.2 hu.1) hcont.continuousOn ⟨ht, hcon.le⟩
    have hv' : dist (γ v).1 c = R := hv'
    have h1 : m ≤ v := hmin ⟨hv.1, hv'.ge⟩
    have h2 : u = v := le_antisymm (hu.2.trans h1) hv.2
    rw [← h2] at hv'; linarith
  · refine ⟨1, unitInterval.le_one', fun u hu => ?_, Or.inl rfl⟩
    by_contra hcon
    exact hne ⟨u, hu.1, (not_le.1 hcon).le⟩

/-- The finite march through the holes of a cover. -/
theorem exists_march {g : S15.ShellGeometry} (hg : g.Valid) {K : Set O}
    {S : Finset S15.Shell} {r : ℝ} (hcov : Covers g K S r) (γ : C(unitInterval, O))
    (hγ : range γ ⊆ K) :
    ∃ (m : ℕ) (T : ℕ → unitInterval) (σ : ℕ → S15.Shell), Monotone T ∧ T 0 = 0 ∧
      T (m + 1) = 1 ∧ (∀ i, σ i ∈ S ∧ γ (T i) ∈ hole g (σ i)) ∧
      (∀ i, ∀ u ∈ Icc (T i) (T (i + 1)),
        dist (γ u).1 (σ i).center ≤ g.inner * (σ i).radius) ∧
      ∀ i < m, g.inner * (σ i).radius ≤ dist (γ (T (i + 1))).1 (σ i).center := by
  classical
  obtain ⟨hc, -⟩ := hg
  choose! f hfS hfh using fun t => hcov.1 (γ t) (hγ (mem_range_self t))
  have hin : ∀ t, dist (γ t).1 (f t).center ≤ g.inner * (f t).radius := by
    intro t
    have h1 : dist (γ t).1 (f t).center < (g.inner - g.clearance) * (f t).radius := hfh t
    have h2 := mul_pos hc (hcov.2 _ (hfS t)).1
    linarith
  choose F hF1 hF2 hF3 using fun t => one_step γ (f t).center _ t (hin t)
  obtain ⟨e, he, heS⟩ : ∃ e : ℝ, 0 < e ∧ ∀ s ∈ S, e ≤ g.clearance * s.radius := by
    obtain ⟨s₀, hs₀, hmin⟩ := S.exists_min_image (fun s => g.clearance * s.radius)
      ⟨f 0, hfS 0⟩
    exact ⟨_, mul_pos hc (hcov.2 s₀ hs₀).1, hmin⟩
  obtain ⟨d, hd, hunif⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) e he
  have hadv : ∀ t, F t = 1 ∨ (t : ℝ) + d ≤ F t := by
    intro t
    refine or_iff_not_imp_left.2 fun h1 => ?_
    have h2 := (hF3 t).resolve_left h1
    by_contra hcon
    push Not at hcon
    have h3 : (t : ℝ) ≤ F t := hF1 t
    have h4 : dist (F t) t < d := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith
    have h5 : dist (γ (F t)).1 (γ t).1 < e := hunif h4
    have h6 : dist (γ t).1 (f t).center < (g.inner - g.clearance) * (f t).radius := hfh t
    have h7 := dist_triangle (γ (F t)).1 (γ t).1 (f t).center
    have h8 := heS _ (hfS t)
    linarith
  let T : ℕ → unitInterval := fun i => F^[i] 0
  have hT : ∀ i, T (i + 1) = F (T i) := fun i => Function.iterate_succ_apply' F i 0
  have hex : ∃ i, T (i + 1) = 1 := by
    by_contra hcon
    push Not at hcon
    have h1 : ∀ i : ℕ, (i : ℝ) * d ≤ T i := by
      intro i
      induction i with
      | zero => simp [T]
      | succ i ih =>
        have h2 := (hadv (T i)).resolve_left (hT i ▸ hcon i)
        rw [hT]; push_cast; linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
    have h3 := (h1 n).trans (T n).2.2
    rw [div_lt_iff₀ hd] at hn
    linarith
  refine ⟨Nat.find hex, T, fun i => f (T i), monotone_nat_of_le_succ fun i => ?_, rfl,
    Nat.find_spec hex, fun i => ⟨hfS _, hfh _⟩, fun i u hu => ?_, fun i hi => ?_⟩
  · rw [hT]; exact hF1 _
  · rw [hT] at hu; exact hF2 _ u hu
  · have := (hF3 (T i)).resolve_left (hT i ▸ Nat.find_min hex hi)
    rw [hT]; exact this

end CriticalFK.P365
