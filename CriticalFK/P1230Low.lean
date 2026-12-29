import CriticalFK.P1230Slots
import CriticalFK.P488Paths
import CriticalFK.P908Good

/-! P1230: the counts of old slots before the step of a jump converge to the lowest height before the jump. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1230
open S48 S08 S07 P660

/-- The limit of `kept`, one scale at a time. -/
theorem kept_near {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) {b N : ℕ → SideLengths} {w : ℕ → List F14.Step} {i : ℕ → ℕ} {v : CornerPath}
    (hw : ∀ᶠ n in atTop, (runLengths (b n) (w n)).isSome)
    (hN : ∀ᶠ n in atTop, ∀ s, (N n).get s ≤ (b n).get s)
    (hJ1 : PreterminalJ1 (fun n => sequencePath (k n) (b n) (S48.asSequence (w n))) v)
    {t : ℝ≥0} {s : F14.Side} (hj : IsJump v (t, continuumSide s))
    (hti : Tendsto (fun n => stepTime (k n) (i n)) atTop (𝓝 t))
    (hleft : ∀ ε > 0, ∀ᶠ n in atTop, ∃ c, runLengths (b n) ((w n).take (i n)) = some c ∧
      |(c.get s : ℝ) / k n - sideLeft v (continuumSide s) t| < ε)
    (hnn : ∀ a t, 0 ≤ sidePath v a t) {l : ℝ} (hl : Tendsto (fun n => ((N n).get s : ℝ) / k n) atTop (𝓝 l)) :
    Tendsto (fun n => ((kept (b n) (N n) (w n) (i n)).get s : ℝ) / k n) atTop (𝓝 (min l (lowest v (continuumSide s) t))) := by
  obtain ⟨h0, htv, hne⟩ := hj
  dsimp only at h0 htv hne
  set a := continuumSide s with ha
  have hbd : BddBelow (sidePath v a '' {r | r < t}) := ⟨0, by rintro _ ⟨r, -, rfl⟩; exact hnn a r⟩
  have hv' : ∃ h : ℝ≥0, t < h ∧ (h : ℝ≥0∞) < v.1 := by
    obtain ⟨h, h1, h2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 htv
    exact ⟨h, by exact_mod_cast h1, h2⟩
  obtain ⟨h, hth, hhv⟩ := hv'
  have hthR : (t : ℝ) < h := by exact_mod_cast hth
  have hk1 : ∀ᶠ n in atTop, (1 : ℝ) < k n := (hk.eventually_gt_atTop 1).mono fun n hn => by exact_mod_cast hn
  have hmesh := P488.mesh_tendsto hk
  -- lengths and path at the time of a step
  have hread : ∀ᶠ n in atTop, ∀ j ≤ i n, ∃ c, runLengths (b n) ((w n).take j) = some c ∧ ∀ τ : ℝ≥0, ⌊τ / P163.clockMesh (k n)⌋₊ = j →
      S07.coordinate a (vectorEval (sequencePath (k n) (b n) (S48.asSequence (w n))) τ) = (c.get s : ℝ) / k n := by
    filter_upwards [hw, hk1] with n h1 h2 j _
    obtain ⟨c, hc⟩ := P488.take_some h1 j
    exact ⟨c, hc, fun τ hτ => P488.path_word h2 τ s (by rw [hτ]; exact hc)⟩
  rw [Metric.tendsto_nhds]
  intro η hη
  set m := lowest v a t with hm
  set J := |sideJump v a t| with hJ
  have hJ0 : 0 < J := abs_pos.2 hne
  -- a place where the path is nearly lowest
  obtain ⟨r, hrt, hr⟩ : ∃ r < t, sidePath v a r < m + η / 4 := by
    obtain ⟨_, ⟨r, h1, rfl⟩, h2⟩ := exists_lt_of_csInf_lt (s := sidePath v a '' {r | r < t}) ⟨_, 0, h0, rfl⟩ (show sInf (sidePath v a '' {r | r < t}) < m + η / 4 by
      change m < _; linarith)
    exact ⟨r, h1, h2⟩
  have hrtR : (r : ℝ) < t := by exact_mod_cast hrt
  -- right continuity at the jump
  obtain ⟨ρ, hρ, hright⟩ : ∃ ρ > (0 : ℝ), ∀ q : ℝ≥0, t ≤ q → (q : ℝ) < t + ρ → |sidePath v a q - sidePath v a t| < J / 4 := by
    have h1 : ContinuousWithinAt (sidePath v a) (Ioi t) t := (P142.cadlag_side v a).isRightContinuous t
    have h2 : ∀ᶠ q in 𝓝[>] t, |sidePath v a q - sidePath v a t| < J / 4 :=
      h1.tendsto.eventually (Metric.ball_mem_nhds _ (by positivity))
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
    have hu' : (t : ℝ) < u := by exact_mod_cast hu
    refine ⟨u - t, by linarith, fun q h3 h4 => ?_⟩
    rcases h3.eq_or_lt with rfl | h3
    · simpa using hJ0
    · exact hsub ⟨h3, by have : (q : ℝ) < u := by linarith
                         exact_mod_cast this⟩
  obtain ⟨ε, hε, e1, e2, e3, e4, e5⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ η / 4 ∧ ε ≤ J / 4 ∧ ε ≤ (t - r) / 4 ∧ ε ≤ (h - t) / 4 ∧ ε ≤ ρ / 4 := by
    refine ⟨min (η / 4) (min (J / 4) (min ((t - r) / 4) (min ((h - t) / 4) (ρ / 4)))), ?_, min_le_left _ _,
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
    have h1 : 0 < (t : ℝ) - r := by linarith
    have h2 : 0 < (h : ℝ) - t := by linarith
    positivity
  have hti' : ∀ᶠ n in atTop, |stepTime (k n) (i n) - t| < ε := hti.eventually (Metric.ball_mem_nhds _ hε)
  have hmesh' : ∀ᶠ n in atTop, 1 / F05.peelingTime (k n) < ε := hmesh.eventually (gt_mem_nhds hε)
  have hl' : ∀ᶠ n in atTop, |((N n).get s : ℝ) / k n - l| < η / 4 := hl.eventually (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hJ1 h hhv ε hε, hread, hti', hmesh', hleft ε hε, hl', hk1, hN] with n ⟨L, g1, g2⟩ g3 g4 g5 ⟨c0, g6, g7⟩ g8 g9 g10
  have hT := P163.clock_pos g9
  have hK : (0 : ℝ) < k n := by linarith
  have hmc : ((P163.clockMesh (k n) : ℝ≥0) : ℝ) = 1 / F05.peelingTime (k n) := Real.coe_toNNReal _ (one_div_pos.2 hT).le
  have hmp := P163.clockMesh_pos g9
  obtain ⟨p1, p2, p3⟩ := kept_spec (w n) (b n) (N n) (i n) g10 s
  have hstep : stepTime (k n) (i n) = ((i n : ℝ) + 1) * (1 / F05.peelingTime (k n)) := by unfold stepTime; ring
  rw [hstep] at g4
  rw [abs_lt] at g4 g8
  set μ := 1 / F05.peelingTime (k n) with hμ
  have hμ0 : 0 < μ := one_div_pos.2 hT
  -- the path and the word at limit times
  have hnear : ∀ q ≤ h, |S07.coordinate a (vectorEval (sequencePath (k n) (b n) (S48.asSequence (w n))) (L q)) - sidePath v a q| < ε :=
    fun q hq => (P165.side_le_dist a _ _).trans_lt (g2 q hq)
  -- upper bound
  have hup : ((kept (b n) (N n) (w n) (i n)).get s : ℝ) / k n < m + η / 2 := by
    set j := ⌊L r / P163.clockMesh (k n)⌋₊ with hj
    have hLr := g1 r (hrt.le.trans hth.le)
    rw [abs_lt] at hLr
    have hji : j ≤ i n := by
      have h1 : (j : ℝ≥0) ≤ L r / P163.clockMesh (k n) := Nat.floor_le (zero_le)
      have h2 : (j : ℝ≥0) * P163.clockMesh (k n) ≤ L r := (le_div_iff₀ hmp).1 h1
      have h3 : (j : ℝ) * μ ≤ L r := by rw [← hmc]; exact_mod_cast h2
      by_contra h4
      have h5 : ((i n : ℝ) + 1) ≤ j := by exact_mod_cast not_le.1 h4
      nlinarith
    obtain ⟨c, h1, h2⟩ := g3 j hji
    have h3 := hnear r (hrt.le.trans hth.le)
    rw [h2 _ hj.symm, abs_lt] at h3
    have h4 : ((kept (b n) (N n) (w n) (i n)).get s : ℝ) / k n ≤ (c.get s : ℝ) / k n :=
      div_le_div_of_nonneg_right (by exact_mod_cast p2 j hji c h1) hK.le
    linarith
  have hup' : ((kept (b n) (N n) (w n) (i n)).get s : ℝ) / k n < l + η / 2 := by
    have : ((kept (b n) (N n) (w n) (i n)).get s : ℝ) / k n ≤ ((N n).get s : ℝ) / k n :=
      div_le_div_of_nonneg_right (by exact_mod_cast p1) hK.le
    linarith
  -- lower bound for all states before the jump
  have hlow : ∀ j ≤ i n, ∀ c, runLengths (b n) ((w n).take j) = some c → m - ε < (c.get s : ℝ) / k n := by
    intro j hji c hc
    have hfl : ∀ j' : ℕ, ⌊((j' : ℝ≥0) * P163.clockMesh (k n)) / P163.clockMesh (k n)⌋₊ = j' := fun j' => by
      rw [mul_div_cancel_right₀ _ hmp.ne', Nat.floor_natCast]
    -- times of the states in the limit scale
    let q : ℕ → ℝ≥0 := fun j' => L.symm ((j' : ℝ≥0) * P163.clockMesh (k n))
    have hLq : ∀ j', L (q j') = (j' : ℝ≥0) * P163.clockMesh (k n) := fun j' => L.apply_symm_apply _
    have hLqR : ∀ j', ((L (q j') : ℝ≥0) : ℝ) = j' * μ := fun j' => by rw [hLq, NNReal.coe_mul, hmc]; simp
    have hqi : ∀ j' ≤ i n, q j' ≤ h := fun j' hj' => by
      by_contra h1
      have h2 : L h < L (q j') := L.strictMono (not_le.1 h1)
      have h3 : ((L h : ℝ≥0) : ℝ) < j' * μ := by rw [← hLqR]; exact_mod_cast h2
      have h4 := g1 h le_rfl
      rw [abs_lt] at h4
      have h5 : (j' : ℝ) ≤ i n := by exact_mod_cast hj'
      nlinarith
    have hval : ∀ j' ≤ i n, ∀ c', runLengths (b n) ((w n).take j') = some c' → |(c'.get s : ℝ) / k n - sidePath v a (q j')| < ε := by
      intro j' hj' c' hc'
      obtain ⟨c'', h1, h2⟩ := g3 j' hj'
      obtain rfl := Option.some.inj (h1.symm.trans hc')
      have h3 := hnear (q j') (hqi j' hj')
      rwa [h2 _ (by rw [hLq]; exact hfl j')] at h3
    have h1 := hval j hji c hc
    rw [abs_lt] at h1
    rcases lt_or_ge (q j) t with h2 | h2
    · have h3 : m ≤ sidePath v a (q j) := csInf_le hbd ⟨_, h2, rfl⟩
      linarith
    · exfalso
      have h3 : q j ≤ q (i n) := L.symm.monotone (by gcongr)
      have h4 := g1 (q (i n)) (hqi _ le_rfl)
      rw [hLqR, abs_lt] at h4
      have h5 := hright (q (i n)) (h2.trans h3) (by nlinarith)
      have h6 := hval (i n) le_rfl c0 g6
      have h7 : J ≤ |sidePath v a (q (i n)) - sidePath v a t| + |(c0.get s : ℝ) / k n - sidePath v a (q (i n))| +
          |(c0.get s : ℝ) / k n - sideLeft v a t| := by
        rw [hJ, sideJump]
        rw [show sidePath v a t - sideLeft v a t = -(sidePath v a (q (i n)) - sidePath v a t) + -((c0.get s : ℝ) / k n - sidePath v a (q (i n))) +
          ((c0.get s : ℝ) / k n - sideLeft v a t) by ring]
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) le_rfl)
        rw [abs_neg, abs_neg]
      linarith
  rw [Real.dist_eq, abs_lt]
  constructor
  · rcases p3 with h1 | ⟨j, hji, c, hc, h1⟩
    · rw [h1]; have := min_le_left l m; linarith
    · rw [h1]; have := hlow j hji c hc; have := min_le_right l m; linarith
  · rcases min_choice l m with h1 | h1 <;> rw [h1] <;> linarith

end CriticalFK.P1230
