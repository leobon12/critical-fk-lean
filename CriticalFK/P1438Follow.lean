import CriticalFK.P1438Trace
import CriticalFK.P526Curves

/-! P1438. The upper comparison along a curve which avoids the three marks: walks which stay close to the curve
at matching times, with the trace of their edges. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1438
open I01

/-- Piecewise linear interpolation of a finite nondecreasing sequence of times. -/
theorem interpolate {N : ℕ} (hN : 0 < N) {t : Fin (N + 1) → unitInterval} (ht : Monotone t) (h0 : t 0 = 0)
    (h1 : t (Fin.last N) = 1) : ∃ φ : C(unitInterval, unitInterval), Function.Surjective φ ∧
      ∀ (j : Fin N) (u : unitInterval), (j : ℝ) ≤ N * u → (N : ℝ) * u ≤ j + 1 →
        φ u ∈ Icc (t j.castSucc) (t j.succ) := by
  let τ : ℕ → ℝ := fun i => t ⟨min i N, by omega⟩
  let cl : ℝ → ℝ := fun y => max 0 (min 1 y)
  let f : ℝ → ℝ := fun u => τ 0 + ∑ i ∈ Finset.range N, (τ (i + 1) - τ i) * cl (N * u - i)
  have hcl : Continuous cl := by unfold cl; fun_prop
  have hf : Continuous f := by
    refine continuous_const.add (continuous_finsetSum _ fun i _ => continuous_const.mul (hcl.comp ?_))
    fun_prop
  have hval : ∀ (u : ℝ) (j : ℕ), (j : ℝ) ≤ N * u → (N : ℝ) * u ≤ j + 1 → ∀ M, j + 1 ≤ M →
      ∑ i ∈ Finset.range M, (τ (i + 1) - τ i) * cl (N * u - i) =
        τ j - τ 0 + (τ (j + 1) - τ j) * (N * u - j) := by
    intro u j hj hj' M hM
    induction M, hM using Nat.le_induction with
    | base =>
      rw [Finset.sum_range_succ]
      have e1 : ∀ i ∈ Finset.range j, (τ (i + 1) - τ i) * cl (N * u - i) = τ (i + 1) - τ i := fun i hi => by
        have : (i : ℝ) + 1 ≤ j := by exact_mod_cast Finset.mem_range.mp hi
        have : cl (N * u - i) = 1 := by
          change max 0 (min 1 _) = 1
          rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        rw [this, mul_one]
      have e2 : cl (N * u - j) = N * u - j := by
        change max 0 (min 1 _) = _
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      rw [Finset.sum_congr rfl e1, Finset.sum_range_sub, e2]
    | succ M hM ih =>
      have : (j : ℝ) + 1 ≤ M := by exact_mod_cast hM
      have e : cl (N * u - M) = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
      rw [Finset.sum_range_succ, ih, e, mul_zero, add_zero]
  have hτ : ∀ (j : Fin N), τ j = t j.castSucc ∧ τ (j + 1) = t j.succ := fun j => by
    constructor
    · change ((t _ : unitInterval) : ℝ) = _
      congr 2; ext; simp [j.2.le]
    · change ((t _ : unitInterval) : ℝ) = _
      congr 2; ext; simp
  have key : ∀ (j : Fin N) (u : ℝ), (j : ℝ) ≤ N * u → (N : ℝ) * u ≤ j + 1 →
      f u ∈ Icc (t j.castSucc : ℝ) (t j.succ) := fun j u hj hj' => by
    have hle : (t j.castSucc : ℝ) ≤ t j.succ := ht (Fin.castSucc_lt_succ).le
    have e : f u = t j.castSucc + (t j.succ - t j.castSucc) * (N * u - j) := by
      change τ 0 + _ = _
      rw [hval u j hj hj' N j.2, (hτ j).1, (hτ j).2]; ring
    rw [e]
    constructor <;> nlinarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hex : ∀ u : unitInterval, ∃ j : Fin N, (j : ℝ) ≤ N * u ∧ (N : ℝ) * u ≤ j + 1 := fun u => by
    have hu : (0 : ℝ) ≤ N * u := mul_nonneg hNr.le u.2.1
    by_cases h : (N : ℝ) * u < N
    · exact ⟨⟨⌊(N : ℝ) * u⌋₊, (Nat.floor_lt hu).mpr h⟩, Nat.floor_le hu, (Nat.lt_floor_add_one _).le⟩
    · have hu1 : (N : ℝ) * u ≤ N := by nlinarith [u.2.2]
      refine ⟨⟨N - 1, by omega⟩, ?_, ?_⟩ <;> simp only [Nat.cast_sub hN, Nat.cast_one] <;> linarith
  have hmem : ∀ u : unitInterval, f u ∈ Icc (0 : ℝ) 1 := fun u => by
    obtain ⟨j, a, b⟩ := hex u
    have := key j u a b
    exact ⟨(t _).2.1.trans this.1, this.2.trans (t _).2.2⟩
  let φ : C(unitInterval, unitInterval) := ⟨fun u => ⟨f u, hmem u⟩, (hf.comp continuous_subtype_val).subtype_mk _⟩
  have hφ : ∀ (j : Fin N) (u : unitInterval), (j : ℝ) ≤ N * u → (N : ℝ) * u ≤ j + 1 →
      φ u ∈ Icc (t j.castSucc) (t j.succ) := fun j u a b => key j u a b
  refine ⟨φ, fun s => ?_, hφ⟩
  have a0 : φ 0 = 0 := by
    have hs := hval 0 0 (by simp) (by simp) N hN
    refine Subtype.ext ?_
    change τ 0 + ∑ i ∈ Finset.range N, (τ (i + 1) - τ i) * cl (N * 0 - i) = 0
    rw [hs]
    have : τ 0 = t 0 := by change ((t _ : unitInterval) : ℝ) = _; congr 2
    rw [this, h0]; simp
  have a1 : φ 1 = 1 := by
    have h := hφ ⟨N - 1, by omega⟩ 1 (by simp [Nat.cast_sub hN]) (by simp [Nat.cast_sub hN])
    refine le_antisymm unitInterval.le_one' ?_
    have hl := hval 1 (N - 1) (by simp [Nat.cast_sub hN]) (by simp [Nat.cast_sub hN]) N (by omega)
    change (1 : ℝ) ≤ τ 0 + ∑ i ∈ Finset.range N, (τ (i + 1) - τ i) * cl (N * 1 - i)
    rw [hl, Nat.sub_add_cancel hN]
    have : τ N = 1 := by
      change ((t _ : unitInterval) : ℝ) = 1
      have e : (⟨min N N, by omega⟩ : Fin (N + 1)) = Fin.last N := by ext; simp
      rw [e, h1]; rfl
    rw [this, Nat.cast_sub hN]; push_cast; linarith
  exact mem_range_of_exists_le_of_exists_ge φ.continuous ⟨0, by rw [a0]; exact unitInterval.nonneg'⟩
    ⟨1, by rw [a1]; exact unitInterval.le_one'⟩

/-- An instruction whose followers stay close to the curve at matching times. -/
theorem exists_instruction {X : Type*} [MetricSpace X] (c : C(unitInterval, X)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : S17.PortInstruction X, S17.StrictlyFollows p c ∧ ∀ w : C(unitInterval, X), S17.Follows p w →
      ∃ φ : C(unitInterval, unitInterval), Function.Surjective φ ∧ ∀ u, dist (w (φ u)) (c u) < δ := by
  obtain ⟨η, hη, huc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous c.continuous) (δ / 4) (by linarith)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hη
  set N := M + 1 with hNdef
  have hN : 0 < N := Nat.succ_pos _
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hMN : 1 / (N : ℝ) < η := by rw [hNdef]; push_cast; exact hM
  let s : Fin (N + 1) → unitInterval := fun i => ⟨(i : ℝ) / N, by positivity,
    (div_le_one hNr).mpr (by exact_mod_cast Nat.lt_succ_iff.mp i.2)⟩
  have hsv : ∀ i, (s i : ℝ) = (i : ℝ) / N := fun i => rfl
  have hnear : ∀ (i : Fin N) (u : unitInterval), (i : ℝ) ≤ N * u → (N : ℝ) * u ≤ i + 1 →
      dist (c u) (c (s i.castSucc)) < δ / 4 := fun i u h1 h2 => by
    apply huc
    rw [Subtype.dist_eq, Real.dist_eq, hsv, Fin.val_castSucc]
    have e1 : (i : ℝ) / N ≤ u := by rw [div_le_iff₀ hNr]; linarith
    have e2 : (u : ℝ) ≤ i / N + 1 / N := by rw [← add_div, le_div_iff₀ hNr]; linarith
    rw [abs_of_nonneg (by linarith)]; linarith
  refine ⟨⟨N, fun i => Metric.ball (c (s i)) (δ / 2), fun i => Metric.ball (c (s i.castSucc)) (δ / 2)⟩,
    ⟨⟨fun _ => Metric.isOpen_ball, fun _ => Metric.isOpen_ball⟩, δ / 8, by linarith, s, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    refine Subtype.coe_le_coe.mp ?_
    rw [hsv, hsv]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hij) hNr.le
  · exact Subtype.ext (by simp [hsv])
  · exact Subtype.ext (by rw [hsv]; simp [hNr.ne'])
  · exact fun i => Metric.closedBall_subset_ball (by linarith)
  · intro i u hu
    refine Metric.closedBall_subset_ball' ?_
    have h1 : (i : ℝ) / N ≤ u := hu.1
    have h2 : (u : ℝ) ≤ ((i : ℝ) + 1) / N := by
      have : (u : ℝ) ≤ s i.succ := hu.2
      rw [hsv] at this; simpa using this
    have := hnear i u (by rw [div_le_iff₀ hNr] at h1; linarith) (by rw [le_div_iff₀ hNr] at h2; linarith)
    linarith
  · rintro w ⟨t, ht, h0, h1, -, htube⟩
    obtain ⟨φ, hφs, hφ⟩ := interpolate hN ht h0 h1
    refine ⟨φ, hφs, fun u => ?_⟩
    have hu : (0 : ℝ) ≤ N * u := mul_nonneg hNr.le u.2.1
    obtain ⟨j, hj, hj'⟩ : ∃ j : Fin N, (j : ℝ) ≤ N * u ∧ (N : ℝ) * u ≤ j + 1 := by
      by_cases h : (N : ℝ) * u < N
      · exact ⟨⟨⌊(N : ℝ) * u⌋₊, (Nat.floor_lt hu).mpr h⟩, Nat.floor_le hu, (Nat.lt_floor_add_one _).le⟩
      · have hu1 : (N : ℝ) * u ≤ N := by nlinarith [u.2.2]
        refine ⟨⟨N - 1, by omega⟩, ?_, ?_⟩ <;> simp only [Nat.cast_sub hN, Nat.cast_one] <;> linarith
    have a1 : dist (w (φ u)) (c (s j.castSucc)) < δ / 2 := htube j _ (hφ j u hj hj')
    have a2 := hnear j u hj hj'
    have := dist_triangle_right (w (φ u)) (c u) (c (s j.castSucc))
    linarith

variable {Ω : Type} [MeasurableSpace Ω]

/-- **Walks close to a curve away from the marks.** -/
theorem upper_curve {x : SpatialData Ω} {ξ : Ioi (0 : ℝ)} {D : ST2.DGMetric} {c : ℝ≥0} {ω : Ω}
    (hd : ST2.CompletionAddsMarks (ST2.criticalMetric D (x.state ω).1)) (hread : P526.ChartRead ξ D (x.state ω))
    (hr : P526.ChartsRigid x ξ D c ω) (γ : C(unitInterval, ST2.Sphere)) (hγ : ∀ t, γ t ∈ ST2.punctured)
    (q : C(unitInterval, ℂ)) (hq : ∀ t, IGBlueprint.pt (q t) = γ t) {δ : ℝ} (hδ : 0 < δ)
    (hne : ∃ s t, 2 * δ ≤ ‖q s - q t‖) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hlen : ST2.curveLength (ST2.criticalMetric D (x.state ω).1) γ ≤ ENNReal.ofReal ℓ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ j in atTop, ∃ (w : List (S19.FiniteDart (x.index j))) (α : C(unitInterval, ℂ)),
      (∀ u, ‖α u - q u‖ < δ) ∧
      S19.circuitTrace (n := x.index j) (x.finite j ω).1 w = IGBlueprint.pt '' range α ∧
      (w.length : ℝ) ≤ (c * ℓ + e) * b (x.index j) := by
  obtain ⟨ρ, hρ, haway⟩ := P526.curve_away γ hγ
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hρ
  choose f hf using fun t : unitInterval => P526.mem_chartWindow hm (haway t)
  have hfq : ∀ t, (f t : ℂ) = q t := fun t => OnePoint.coe_injective ((hf t).trans (hq t).symm)
  have hfc : Continuous f := by
    refine continuous_induced_rng.mpr ?_
    have : (Subtype.val ∘ f : unitInterval → ℂ) = q := funext hfq
    rw [this]; exact q.continuous
  let F : C(unitInterval, P526.chartWindow m) := ⟨f, hfc⟩
  have hl : P02.curveLength (P526.chartMetric x ξ D m ω) F ≤ ENNReal.ofReal ℓ :=
    (P526.chartLength_le hd _ (hread m) γ F hf).trans hlen
  obtain ⟨p, hp, hfol⟩ := exists_instruction F hδ
  have hchart : Nonempty (P526.chartWindow m) := ⟨f 0⟩
  obtain ⟨s₀, t₀, hst⟩ := hne
  have hnc : ∃ s t, F s ≠ F t := ⟨s₀, t₀, fun h => by
    have : q s₀ = q t₀ := by rw [← hfq, ← hfq]; exact congrArg Subtype.val h
    rw [this, sub_self, norm_zero] at hst; linarith⟩
  let e' : ℝ≥0 := ⟨e, he.le⟩
  filter_upwards [(hr m hchart).1 F hnc (hl.trans_lt ENNReal.ofReal_lt_top) p hp e' he] with j hj
  obtain ⟨w, hw, hfw, hcost⟩ := hj
  obtain ⟨φ, hφs, hφ⟩ := hfol _ hfw
  let W : C(unitInterval, P526.chartWindow m) := walkDraw (x.finite j ω) w ⟨P526.chartWindow m, hchart.some⟩
  have hW : ∀ t, IGBlueprint.pt (W t : ℂ) = walkPoint (x.finite j ω) w t := P526.draw_spec hw
  let α : C(unitInterval, ℂ) := ⟨fun u => W (φ u), continuous_subtype_val.comp (W.continuous.comp φ.continuous)⟩
  have hα : ∀ u, ‖α u - q u‖ < δ := fun u => by
    have := hφ u
    rw [Subtype.dist_eq, dist_eq_norm] at this
    rw [← hfq]; exact this
  have hne' : w.steps ≠ [] := fun h => by
    have hconst : ∀ t : unitInterval, walkPoint (x.finite j ω) w t = vertexLocation (x.finite j ω) (dartOf _ w.start) :=
      fun t => by simp [walkPoint, h]
    have : α s₀ = α t₀ := OnePoint.coe_injective
      (((hW (φ s₀)).trans (hconst _)).trans ((hW (φ t₀)).trans (hconst _)).symm)
    have h1 := hα s₀
    have h2 := hα t₀
    rw [← this] at h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub (q s₀) (α s₀) (q t₀)
    rw [norm_sub_rev (q s₀) (α s₀)] at h3
    linarith
  refine ⟨darts _ w, α, hα, ?_, ?_⟩
  · rw [walk_trace _ w hw.1 hne']
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      obtain ⟨u, rfl⟩ := hφs t
      exact ⟨α u, ⟨u, rfl⟩, hW (φ u)⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨φ u, (hW (φ u)).symm⟩
  · rw [darts_length]
    have h1 : ENNReal.ofReal ((w.steps.length : ℝ) / b (x.index j)) ≤ ENNReal.ofReal (c * ℓ + e) := by
      refine hcost.trans ?_
      rw [ENNReal.ofReal_add (by positivity) he.le, ENNReal.ofReal_mul c.coe_nonneg, ENNReal.ofReal_coe_nnreal]
      refine add_le_add (mul_le_mul_right hl _) (le_of_eq ?_)
      rw [← ENNReal.ofReal_coe_nnreal]; rfl
    rw [← div_le_iff₀ (b_pos _)]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1

end CriticalFK.P1438
