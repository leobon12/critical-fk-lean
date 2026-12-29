import CriticalFK.P1877Cross

/-! P1953: joins in the lowered tubes (part (1) of `P1877.Gap3`). For large J a closed tube has new diameter at most c w, with one J
for all shells and all metrics with the given moduli. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1953
open I01 P567 H20 P1877

/-- Finitely many points of an open connected set lie in a compact connected subset. -/
theorem exists_continuum {U : Set ℂ} (hU : IsOpen U) (hc : IsConnected U) {F : Set ℂ} (hF : F.Finite) (hFU : F ⊆ U) :
    ∃ K : Set ℂ, IsCompact K ∧ IsPreconnected K ∧ K.Nonempty ∧ F ⊆ K ∧ K ⊆ U := by
  obtain ⟨c, hcU⟩ := hc.nonempty
  have hp : IsPathConnected U := hU.isConnected_iff_isPathConnected.1 hc
  suffices h : F ⊆ U → ∃ K : Set ℂ, IsCompact K ∧ IsPreconnected K ∧ c ∈ K ∧ F ⊆ K ∧ K ⊆ U by
    obtain ⟨K, h1, h2, h3, h4⟩ := h hFU
    exact ⟨K, h1, h2, ⟨c, h3⟩, h4⟩
  clear hFU
  induction F, hF using Set.Finite.induction_on with
  | empty => exact fun _ => ⟨{c}, isCompact_singleton, isPreconnected_singleton, rfl, empty_subset _, singleton_subset_iff.2 hcU⟩
  | @insert a F _ _ ih =>
    intro hs
    obtain ⟨K, h1, h2, h3, h4, h5⟩ := ih ((subset_insert _ _).trans hs)
    obtain ⟨γ, hγ⟩ := hp.joinedIn c hcU a (hs (mem_insert _ _))
    refine ⟨K ∪ range γ, h1.union (isCompact_range γ.continuous),
      h2.union c h3 ⟨0, γ.source⟩ (isPreconnected_range γ.continuous), Or.inl h3, ?_, ?_⟩
    · exact insert_subset (Or.inr ⟨1, γ.target⟩) (h4.trans subset_union_left)
    · exact union_subset h5 (range_subset_iff.2 hγ)

variable {lo hi : ℕ → ℝ} {ξ : ℝ} {a : Scene} {r : Room} {x t : Fin 2 → ℂ} {d δ₀ ε b T : ℝ} {q : Gates} {I : Finset (Fin q.n)}

theorem tube_shell (ha : a.Good r x t d δ₀ ε q I b T) (j : Fin 2) : a.N j ⊆ {w | 1 < ‖w‖ ∧ ‖w‖ < 2} := by
  refine Subset.trans (closure_mono fun w hw => ?_) ha.supp_χ
  exact ((ha.positive w).2 ⟨j, hw⟩).ne'

theorem tube_compact (ha : a.Good r x t d δ₀ ε q I b T) (j : Fin 2) : IsCompact (a.N j) :=
  ha.compact_χ.isCompact.of_isClosed_subset isClosed_closure
    (closure_mono fun w hw => ((ha.positive w).2 ⟨j, hw⟩).ne')

theorem ball_four {v : ℂ} {ρ : ℝ} (hv : ‖v‖ ≤ 3) (hρ : ρ ≤ 1) : Metric.ball v ρ ⊆ Metric.ball 0 4 := by
  refine Metric.ball_subset_ball' ?_
  rw [dist_zero_right]; linarith

/-- The closed tube j has new diameter at most c w for all large J. -/
theorem tube_cost (hξ : 0 < ξ) (hmod : Moduli lo hi) (ha : a.Good r x t d δ₀ ε q I b T) {c : ℝ} (hc : 0 < c) (j : Fin 2) :
    ∃ J₀ : ℝ, 0 ≤ J₀ ∧ ∀ J ≥ J₀, ∀ (s : S15.Shell) (w : ℝ) (m m' : P02.Distance Chart), Full s → 0 < w →
      P02.IsLocalLengthMetric m → Fits lo hi s w m → P569.Weighted ξ ((a.recipe J).placed s) m m' →
      ∀ y z : Chart, coord s y ∈ a.N j → coord s z ∈ a.N j →
        P02.internalDistance m' (coord s ⁻¹' Metric.ball 0 4) y z ≤ ENNReal.ofReal (c * w) := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ, ∀ v, a.g v ≤ G := by
    obtain ⟨G, hG⟩ := ha.compact_g.exists_bound_of_continuous ha.smooth_g.continuous
    exact ⟨G, fun v => (le_abs_self _).trans (hG v)⟩
  have hE := Real.exp_pos (ξ * G)
  obtain ⟨n, hn⟩ := exists_rad (show 0 < c / 4 / Real.exp (ξ * G) by positivity)
  have hn' : Real.exp (ξ * G) * rad n ≤ c / 4 := by rwa [le_div_iff₀ hE, mul_comm] at hn
  have hh := (hmod n).2
  -- the net of centres in the open tube
  obtain ⟨F, hFU, hF, hcov⟩ : ∃ F ⊆ a.U j, F.Finite ∧ a.N j ⊆ ⋃ v ∈ F, Metric.ball v (hi n) := by
    refine (tube_compact ha j).elim_finite_subcover_image (fun v _ => Metric.isOpen_ball) fun v hv => ?_
    obtain ⟨u, hu, hvu⟩ := Metric.mem_closure_iff.1 hv _ hh
    exact mem_iUnion₂.2 ⟨u, hu, hvu⟩
  obtain ⟨K, hK, hKc, hKn, hFK, hKU⟩ := exists_continuum (ha.tube j).1 (ha.tube j).2 hF hFU
  obtain ⟨ρ, hρ, hρU⟩ := hK.exists_cthickening_subset_open (ha.tube j).1 hKU
  -- the lowering is bounded below near K
  obtain ⟨η, hη, hηχ⟩ : ∃ η : ℝ, 0 < η ∧ ∀ v ∈ Metric.thickening ρ K, η ≤ a.χ v := by
    obtain ⟨v, hv, hmin⟩ := (hK.cthickening (r := ρ)).exists_isMinOn (hKn.mono (Metric.self_subset_cthickening K))
      ha.smooth_χ.continuous.continuousOn
    exact ⟨a.χ v, (ha.positive v).2 ⟨j, hρU hv⟩, fun u hu => hmin (Metric.thickening_subset_cthickening _ _ hu)⟩
  have hNz : a.N j ⊆ zone := fun v hv => by
    have := tube_shell ha j hv; exact ⟨this.1.le, by linarith [this.2]⟩
  obtain ⟨C, hC, hchain⟩ := chain_cost hmod hK hKc (hKU.trans (subset_closure.trans hNz)) hρ
  obtain ⟨J₀, hJ0, hJ⟩ : ∃ J₀ : ℝ, 0 ≤ J₀ ∧ ∀ J ≥ J₀, Real.exp (ξ * (G - J * η)) * C ≤ c / 4 := by
    refine ⟨max 0 ((G - Real.log (c / 4 / C) / ξ) / η), le_max_left _ _, fun J hJ => ?_⟩
    have h1 : (G - Real.log (c / 4 / C) / ξ) / η ≤ J := (le_max_right _ _).trans hJ
    rw [div_le_iff₀ hη] at h1
    have h2 : G - J * η ≤ Real.log (c / 4 / C) / ξ := by linarith
    rw [le_div_iff₀ hξ] at h2
    have h3 : Real.exp (ξ * (G - J * η)) ≤ c / 4 / C := by
      rw [← Real.exp_log (show 0 < c / 4 / C by positivity)]
      exact Real.exp_le_exp.2 (by linarith)
    rwa [le_div_iff₀ hC] at h3
  refine ⟨J₀, hJ0, fun J hJJ s w m m' hs hw hm hf hW y z hy hz => ?_⟩
  have hJpos : 0 ≤ J := hJ0.trans hJJ
  have hcont := shift_continuous ha J s
  have hm' := weighted_metric hcont hm hW
  -- every point of the closed tube is joined to a centre
  have arrive (y : Chart) (hy : coord s y ∈ a.N j) : ∃ y' : Chart, coord s y' ∈ K ∧
      P02.internalDistance m' (coord s ⁻¹' Metric.ball 0 4) y y' ≤ ENNReal.ofReal (c / 4 * w) := by
    obtain ⟨v, hv, hyv⟩ := mem_iUnion₂.1 (hcov hy)
    have hvK := hFK hv
    obtain ⟨y', hy'⟩ := hs.2 v (by have := (hNz (subset_closure (hFU hv))).2; linarith)
    refine ⟨y', hy' ▸ hvK, ?_⟩
    have h1 := hf.join (n := n) (z := y') (hNz hy) (by rw [hy']; exact (Metric.mem_ball.1 hyv).le)
      (ball_four (hNz hy).2 ((rad_le n).trans (by norm_num)))
    refine (internal_le_weight (M := G) hξ.le hcont hm hW (fun u _ => ?_) _ _).trans ((mul_le_mul_right h1 _).trans ?_)
    · change a.g (coord s u) - J * a.χ (coord s u) ≤ G
      have := mul_nonneg hJpos (ha.nonneg (coord s u))
      linarith [hG (coord s u)]
    · rw [← ENNReal.ofReal_mul hE.le, ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hn' hw.le)
  obtain ⟨y', hy', h1⟩ := arrive y hy
  obtain ⟨z', hz', h2⟩ := arrive z hz
  have h3 : P02.internalDistance m' (coord s ⁻¹' Metric.ball 0 4) y' z' ≤ ENNReal.ofReal (c / 4 * w) := by
    have hsub : Metric.thickening ρ K ⊆ Metric.ball 0 4 := fun v hv => by
      have := (hNz (subset_closure (hρU (Metric.thickening_subset_cthickening _ _ hv)))).2
      rw [mem_ball_zero_iff]; linarith
    refine (internal_mono (preimage_mono hsub) _ _).trans ((internal_le_weight (M := G - J * η) hξ.le hcont hm hW
      (fun u hu => ?_) _ _).trans ((mul_le_mul_right (hchain s w m hs hw hm hf y' z' hy' hz') _).trans ?_))
    · change a.g (coord s u) - J * a.χ (coord s u) ≤ G - J * η
      have := mul_le_mul_of_nonneg_left (hηχ _ hu) hJpos
      linarith [hG (coord s u)]
    · rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hJ J hJJ) hw.le)
  refine (P46.internalDistance_triangle m' hm' _ _ y' _).trans ((add_le_add h1
    ((P46.internalDistance_triangle m' hm' _ _ z' _).trans (add_le_add h3 ((internal_symm hm' _ _ _).le.trans h2)))).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : 0 < c * w := by positivity
  linarith

end CriticalFK.P1953
