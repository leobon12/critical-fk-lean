import CriticalFK.P348Final

/-! P1601: the constants of P348 with q₀, q, L chosen before the compact set (proof of `P348.exists_fix`, reordered). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1601
open MoT.S03S2 S10 S15 P348

variable {g : ShellGeometry} {U : Window} {V : Type*} [MeasurableSpace V] {cat : S14.AtomCatalogue (LocalPair U) ℕ}
  {draw : ℤ → ℕ → LocalPair U → ℝ → V} {R α : ℝ}

/-- The constants exist, and q₀, q, L do not depend on the radius Rl. -/
theorem exists_fix_uniform (hg : g.Valid) (hUR : closure (points U) ⊆ Metric.ball 0 R)
    (hU : points U = {z : ℂ | g.inner < ‖z‖ ∧ ‖z‖ < g.outer}) (hUc : IsCompact (closure (points U))) (hα : 0 < α)
    (hc : cat.IsMeasurable) (hd : ∀ i j, Measurable (fun p : LocalPair U × ℝ => draw i j p.1 p.2))
    (hv : ∀ᵐ f ∂prototypePairLaw U R, cat.ValidAt f) : ∃ (q₀ : ℝ) (q L : ℕ), 0 < q₀ ∧ 0 < q ∧ ∀ Rl : ℝ, 0 ≤ Rl →
      ∃ F : Fix g U cat draw R α Rl, F.q₀ = q₀ ∧ F.q = q ∧ F.L = L := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := id hg
  set E := g.enlargement with hE
  set μ := g.gridMesh with hμ
  have hE0 : 0 < E := by linarith
  have hRo : 0 < g.outerCircle := by linarith
  set ϱ : ℝ := g.outerCircle + 3 * E + 2 with hϱ
  have hϱ0 : 0 < ϱ := by linarith
  set κ : ℝ := ϱ - 1 with hκ
  -- the ratio
  obtain ⟨k0, hk0⟩ := pow_unbounded_of_one_lt (max 32 (ϱ / min E (g.inner - μ))) (by exact_mod_cast (by omega : 1 < g.base) : (1 : ℝ) < g.base)
  have hmin : 0 < min E (g.inner - μ) := lt_min hE0 (by linarith)
  have hk32 : (32 : ℝ) < ((g.base ^ k0 : ℕ) : ℝ) := by push_cast; exact (le_max_left _ _).trans_lt hk0
  have hkϱ : ϱ / ((g.base ^ k0 : ℕ) : ℝ) < min E (g.inner - μ) := by
    have h9 : ϱ / min E (g.inner - μ) < ((g.base ^ k0 : ℕ) : ℝ) := by push_cast; exact (le_max_right _ _).trans_lt hk0
    rw [div_lt_iff₀ (by linarith)]; rw [div_lt_iff₀ hmin] at h9; linarith
  have hk00 : 0 < k0 := by
    rcases Nat.eq_zero_or_pos k0 with h | h
    · rw [h] at hk32; norm_num at hk32
    · exact h
  set m : ℝ := ((g.base ^ k0 : ℕ) : ℝ) with hmdef
  obtain ⟨Mp, hMp, HP⟩ := exists_patch (R := ϱ) (r := ϱ) (κ := κ) (s := 1 / m) hϱ0 (by linarith) (by linarith) (by positivity)
  obtain ⟨w, i, Y, pw⟩ := HP 0 (fun y hy => by
    have h10 : y ∈ Metric.ball (0 : ℂ) (1 / m * ϱ) := hy
    refine mem_Dk.2 ((mem_ball_zero_iff.1 h10).trans_le ?_)
    rw [one_div, inv_mul_le_iff₀ (by linarith)]; nlinarith)
  let e : Env := ⟨ϱ, κ, m, g.outerCircle, 3 * E, (⌊2 * (3 * E / μ)⌋₊ + 1) ^ 2, Mp, w, i, Y, hk32.le, by linarith, by linarith, hRo, by linarith,
    by linarith, by linarith [min_le_left E (g.inner - μ)], hMp, pw⟩
  obtain ⟨M', hM', hmom⟩ := e.moment
  obtain ⟨w0, hw0, Hw⟩ := exists_good (T := e.T) e.T_pos (C0 := 1) (κ := 100 / α) le_rfl (by positivity) (fun s => M' (s + 2))
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set q : ℕ := ⌈w0 / Real.log 2⌉₊ with hq
  have hqw : w0 ≤ q * Real.log 2 := by rw [← div_le_iff₀ hlog]; exact Nat.le_ceil _
  have hq0 : 0 < q := Nat.ceil_pos.2 (by positivity)
  obtain ⟨L, c, θ, K, k1, mm, HG⟩ := Hw _ hqw
  have hok := (HG 0 0).1.ok
  have hCw : 0 ≤ Par.Cw ⟨q * Real.log 2, 0, 0, 1, L, 100 / α, c, θ, K, k1, 1 / 4⟩ := by
    have h11 := hok.κ; have h12 := hok.E1; have h13 := hok.c; have h14 : 0 < (q : ℝ) * Real.log 2 := by linarith
    unfold Par.Cw; positivity
  obtain ⟨δ, hδ, Hδ⟩ := e.tilt_small (ε := 1 / 4 / (Par.Cw ⟨q * Real.log 2, 0, 0, 1, L, 100 / α, c, θ, K, k1, 1 / 4⟩ + 1))
    (div_pos (by norm_num) (by linarith))
  have hne : (points U).Nonempty := by
    refine ⟨(((g.inner + g.outer) / 2 : ℝ) : ℂ), ?_⟩
    rw [hU]
    change g.inner < ‖_‖ ∧ ‖_‖ < g.outer
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; constructor <;> linarith
  have hcl : closure (points U) ⊆ points (Dk (g.outer + 1)) := by
    have : closure (points U) ⊆ Metric.closedBall 0 g.outer := closure_minimal (fun y hy => by
      rw [hU] at hy; exact mem_closedBall_zero_iff.2 hy.2.le) Metric.isClosed_closedBall
    exact fun y hy => mem_Dk.2 (by have := mem_closedBall_zero_iff.1 (this hy); linarith)
  obtain ⟨q₀, hq1, hq2, Hq⟩ := trial_unif (U := U) (R := R) (ϱ := ϱ) (ρ₂ := g.outer + 1) (κ' := κ) hUc hcl hUR hne (by linarith) (by linarith)
    hc hd hv (q * Real.log 2 / 4) hδ
  refine ⟨q₀, q, L, hq1, hq0, fun Rl hRl => ?_⟩
  obtain ⟨M₀, hM₀, H₀⟩ := exists_patch (R := 4 * Rl + 12 * μ + ϱ + 1) (r := ϱ) (κ := κ) (s := 1) (by linarith) (by linarith) (by linarith) one_pos
  exact ⟨⟨hg, e, k0, hk00, rfl, rfl, rfl, (by change 3 * E ≤ κ; linarith), le_rfl, (fun y hy v hv => by
      rw [hU] at hy
      have h15 := norm_add_le v y
      have h16 : ‖y‖ ≤ ‖v + y‖ + ‖v‖ := by simpa using norm_sub_le (v + y) v
      constructor
      · change _ < ϱ; linarith [hy.2]
      · refine (hkϱ.trans_le (min_le_right _ _)).trans_le ?_
        linarith [hy.1]), 4 * Rl + 12 * μ + ϱ + 1, hRl, le_rfl, M₀, hM₀, (fun z hz => H₀ z fun y hy => by
      have h17 : dist y z < 1 * ϱ := hy
      rw [dist_eq_norm, one_mul] at h17
      have h18 : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa using norm_add_le (y - z) z
      have hz' : ‖z‖ + ϱ ≤ 4 * Rl + 12 * μ + ϱ + 1 := hz
      exact mem_Dk.2 (by linarith)), M', hM', hmom, q, hq0, 100 / α, rfl, L, c, θ, K, k1, mm, HG, δ, (fun u0 n => Hδ), q₀, ⟨hq1, hq2⟩, hc, hd,
      (fun E hE i hi v hv => Hq E hE i hi v (by change _ ≤ ϱ - 1; linarith))⟩, rfl, rfl, rfl⟩

end CriticalFK.P1601
