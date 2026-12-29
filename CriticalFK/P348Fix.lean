import CriticalFK.P348Stop
import CriticalFK.P348CellBd
import CriticalFK.P348Trial
import CriticalFK.P348Const

/-! P348: the constants, in their order, and the chain of a place for given N, labels and tests. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348
open MoT.S03S2 S10 S15

/-- All constants which do not depend on N, on the labels and on the tests. -/
structure Fix (g : ShellGeometry) (U : Window) {V : Type*} [MeasurableSpace V] (cat : S14.AtomCatalogue (LocalPair U) ℕ)
    (draw : ℤ → ℕ → LocalPair U → ℝ → V) (R α Rl : ℝ) where
  hg : g.Valid
  e : Env
  k0 : ℕ
  hk0 : 0 < k0
  hm : e.m = (g.base ^ k0 : ℕ)
  hRo : e.Ro = g.outerCircle
  hB : e.B = 3 * g.enlargement
  Bκ : e.B ≤ e.κ
  hn : (⌊2 * (e.B / g.gridMesh)⌋₊ + 1) ^ 2 ≤ e.n₀
  hU : ∀ y ∈ points U, ∀ v : ℂ, ‖v‖ ≤ g.gridMesh → ‖v + y‖ < e.ϱ ∧ e.ϱ / e.m < ‖v + y‖
  Rb : ℝ
  hRl : 0 ≤ Rl
  hRb : 4 * Rl + 12 * g.gridMesh + e.ϱ + 1 ≤ Rb
  M₀ : ℝ → ℝ≥0∞
  hM₀ : ∀ t, M₀ t ≠ ⊤
  pat : ∀ z : ℂ, ‖z‖ + e.ϱ ≤ Rb → ∃ w i Y, Patch Rb e.ϱ e.κ z 1 M₀ w i Y
  M' : ℝ → ℝ
  hM' : ∀ t, 0 ≤ M' t
  mom : ∀ t, 0 ≤ t → ∀ Vs, e.Off Vs → ∫⁻ p, ENNReal.ofReal (Real.exp (t * e.Nf Vs (e.w p.1, e.w p.2)))
    ∂(S01.diskLaw 0 e.ϱ).prod (S01.diskLaw 0 e.ϱ) ≤ ENNReal.ofReal (M' t)
  q : ℕ
  hq : 0 < q
  κc : ℝ
  hκc : κc = 100 / α
  L : ℕ
  c : ℝ
  θ : ℝ
  K : ℝ
  k1 : ℝ
  mm : ℝ
  good : ∀ (u0 : ℝ) (n : ℕ), Good ⟨q * Real.log 2, u0, n, 1, L, κc, c, θ, K, k1, 1 / 4⟩ e.T mm ∧ M' (θ + 1 + 2) ≤ mm ∧
    M' (Par.Θ ⟨q * Real.log 2, u0, n, 1, L, κc, c, θ, K, k1, 1 / 4⟩ + 2) ≤ mm ∧
    M' (Par.Θ ⟨q * Real.log 2, u0, n, 1, L, κc, c, θ, K, k1, 1 / 4⟩ + θ + 2) ≤ mm
  δ : ℝ≥0∞
  small : ∀ (u0 : ℝ) (n : ℕ), ∀ φ : Set e.Z, MeasurableSet φ → e.nu φ ≤ δ →
    e.nuT.real φ ≤ 1 / 4 / (Par.Cw ⟨q * Real.log 2, u0, n, 1, L, κc, c, θ, K, k1, 1 / 4⟩ + 1)
  q₀ : ℝ
  hq₀ : 0 < q₀ ∧ q₀ < 1
  hcat : cat.IsMeasurable
  hdraw : ∀ i j, Measurable (fun p : LocalPair U × ℝ => draw i j p.1 p.2)
  tr : ∀ E : ℤ → Set V, (∀ i, MeasurableSet (E i)) → ∀ i, (ShellTests.mk cat draw E).prototypeFailure R i ≤ ENNReal.ofReal q₀ →
    ∀ v : ℂ, ‖v‖ ≤ g.gridMesh → ∀ h h' : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd h (points e.D) → InnerProductSpace.HarmonicOnNhd h' (points e.D) →
      (∀ z : ℂ, ‖z‖ ≤ e.κ → |h z| ≤ q * Real.log 2 / 4) → (∀ z : ℂ, ‖z‖ ≤ e.κ → |h' z - h' 0| ≤ q * Real.log 2 / 4) →
      (((S01.diskLaw 0 e.ϱ).prod (S01.diskLaw 0 e.ϱ)).prod slotLaw) {p | (pairAt U v (regular e.D h + p.1.1, regular e.D h' + p.1.2), p.2)
        ∈ failSet ⟨cat, draw, E⟩ i} ≤ δ

variable {g : ShellGeometry} {U : Window} {V : Type*} [MeasurableSpace V] {cat : S14.AtomCatalogue (LocalPair U) ℕ}
  {draw : ℤ → ℕ → LocalPair U → ℝ → V} {R α Rl : ℝ}

/-- **The constants exist.** -/
theorem exists_fix (hg : g.Valid) (hUR : closure (points U) ⊆ Metric.ball 0 R)
    (hU : points U = {z : ℂ | g.inner < ‖z‖ ∧ ‖z‖ < g.outer}) (hUc : IsCompact (closure (points U))) (hα : 0 < α) (hRl : 0 ≤ Rl)
    (hc : cat.IsMeasurable) (hd : ∀ i j, Measurable (fun p : LocalPair U × ℝ => draw i j p.1 p.2))
    (hv : ∀ᵐ f ∂prototypePairLaw U R, cat.ValidAt f) : Nonempty (Fix g U cat draw R α Rl) := by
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
  obtain ⟨M₀, hM₀, H₀⟩ := exists_patch (R := 4 * Rl + 12 * μ + ϱ + 1) (r := ϱ) (κ := κ) (s := 1) (by linarith) (by linarith) (by linarith) one_pos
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
      (fun E hE i hi v hv => Hq E hE i hi v (by change _ ≤ ϱ - 1; linarith))⟩⟩

end CriticalFK.P348
