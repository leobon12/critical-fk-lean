import CriticalFK.P348Ref
import CriticalFK.P348Loc
import CriticalFK.P348Transfer
import CriticalFK.P546PlanDefs

/-! P1744: the constants of the chain with one failure bound for all radii, and the trivial sampler. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1744
open MoT.S03S2 S10 S15 P348

variable {g : ShellGeometry} {U : Window} {V : Type*} [MeasurableSpace V] {cat : S14.AtomCatalogue (LocalPair U) ℕ}
  {draw : ℤ → ℕ → LocalPair U → ℝ → V} {R α : ℝ}

/-- **The constants exist**, with one failure bound for all radii `Rl` (proof of `P348.exists_fix`, other order). -/
theorem exists_fix_unif (hg : g.Valid) (hUR : closure (points U) ⊆ Metric.ball 0 R)
    (hU : points U = {z : ℂ | g.inner < ‖z‖ ∧ ‖z‖ < g.outer}) (hUc : IsCompact (closure (points U))) (hα : 0 < α)
    (hc : cat.IsMeasurable) (hd : ∀ i j, Measurable (fun p : LocalPair U × ℝ => draw i j p.1 p.2))
    (hv : ∀ᵐ f ∂prototypePairLaw U R, cat.ValidAt f) : ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ Rl : ℝ, 0 ≤ Rl → ∃ F : Fix g U cat draw R α Rl, F.q₀ = q₀ := by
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
  refine ⟨q₀, hq1, fun Rl hRl => ?_⟩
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
      (fun E hE i hi v hv => Hq E hE i hi v (by change _ ≤ ϱ - 1; linarith))⟩, rfl⟩


/-! ### The trivial sampler -/

abbrev Uw : Window := P546.trialWindow
/-- What a trial sees: the pair and one uniform variable. -/
abbrev VV := LocalPair Uw × ℝ

/-- The geometry of the trials. -/
def gT : ShellGeometry := ⟨1/2, 5, 1/4, 6, 1/100, 2, 30, 0⟩

def cat1 : S14.AtomCatalogue (LocalPair Uw) ℕ := ⟨fun _ => 1, fun _ j => j, fun _ j => if j = 0 then 1 else 0⟩
def draw1 (_ : ℤ) (_ : ℕ) (f : LocalPair Uw) (u : ℝ) : VV := (f, u)

/-- Success: the pair lies in T and the uniform variable is at least Φ. -/
def EV (Φ : ℤ → LocalPair Uw → ℝ≥0∞) (T : Set (LocalPair Uw)) (i : ℤ) : Set VV := {p | p.1 ∈ T ∧ Φ i p.1 ≤ ENNReal.ofReal p.2}

theorem gT_valid : gT.Valid := by unfold gT ShellGeometry.Valid; norm_num
theorem gT_mesh : gT.gridMesh ≤ gT.inner - gT.clearance := by unfold gT; norm_num
theorem Uw_eq : points Uw = {z : ℂ | gT.inner < ‖z‖ ∧ ‖z‖ < gT.outer} := rfl

theorem Uw_ne : (points Uw).Nonempty := ⟨1, by change 1/2 < ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ < 5; norm_num⟩

theorem Uw_cl : closure (points Uw) ⊆ Metric.closedBall 0 5 :=
  closure_minimal (fun _ hy => mem_closedBall_zero_iff.2 hy.2.le) Metric.isClosed_closedBall

theorem Uw_cpt : IsCompact (closure (points Uw)) := (isCompact_closedBall (0 : ℂ) 5).of_isClosed_subset isClosed_closure Uw_cl

theorem Uw_ball : closure (points Uw) ⊆ Metric.ball 0 6 := Uw_cl.trans (Metric.closedBall_subset_ball (by norm_num))

theorem cat1_meas : cat1.IsMeasurable := ⟨measurable_const, fun _ => measurable_const, fun _ => measurable_const⟩

theorem draw1_meas (i : ℤ) (j : ℕ) : Measurable fun p : LocalPair Uw × ℝ => draw1 i j p.1 p.2 := measurable_id

theorem cat1_valid (f : LocalPair Uw) : cat1.ValidAt f := by
  refine ⟨Nat.one_pos, fun j hj => ?_, fun j hj => ?_, ?_, ?_⟩
  · have : j = 0 := Nat.lt_one_iff.1 hj
    simp [cat1, this]
  · have : j ≠ 0 := by have : 1 ≤ j := hj; omega
    simp [cat1, this]
  · simp [cat1]
  · exact fun _ _ _ _ h => h

variable {Φ : ℤ → LocalPair Uw → ℝ≥0∞} {T : Set (LocalPair Uw)}

theorem EV_meas (hΦ : ∀ i, Measurable (Φ i)) (hT : MeasurableSet T) (i : ℤ) : MeasurableSet (EV Φ T i) :=
  (hT.preimage measurable_fst).inter (measurableSet_le ((hΦ i).comp measurable_fst) measurable_snd.ennreal_ofReal)

/-- A uniform variable lies below y ≤ 1 with probability y. -/
theorem phase_lt {y : ℝ≥0∞} (hy : y ≤ 1) : phaseLaw {u | ENNReal.ofReal u < y} = y := by
  have hy' : y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hy
  have h1 : y.toReal ≤ 1 := by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hy
  have h0 : 0 ≤ y.toReal := ENNReal.toReal_nonneg
  have m : MeasurableSet {u : ℝ | ENNReal.ofReal u < y} := measurableSet_lt ENNReal.measurable_ofReal measurable_const
  have e : {u : ℝ | ENNReal.ofReal u < y} ∩ Icc 0 1 = Ico 0 y.toReal := by
    ext u
    constructor
    · rintro ⟨a, b⟩; exact ⟨b.1, (ENNReal.ofReal_lt_iff_lt_toReal b.1 hy').1 a⟩
    · rintro ⟨a, b⟩; exact ⟨(ENNReal.ofReal_lt_iff_lt_toReal a hy').2 b, a, by linarith⟩
  rw [phaseLaw, Measure.restrict_apply m, e, Real.volume_Ico, sub_zero, ENNReal.ofReal_toReal hy']

/-- The failing mass of one trial, given the pair. -/
theorem fail_mass (hΦ1 : ∀ i f, Φ i f ≤ 1) (i : ℤ) (f : LocalPair Uw) :
    phaseLaw {u | (f, u) ∉ EV Φ T i} = if f ∈ T then Φ i f else 1 := by
  split_ifs with h
  · have e : {u : ℝ | (f, u) ∉ EV Φ T i} = {u | ENNReal.ofReal u < Φ i f} := by ext u; simp [EV, h]
    rw [e, phase_lt (hΦ1 i f)]
  · have e : {u : ℝ | (f, u) ∉ EV Φ T i} = univ := by ext u; simp [EV, h]
    rw [e, phaseLaw, Measure.restrict_apply_univ, Real.volume_Icc]; simp

/-- The prototype failure of the trivial sampler. -/
theorem proto_le (hΦ1 : ∀ i f, Φ i f ≤ 1) (hT : MeasurableSet T) {q : ℝ} (hq : 0 ≤ q) {i : ℤ}
    (h1 : prototypePairLaw Uw 6 Tᶜ ≤ ENNReal.ofReal (q / 2)) (h2 : ∫⁻ f, Φ i f ∂prototypePairLaw Uw 6 ≤ ENNReal.ofReal (q / 2)) :
    (ShellTests.mk cat1 draw1 (EV Φ T)).prototypeFailure 6 i ≤ ENNReal.ofReal q := by
  have h3 : (ShellTests.mk cat1 draw1 (EV Φ T)).prototypeFailure 6 i ≤ ∫⁻ f, Tᶜ.indicator 1 f + Φ i f ∂prototypePairLaw Uw 6 := by
    unfold ShellTests.prototypeFailure
    refine lintegral_mono fun f => ?_
    have e : ∑ j ∈ Finset.range (cat1.count f), cat1.weight f j * phaseLaw {u | draw1 i j f u ∉ EV Φ T i} = if f ∈ T then Φ i f else 1 := by
      rw [← fail_mass hΦ1 i f]; simp [cat1, draw1]
    refine e.le.trans ?_
    by_cases h : f ∈ T <;> simp [h]
  refine h3.trans ?_
  rw [lintegral_add_left (measurable_one.indicator hT.compl), lintegral_indicator_one hT.compl]
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; simp

/-- The constants of the trials. -/
abbrev FT (Rl : ℝ) := Fix gT Uw cat1 draw1 6 (1/10) Rl

theorem exists_FT : ∃ q₀ : ℝ, 0 < q₀ ∧ ∀ Rl : ℝ, 0 ≤ Rl → ∃ F : FT Rl, F.q₀ = q₀ :=
  exists_fix_unif gT_valid Uw_ball Uw_eq Uw_cpt (by norm_num) cat1_meas draw1_meas (ae_of_all _ cat1_valid)

end CriticalFK.P1744
