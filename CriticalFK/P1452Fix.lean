import CriticalFK.P568Plan
import CriticalFK.P519Fields
import CriticalFK.P348Transfer

/-! P1452: the coin of a profile as a one-atom test, and constants of P348 which do not depend on the compact. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1452
open I01 P568 S15

/-! ### The test of a profile -/

/-- One atom. -/
def cat : S14.AtomCatalogue (LocalPair shellWindow) ℕ := S14.singletonCatalogue fun _ => 0

/-- The output is the local pair together with the coin. -/
def draw (_ : ℤ) (_ : ℕ) (f : LocalPair shellWindow) (u : ℝ) : LocalPair shellWindow × ℝ := (f, u)

/-- The coin falls below the profile. -/
def ev (Ψ : P568.Profile) (i : ℤ) : Set (LocalPair shellWindow × ℝ) := {p | ENNReal.ofReal p.2 < min (Ψ i p.1) 1}

abbrev test (Ψ : P568.Profile) : ShellTests shellWindow (LocalPair shellWindow × ℝ) := ⟨cat, draw, ev Ψ⟩

theorem cat_meas : cat.IsMeasurable := ⟨measurable_const, fun _ => measurable_const, fun _ => measurable_const⟩

theorem cat_valid (f : LocalPair shellWindow) : cat.ValidAt f := by
  refine ⟨Nat.one_pos, fun j hj => ?_, fun j hj => ?_, ?_, ?_⟩
  · have : j = 0 := Nat.lt_one_iff.1 hj
    subst this; simp [cat, S14.singletonCatalogue]
  · have : j ≠ 0 := (Nat.lt_of_lt_of_le Nat.one_pos hj).ne'
    simp [cat, S14.singletonCatalogue, this]
  · simp [cat, S14.singletonCatalogue]
  · intro a ha b hb _
    have h1 : a = 0 := Nat.lt_one_iff.1 ha
    have h2 : b = 0 := Nat.lt_one_iff.1 hb
    rw [h1, h2]

theorem draw_meas (i : ℤ) (j : ℕ) : Measurable (fun p : LocalPair shellWindow × ℝ => draw i j p.1 p.2) := measurable_id

theorem ev_meas {Ψ : P568.Profile} (h : ∀ i, Measurable (Ψ i)) (i : ℤ) : MeasurableSet (ev Ψ i) :=
  measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd) (((h i).comp measurable_fst).min measurable_const)

theorem coin_not {p : ℝ≥0∞} (hp : p ≤ 1) : S10.phaseLaw {u | ¬ ENNReal.ofReal u < p} = 1 - p := by
  have hne : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hp
  have h1 : p.toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hp)
  have hm : MeasurableSet {u : ℝ | ¬ ENNReal.ofReal u < p} :=
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const).compl
  have e : {u : ℝ | ¬ ENNReal.ofReal u < p} ∩ Icc 0 1 = Icc p.toReal 1 := by
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc]
    constructor
    · rintro ⟨h, h0, h2⟩
      exact ⟨not_lt.1 fun h3 => h ((ENNReal.ofReal_lt_iff_lt_toReal h0 hne).2 h3), h2⟩
    · rintro ⟨h, h2⟩
      have h0 : 0 ≤ u := ENNReal.toReal_nonneg.trans h
      exact ⟨fun h3 => absurd ((ENNReal.ofReal_lt_iff_lt_toReal h0 hne).1 h3) (not_lt.2 h), h0, h2⟩
  rw [S10.phaseLaw, Measure.restrict_apply hm, e, Real.volume_Icc, ENNReal.ofReal_sub _ ENNReal.toReal_nonneg,
    ENNReal.ofReal_one, ENNReal.ofReal_toReal hne]

theorem failure_eq (Ψ : P568.Profile) (i : ℤ) : (test Ψ).prototypeFailure 5 i = referenceFailure Ψ i := by
  unfold ShellTests.prototypeFailure referenceFailure
  refine lintegral_congr fun f => ?_
  have h : S10.phaseLaw {u | draw i 0 f u ∉ ev Ψ i} = 1 - min (Ψ i f) 1 := coin_not (p := min (Ψ i f) 1) (min_le_right _ _)
  change ∑ j ∈ Finset.range 1, _ = _
  rw [Finset.sum_range_one]
  change (if (0 : ℕ) = 0 then (1 : ℝ≥0∞) else 0) * S10.phaseLaw {u | draw i 0 f u ∉ ev Ψ i} = _
  rw [ite_eq_left rfl, one_mul, h]
  rcases le_total (Ψ i f) 1 with h1 | h1
  · rw [min_eq_left h1]
  · rw [min_eq_right h1, tsub_self, tsub_eq_zero_of_le h1]

/-- Success of the test is the bit of the coin. -/
theorem success_iff (Ψ : P568.Profile) (ω : ShellSample) (c : GridCode) : (test Ψ).success wideGeometry ω c ↔
    ENNReal.ofReal (ω.2 c 0) < min (Ψ (actualShell c).label (zoom c (gaugeField ω.1, ω.1.2))) 1 := by
  have e : labelHeight wideGeometry.displacement (gridShell wideGeometry c).label = (actualShell c).label * Real.log 2 := by
    change ((c.2.2.2 : ℤ) : ℝ) * Real.log 2 + 0 = _; rw [add_zero]; rfl
  unfold ShellTests.success
  simp only [e]
  constructor
  · intro h; exact h 0 Nat.one_pos
  · intro h j hj
    have : j = 0 := Nat.lt_one_iff.1 hj
    subst this; exact h

/-! ### The band -/

theorem band : points shellWindow = {z : ℂ | wideGeometry.inner < ‖z‖ ∧ ‖z‖ < wideGeometry.outer} := by
  change {z : ℂ | shellGeometry.inner - shellGeometry.clearance < ‖z‖ ∧ ‖z‖ < shellGeometry.enlargement} = _
  have : shellGeometry.inner - shellGeometry.clearance = wideGeometry.inner := by norm_num [shellGeometry, wideGeometry]
  rw [this]; rfl

theorem band_closure : closure (points shellWindow) ⊆ Metric.closedBall 0 4 :=
  closure_minimal (fun y hy => by rw [band] at hy; exact mem_closedBall_zero_iff.2 hy.2.le) Metric.isClosed_closedBall

theorem band_compact : IsCompact (closure (points shellWindow)) :=
  (isCompact_closedBall (0 : ℂ) 4).of_isClosed_subset isClosed_closure band_closure

theorem band_nonempty : (points shellWindow).Nonempty := by
  refine ⟨1, ?_⟩
  rw [band]; change wideGeometry.inner < ‖(1 : ℂ)‖ ∧ ‖(1 : ℂ)‖ < wideGeometry.outer
  norm_num [wideGeometry]

/-! ### The constants -/

abbrev Fx (α Rl : ℝ) := P348.Fix wideGeometry shellWindow cat draw 5 α Rl

theorem fix0 {α : ℝ} (hα : 0 < α) : Nonempty (Fx α 0) :=
  P348.exists_fix wideGeometry_valid (band_closure.trans (Metric.closedBall_subset_ball (by norm_num))) band band_compact hα le_rfl
    cat_meas draw_meas (ae_of_all _ cat_valid)

/-- **Only the big disk depends on the radius of the compact.** -/
theorem enlarge {α : ℝ} (F : Fx α 0) {Rl : ℝ} (h : 0 ≤ Rl) :
    ∃ F' : Fx α Rl, F'.k0 = F.k0 ∧ F'.L = F.L ∧ F'.q = F.q ∧ F'.q₀ = F.q₀ := by
  have hμ := F.mesh.1
  have hϱ := F.e.hϱ
  have hκ := F.e.hκ
  obtain ⟨M₀, hM₀, H₀⟩ := P348.exists_patch (R := 4 * Rl + 12 * wideGeometry.gridMesh + F.e.ϱ + 1) (r := F.e.ϱ) (κ := F.e.κ) (s := 1)
    (by linarith) (by linarith) F.e.hκϱ one_pos
  exact ⟨{ F with
    Rb := 4 * Rl + 12 * wideGeometry.gridMesh + F.e.ϱ + 1
    hRl := h
    hRb := le_rfl
    M₀ := M₀
    hM₀ := hM₀
    pat := fun z hz => H₀ z fun y hy => by
      have h17 : dist y z < 1 * F.e.ϱ := hy
      rw [dist_eq_norm, one_mul] at h17
      have h18 : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa using norm_add_le (y - z) z
      exact P348.mem_Dk.2 (by linarith) }, rfl, rfl, rfl, rfl⟩

end CriticalFK.P1452
