import CriticalFK.P543Square
import CriticalFK.P543Passage
import CriticalFK.P543Borel
import CriticalFK.P541Code
import CriticalFK.P329

/-! P543: the reading of p. 147, "finite extremal length in the units b of a passage at every small scale".
It is a germ reading at the origin; a directional germ at z gives it after the affine gauge which turns the direction
to the real axis and z to the origin; and it cannot hold in two perpendicular directions at one point. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P543
open CriticalFK.S15 CriticalFK.I01

variable {M : Type}

/-- The germ event: at every small scale the upper profile of the chosen test is finite. -/
def Small (unit : ℕ → ℝ) (s : GermSample M) : Prop :=
  ∀ᶠ m in atTop, (P541.germArray unit s).upperProfile (P541.code m 0) < ∞

theorem measurableSet_eventually {α : Type*} (𝓜 : MeasurableSpace α) {F : ℕ → α → ℝ≥0∞} (N : ℕ)
    (h : ∀ m, N ≤ m → MeasurableSet[𝓜] {s | F m s < ∞}) : MeasurableSet[𝓜] {s | ∀ᶠ m in atTop, F m s < ∞} := by
  have e : {s | ∀ᶠ m in atTop, F m s < ∞} = ⋃ n : ℕ, ⋂ m : ℕ, {s | F (max n N + m) s < ∞} := by
    ext s
    simp only [mem_ofPred_eq, eventually_atTop, mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨n, hn⟩; exact ⟨n, fun m => hn _ (by omega)⟩
    · rintro ⟨n, hn⟩
      exact ⟨max n N, fun m hm => by have := hn (m - max n N); rwa [Nat.add_sub_cancel' hm] at this⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun m => h _ (by omega)

theorem measurableSet_small [MeasurableSpace M] {unit : ℕ → ℝ} (hu : ∀ j, 0 < unit j) :
    MeasurableSet {s : GermSample M | Small unit s} :=
  measurableSet_eventually _ 0 fun _ _ => measurableSet_lt
    (Measurable.iSup fun k => Measurable.limsup fun j => measurable_value hu j _ k) measurable_const

theorem localSet_small [MeasurableSpace M] (μ : Measure (GermSample M)) (unit : ℕ → ℝ) (n : ℕ) :
    MeasurableSet[(P541.germDataOf μ unit).localProfileSigma 0 n] {s : GermSample M | Small unit s} := by
  obtain ⟨N, hN⟩ := exists_nat_gt (3 * ((n : ℝ) + 1))
  refine measurableSet_eventually _ N fun m hm => ?_
  have hsup : (P541.germDataOf μ unit).support (2 * P541.code m 0 + 1) ⊆ points (germWindow 0 n) := by
    have e : (P541.germDataOf μ unit).support (2 * P541.code m 0 + 1) = testSupport (P541.code m 0) := by
      change testSupport ((2 * P541.code m 0 + 1) / 2) = _
      congr 1; omega
    rw [e]
    refine (P541.isCode_code m 0).1.trans ?_
    refine Metric.closedBall_subset_ball ?_
    have h1 : (N : ℝ) ≤ m := Nat.cast_le.2 hm
    rw [Nat.cast_zero, zero_add, div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hprof : ∀ s, (P541.germArray unit s).upperProfile (P541.code m 0) =
      (P541.germDataOf μ unit).profile s (2 * P541.code m 0 + 1) := fun s => by
    change _ = if (2 * P541.code m 0 + 1) % 2 = 0 then _ else
      (P541.germArray unit s).upperProfile ((2 * P541.code m 0 + 1) / 2)
    rw [ite_eq_right (by omega)]
    congr 1; omega
  simp only [hprof]
  have h1 : Measurable[(P541.germDataOf μ unit).localProfileSigma 0 n]
      (fun s (q : {q // (P541.germDataOf μ unit).support q ⊆ points (germWindow 0 n)}) =>
        (P541.germDataOf μ unit).profile s q.val) := comap_measurable _
  exact ((measurable_pi_apply (⟨_, hsup⟩ : {q // (P541.germDataOf μ unit).support q ⊆ points (germWindow 0 n)})).comp
    h1) measurableSet_Iio

variable {Ω : Type} [MeasurableSpace Ω]

/-- The upper profile of the actual charts after a gauge. -/
def upper (x : RawSurfaceData Ω) (unit : ℕ → ℝ) (ω : Ω) (g : AffineGauge) (q : ℕ) : ℝ≥0∞ :=
  ⨆ k, limsup (fun j => extremalLength (X := ST2.Sphere) roundArea
    (P703.testFamily ((P541.gaugeHomeo g).trans (primaryCoordinate x.primary ω j)) q k) / ENNReal.ofReal (unit j)) atTop

theorem small_iff (x : RawSurfaceData Ω) {unit : ℕ → ℝ} (hu : ∀ j, 0 < unit j) (ω : Ω) {g : AffineGauge} (hg : g.1 ≠ 0)
    {s : GermSample M} (hs : ∀ j p, s.2.1 j p = primaryCoordinate x.primary ω j p) :
    Small unit (regauge g s) ↔ ∀ᶠ m in atTop, upper x unit ω g (P541.code m 0) < ∞ := by
  have h : ∀ q, (P541.germArray unit (regauge g s)).upperProfile q = upper x unit ω g q := fun q => by
    unfold S12.VariationalArray.upperProfile upper
    refine iSup_congr fun k => congrArg (fun F => limsup F atTop) (funext fun j => ?_)
    rw [value_div hu]
    congr 1
    refine chartEL_testFamily q k _ fun p => ?_
    rw [regauge, ite_eq_right hg]
    change s.2.1 j (affineInverse g p) = _
    rw [hs, P541.affineInverse_eq]; rfl
  simp only [Small, h]

/-- **A directional germ gives the reading** in the coordinate which turns its direction to the real axis. -/
theorem upper_of_directional (x : RawSurfaceData Ω) (unit : ℕ → ℝ) (ω : Ω) (z : ℂ) (θ : ℝ)
    (h : DirectionalGerm (rawDirectionalCost x unit 32 ω) z θ) :
    ∀ᶠ m in atTop, upper x unit ω (recentering (Complex.exp (-θ * Complex.I)) z) (P541.code m 0) < ∞ := by
  obtain ⟨k₀, hk₀⟩ := h
  refine eventually_atTop.2 ⟨2 ^ k₀, fun m hm => ?_⟩
  set k := Nat.log 2 (m + 1)
  have hk : k₀ ≤ k := Nat.le_log_of_pow_le (by norm_num) (by omega)
  refine lt_of_le_of_lt ?_ (hk₀ k hk)
  have h1 : (2 : ℝ) ^ k ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)
  have h2 : (m : ℝ) + 1 < 2 * (2 : ℝ) ^ k := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (m + 1)
    rw [pow_succ, mul_comm] at this
    exact_mod_cast this
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hr : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hs1 : 1 / ((m : ℝ) + 1) ≤ (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [zpow_neg, zpow_natCast, ← one_div]
    exact one_div_le_one_div_of_le hp h1
  have hs2 : (2 : ℝ) ^ (-(k : ℤ)) ≤ 2 * (1 / ((m : ℝ) + 1)) := by
    rw [zpow_neg, zpow_natCast, ← one_div, mul_one_div, div_le_div_iff₀ hp (by positivity)]
    linarith
  have ha : Complex.exp (-θ * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hinv : (Complex.exp (-θ * Complex.I))⁻¹ = Complex.exp (θ * Complex.I) := by
    rw [← Complex.exp_neg]; congr 1; ring
  refine iSup_le fun k' => limsup_le_limsup (Eventually.of_forall fun j => ENNReal.div_le_div_right ?_ _)
  refine ((P541.isCode_code m 0).2.1 k' _).trans ?_
  rw [Nat.cast_zero, zero_add, imageEL_gauge _ ha z two_pos, hinv]
  exact rectangle_le_directional x ω j θ z hr hs1 hs2

/-- Finite reading: the square in this direction has extremal length O(b). -/
theorem square_bound (x : RawSurfaceData Ω) {unit : ℕ → ℝ} (hu : ∀ j, 0 < unit j) (ω : Ω) (z : ℂ) {a : ℂ} (ha : a ≠ 0)
    {m : ℕ} (h : upper x unit ω (recentering a z) (P541.code m 0) < ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop, S16.imageEL (primaryCoordinate x.primary ω j)
      (S16.rectangleFamily z (1 / ((m : ℝ) + 1) * (3 / 2)) 1 a⁻¹) ≤ ENNReal.ofReal (C * unit j) := by
  obtain ⟨k, hk⟩ := (P541.isCode_code m 0).2.2
  have h1 := (le_iSup (fun k => limsup (fun j => extremalLength (X := ST2.Sphere) roundArea
    (P703.testFamily ((P541.gaugeHomeo (recentering a z)).trans (primaryCoordinate x.primary ω j)) (P541.code m 0) k) /
      ENNReal.ofReal (unit j)) atTop) k).trans_lt h
  obtain ⟨c, hc1, hc2⟩ := exists_between h1
  refine ⟨c.toReal, ENNReal.toReal_nonneg, (eventually_lt_of_limsup_lt hc1).mono fun j hj => ?_⟩
  have hb := ENNReal.ofReal_pos.2 (hu j)
  have h2 := (ENNReal.div_le_iff hb.ne' ENNReal.ofReal_ne_top).1 hj.le
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hc2.ne]
  refine le_trans (le_of_eq ?_) ((hk _).trans h2)
  rw [Nat.cast_zero, zero_add, zero_add, div_one, imageEL_gauge _ ha z one_pos]

/-- **Two perpendicular readings at one point contradict reciprocity.** -/
theorem not_both (x : RawSurfaceData Ω) {unit : ℕ → ℝ} (hu : ∀ j, 0 < unit j) (h0 : Tendsto unit atTop (𝓝 0)) (ω : Ω)
    (z : ℂ) (h1 : ∀ᶠ m in atTop, upper x unit ω (recentering 1 z) (P541.code m 0) < ∞)
    (h2 : ∀ᶠ m in atTop, upper x unit ω (recentering (-Complex.I) z) (P541.code m 0) < ∞) : False := by
  obtain ⟨m, hm1, hm2⟩ := (h1.and h2).exists
  obtain ⟨C₁, hC₁, e1⟩ := square_bound x hu ω z one_ne_zero hm1
  obtain ⟨C₂, hC₂, e2⟩ := square_bound x hu ω z (neg_ne_zero.2 Complex.I_ne_zero) hm2
  rw [inv_one] at e1
  rw [inv_neg, Complex.inv_I, neg_neg] at e2
  exact P329.U8_5_transverse_product_of unit _ _ C₁ C₂ hC₁ hC₂ h0
    (Eventually.of_forall fun j => square_product (primaryCoordinate x.primary ω j) z (by positivity)) (e1.and e2)

end CriticalFK.P543

#print axioms CriticalFK.P543.localSet_small
#print axioms CriticalFK.P543.not_both
