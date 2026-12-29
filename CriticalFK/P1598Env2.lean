import CriticalFK.P1598Powers

/-! P1598: the mass of a class against the envelope. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

variable {c : FiniteChartCode} {x y : PalmSample} {K P : ℝ} {m : MosaicMarks} {k : RawChartKey c} {s : List (ℕ × ℕ)} {κ : Skeleton}

/-- The powers of T and P. -/
theorem powers {T P : ℝ} (hT : 1 ≤ T) (hP : 1 ≤ P) {J M cm rm sw ch br fi : ℕ} (h1 : sw ≤ cm + J) (h2 : ch + br ≤ 1 + J + rm)
    (h3 : fi = 2 * sw + ch + br + M) : P⁻¹ * P⁻¹ ^ M * (T⁻¹ * P⁻¹) ^ J ≤
      (T ^ cm * P ^ rm) * (T ^ (-(sw : ℤ)) * P ^ (2 * (sw : ℤ) - fi)) := by
  have hT0 : T ≠ 0 := by positivity
  have hP0 : P ≠ 0 := by positivity
  have e1 : P⁻¹ * P⁻¹ ^ M * (T⁻¹ * P⁻¹) ^ J = T ^ (-(J:ℤ)) * P ^ (-(1 + M + J : ℤ)) := by
    rw [mul_pow, zpow_neg, zpow_neg, zpow_natCast, show (1 + M + J : ℤ) = ((1 + M + J : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_add, pow_add, pow_one, inv_pow, inv_pow, inv_pow, mul_inv, mul_inv]
    ring
  have e2 : (T ^ cm * P ^ rm) * (T ^ (-(sw : ℤ)) * P ^ (2 * (sw : ℤ) - fi)) =
      T ^ ((cm:ℤ) - sw) * P ^ ((rm:ℤ) + (2 * sw - fi)) := by
    rw [zpow_add₀ hP0, zpow_natCast, sub_eq_add_neg (cm:ℤ), zpow_add₀ hT0, zpow_natCast]; ring
  rw [e1, e2]
  have h4 : T ^ (-(J:ℤ)) ≤ T ^ ((cm:ℤ) - sw) := zpow_le_zpow_right₀ hT (by omega)
  have h5 : P ^ (-(1 + M + J : ℤ)) ≤ P ^ ((rm:ℤ) + (2 * sw - fi)) := zpow_le_zpow_right₀ hP (by omega)
  gcongr

/-- The constant of the envelope. -/
def cst (c : FiniteChartCode) (K C C₃ D D' : ℝ) : ℝ :=
  K * K ^ c.key.marks.length * (C ^ 2 * C₃ ^ (rq c).length) ^ cn c * (max 1 (2 * D)) ^ (rq c).length * D' ^ (cn c * cn c) *
    (25/18) ^ ((rq c).length + cn c * cn c) * Real.sqrt K ^ freeChunks c

theorem scalar_le (G : Good c K P m x) (hK : 1 ≤ K) (hP : 1 < P) {C C₃ D D' : ℝ} (hC : 0 < C) (hC₃ : 1 ≤ C₃) (hD : 0 < D) (hD' : 1 ≤ D') :
    (K * P⁻¹) * (K / P) ^ c.key.marks.length * (C ^ 2 * C₃ ^ (rq c).length) ^ cn c *
      (2 * (D * ((F05.peelingTime P)⁻¹ * P⁻¹))) ^ nJ c x P m * D' ^ (cn c * cn c) * (25/18) ^ ((rq c).length + cn c * cn c) *
      (Real.sqrt K / Real.sqrt P) ^ freeChunks c ≤ cst c K C C₃ D D' * (markUnit c P * envScale c P) := by
  have hT := one_le_peelingTime hP
  have hPp : 0 < P := by linarith
  have hTp : 0 < F05.peelingTime P := by linarith
  have hsP : 0 < Real.sqrt P := Real.sqrt_pos.2 hPp
  have h1 := powers (M := c.key.marks.length) hT hP.le (sweeps_le G) (slices_le G) (firsts_eq c)
  have h2 : (2 * D) ^ nJ c x P m ≤ (max 1 (2 * D)) ^ (rq c).length :=
    (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans (pow_le_pow_right₀ (le_max_left _ _) nJ_le)
  have hC₃0 : 0 < C₃ := by linarith
  have hD0 : 0 < D' := by linarith
  have hK0 : 0 < K := by linarith
  set T := F05.peelingTime P
  set J := nJ c x P m
  set M := c.key.marks.length
  set F := freeChunks c
  set X := (C ^ 2 * C₃ ^ (rq c).length) ^ cn c * D' ^ (cn c * cn c) * (25/18) ^ ((rq c).length + cn c * cn c)
  have hX : 0 ≤ X := by positivity
  calc _ = (K * K ^ M * X * Real.sqrt K ^ F * (Real.sqrt P ^ F)⁻¹) * ((2 * D) ^ J * (P⁻¹ * P⁻¹ ^ M * (T⁻¹ * P⁻¹) ^ J)) := by
        simp only [X, div_eq_mul_inv, mul_pow, inv_pow]; ring
    _ ≤ (K * K ^ M * X * Real.sqrt K ^ F * (Real.sqrt P ^ F)⁻¹) * ((max 1 (2 * D)) ^ (rq c).length *
        ((T ^ clockMarks c * P ^ ringMarks c) * (T ^ (-(c.key.schema.sweeps : ℤ)) * P ^ (2 * (c.key.schema.sweeps : ℤ) - c.firsts)))) := by
        gcongr
    _ = _ := by
        unfold cst markUnit envScale
        rw [zpow_neg (Real.sqrt P), zpow_natCast]
        simp only [X]; ring

theorem total_eq (G : Good c K P m x) : totalSteps (chartCode c x P m) = ∑ i : Fin (cn c), stopStep c x P m (ad c i) := by
  rw [totalSteps_eq, List.sum_toFinset _ (callers_nodup c), ← List.sum_ofFn,
    ← List.ofFn_getElem_eq_map (callers c) (seenSteps c x P m)]
  congr 2
  funext i
  exact G.seen_eq _

/-- **One class against the envelope.** -/
theorem class_env (hc : c.Separable) (ht : P1118.TerminalsOnce c) {h : ℕ → ℝ} {C C₃ : ℝ} (hK : 1 ≤ K) {D₀ D₁ P₀ : ℝ} (hD : 0 < D₀) (hP₀ : 1 < P₀)
    (hJ : ∀ P ≥ P₀, ∀ j : ℕ, P / K ≤ j → j ≤ K * P → S03.cStar⁻¹ ^ 2 * S03.f j ≤ D₀ * ((F05.peelingTime P)⁻¹ * P⁻¹))
    (hD₁ : 1 ≤ D₁)
    (hE : ∀ s : ℕ, ∑' z : Item, (if Fit s z then mark z * pt z.2 * ENNReal.ofReal (h (nx s z) / h s) else 0) ≤ ENNReal.ofReal D₁)
    (hP : P ≥ P₀) (hKP : K ≤ P) (H : Pot h C C₃ K P) (hx : x ∈ Cls c K P m k s κ) :
    ∑' o : ((fun y => chartCode c y P m) '' Cls c K P m k s κ), chartMass P o ≤
      ENNReal.ofReal (cst c K C C₃ D₀ D₁) * ENNReal.ofReal (18/25) ^ (totalSteps (chartCode c x P m) - keySteps c k) *
        (ENNReal.ofReal (markUnit c P) * envelope c P k) := by
  have G := hx.1
  have hP1 : 1 < P := lt_of_lt_of_le hP₀ hP
  have hPp : 0 < P := by linarith
  have hTp : 0 < F05.peelingTime P := peelingTime_pos hP1
  refine (class_sum hK hD hP₀ hJ hE hP hKP H hx).trans ?_
  rw [Finset.prod_mul_distrib, prod_requests]
  set B := ((Pl c x P m).filter fun p => ¬ Swp c x P m p ∧ ¬ Jmp c x P m p ∧ ¬ Ent c x p).card with hB
  set g := totalSteps (chartCode c x P m) - keySteps c k with hg
  have h1 := prod_steps G (D := D₀) hD₁
  have hcv : ∏ j, cv c x K P m j = (∏ j, chunkVal c x P m j) * ENNReal.ofReal (Real.sqrt K / Real.sqrt P) ^ freeChunks c := by
    unfold cv freeChunks
    rw [Finset.prod_mul_distrib, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hw := env_words hc ht G.real
  rw [hx.2.1] at hw
  have hB2 : ENNReal.ofReal (18/25) ^ B ≤ ENNReal.ofReal ((25/18) ^ ((rq c).length + cn c * cn c)) * ENNReal.ofReal (18/25) ^ g := by
    have h2 := count_steps G
    rw [← total_eq G, hx.2.1] at h2
    have h3 : g ≤ ((rq c).length + cn c * cn c) + B := by
      have := nJ_le (c := c) (x := x) (P := P) (m := m)
      omega
    rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h4 : ((18:ℝ)/25) ^ (((rq c).length + cn c * cn c) + B) ≤ (18/25) ^ g := pow_le_pow_of_le_one (by norm_num) (by norm_num) h3
    calc ((18:ℝ)/25) ^ B = (25/18) ^ ((rq c).length + cn c * cn c) * (18/25) ^ (((rq c).length + cn c * cn c) + B) := by
          rw [pow_add (18/25 : ℝ), ← mul_assoc, ← mul_pow]; norm_num
      _ ≤ _ := by gcongr
  set A₁ := ENNReal.ofReal (K * P⁻¹)
  set A₂ := ENNReal.ofReal (K / P) ^ c.key.marks.length with hA₂
  set A₃ := ENNReal.ofReal (C ^ 2 * C₃ ^ (rq c).length) ^ cn c with hA₃
  set A₄ := jumpB D₀ P ^ nJ c x P m with hA₄
  set A₅ := ENNReal.ofReal D₁ ^ (cn c * cn c) with hA₅
  set A₆ := ENNReal.ofReal ((25/18) ^ ((rq c).length + cn c * cn c))
  set A₇ := ENNReal.ofReal (Real.sqrt K / Real.sqrt P) ^ freeChunks c with hA₇
  have hC := H.hC
  have hC₃ : 0 < C₃ := lt_of_lt_of_le one_pos H.hC₃
  have hscal : A₁ * A₂ * A₃ * A₄ * A₅ * A₆ * A₇ ≤ ENNReal.ofReal (cst c K C C₃ D₀ D₁) * (ENNReal.ofReal (markUnit c P) * ENNReal.ofReal (envScale c P)) := by
    have hm : 0 ≤ markUnit c P := by unfold markUnit; positivity
    have hcst : 0 ≤ cst c K C C₃ D₀ D₁ := by unfold cst; positivity
    rw [← ENNReal.ofReal_mul hm, ← ENNReal.ofReal_mul hcst, hA₂, hA₃, hA₄, hA₅, hA₇, jumpB, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (scalar_le G hK hP1 hC H.hC₃ hD hD₁)
  have hsp := slices_split (c := c) (cv c x K P m)
  calc _ ≤ A₁ * A₂ * A₃ * ((∏ j ∈ ringCentral c, cv c x K P m j) * (((∏ i ∈ Finset.range c.key.schema.sweeps, sweepVal c x P m i) *
        (A₄ * ∏ j ∈ Finset.univ.filter (fun j => (cR c j).isJump = true), cv c x K P m j) * A₅ * (A₆ * ENNReal.ofReal (18/25) ^ g)) *
        ∏ q ∈ Finset.range (rq c).length, termVal c x P m q)) := by
        gcongr
        exact h1.trans (by gcongr)
    _ = (A₁ * A₂ * A₃ * A₄ * A₅ * A₆ * A₇) * ENNReal.ofReal (18/25) ^ g * ((∏ i ∈ Finset.range c.key.schema.sweeps, sweepVal c x P m i) *
        (∏ j, chunkVal c x P m j) * ∏ q ∈ Finset.range (rq c).length, termVal c x P m q) := by
        have : (∏ j ∈ ringCentral c, cv c x K P m j) * (∏ j ∈ Finset.univ.filter (fun j => (cR c j).isJump = true), cv c x K P m j) =
          (∏ j, chunkVal c x P m j) * A₇ := hsp.trans hcv
        calc _ = A₁ * A₂ * A₃ * A₄ * A₅ * A₆ * ENNReal.ofReal (18/25) ^ g * (∏ i ∈ Finset.range c.key.schema.sweeps, sweepVal c x P m i) *
              ((∏ j ∈ ringCentral c, cv c x K P m j) * (∏ j ∈ Finset.univ.filter (fun j => (cR c j).isJump = true), cv c x K P m j)) *
              ∏ q ∈ Finset.range (rq c).length, termVal c x P m q := by ring
          _ = _ := by rw [this]; ring
    _ ≤ (ENNReal.ofReal (cst c K C C₃ D₀ D₁) * (ENNReal.ofReal (markUnit c P) * ENNReal.ofReal (envScale c P))) * ENNReal.ofReal (18/25) ^ g *
        ((∏ b, blockWords (k.1 b)) * nuisanceWords k.2) := by rw [← hw]; gcongr
    _ = _ := by unfold envelope; ring

end CriticalFK.P1598
