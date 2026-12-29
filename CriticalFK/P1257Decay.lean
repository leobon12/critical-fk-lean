import CriticalFK.P1257Trunk

/-! P1257: `diameter of a trunk in band k ≤ K scale exp(-k/16)` (p. 178), with `K` chosen
after the first level `M` and before the perimeter unit, the disk and the sample. -/
noncomputable section
open Set Filter
open scoped Topology
namespace CriticalFK.P1257
open S19

/-- The first level at which the bad-time bound is used in band `k`. -/
def firstLevel (M k : ℕ) : ℕ := max M ⌈(k:ℝ)/64⌉₊

theorem firstLevel_le (M k : ℕ) : (firstLevel M k : ℝ) ≤ M + k/64 + 1 := by
  have h := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (k:ℝ)/64 by positivity)
  have hk : (0:ℝ) ≤ (k:ℝ)/64 := by positivity
  have hM : (0:ℝ) ≤ M := Nat.cast_nonneg M
  unfold firstLevel
  rw [Nat.cast_max]
  exact max_le (by linarith) (by linarith)

/-- Every tested level satisfies `k ≤ 64 N`. -/
theorem band_le_level {M k N : ℕ} (h : firstLevel M k ≤ N) : (k:ℝ) ≤ 64 * N := by
  have h1 : (k:ℝ)/64 ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans h)
  linarith

/-- Bands with room for the first level. -/
theorem decay_large (e : Exponents) {scale : ℝ} (hr : 1/4 < e.rho) (hr1 : e.rho < 1)
    (hs : 0 ≤ scale) (M k : ℕ) :
    2 * Real.exp (firstLevel M k) * proposedBound e scale k (firstLevel M k) ≤
      2 * Real.exp (M+1) * scale * Real.exp (-(k:ℝ)/16) := by
  have h := firstLevel_le M k
  have h0 : (0:ℝ) ≤ firstLevel M k := Nat.cast_nonneg _
  have hk : (0:ℝ) ≤ k := Nat.cast_nonneg k
  have hM : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have h1 : (1-e.rho) * (firstLevel M k : ℝ) ≤ (3/4) * (M + k/64 + 1) :=
    mul_le_mul (by linarith) h h0 (by norm_num)
  have h2 : (1/4) * (k:ℝ) ≤ e.rho * k := mul_le_mul_of_nonneg_right hr.le hk
  have hx : Real.exp (firstLevel M k) * Real.exp (-e.rho * (k + firstLevel M k)) ≤
      Real.exp (M+1) * Real.exp (-(k:ℝ)/16) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  unfold proposedBound
  calc _ = 2 * scale * (Real.exp (firstLevel M k) * Real.exp (-e.rho * (k + firstLevel M k))) := by
        ring
    _ ≤ 2 * scale * (Real.exp (M+1) * Real.exp (-(k:ℝ)/16)) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by ring

/-- Bands which are too small for the first level: the trivial cost suffices. -/
theorem decay_small {Cb D c₀ σ l t L scale : ℝ} {M k : ℕ} {δ : ℝ} (hCb : 0 ≤ Cb) (hD : 0 ≤ D)
    (hc : 0 < c₀) (hσ : 1/4 < σ) (hδ : δ < 3/32) (hl : 0 ≤ l) (hkl : (k:ℝ) ≤ l)
    (ht : t ≤ Cb * Real.exp (l - k)) (hL0 : 0 ≤ L) (hL : L ≤ D * l)
    (hs : c₀ * Real.exp (σ * l) ≤ scale)
    (hlast : (1 - δ/2) * l < k + firstLevel M k) :
    (1 + t) * L ≤
      16 * D * (1 + Cb) * Real.exp (M+1) / c₀ * scale * Real.exp (-(k:ℝ)/16) := by
  have h := firstLevel_le M k
  have hM : (0:ℝ) ≤ M := Nat.cast_nonneg M
  have hdl : δ * l ≤ (3/32) * l := mul_le_mul_of_nonneg_right hδ.le hl
  have hlk : l - k ≤ l/16 + (M+1) := by linarith
  have h16 : l ≤ 16 * Real.exp (l/16) := by linarith [Real.add_one_le_exp (l/16)]
  have hone : 1 ≤ Real.exp (l/16 + (M+1)) := Real.one_le_exp (by positivity)
  have h1 : 1 + t ≤ (1 + Cb) * Real.exp (l/16 + (M+1)) := by
    have := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlk) hCb
    linarith
  have h2 : L ≤ D * (16 * Real.exp (l/16)) := hL.trans (mul_le_mul_of_nonneg_left h16 hD)
  have hσl : (1/4) * l ≤ σ * l := mul_le_mul_of_nonneg_right hσ.le hl
  have h3 : Real.exp (l/16) * Real.exp (l/16) ≤ Real.exp (σ*l) * Real.exp (-(k:ℝ)/16) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have h4 : Real.exp (σ*l) ≤ scale / c₀ := by rwa [le_div_iff₀ hc, mul_comm]
  calc (1 + t) * L ≤ (1 + Cb) * Real.exp (l/16 + (M+1)) * (D * (16 * Real.exp (l/16))) :=
        mul_le_mul h1 h2 hL0 (by positivity)
    _ = 16 * D * (1+Cb) * Real.exp (M+1) * (Real.exp (l/16) * Real.exp (l/16)) := by
        rw [Real.exp_add]; ring
    _ ≤ 16 * D * (1+Cb) * Real.exp (M+1) * (Real.exp (σ*l) * Real.exp (-(k:ℝ)/16)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ 16 * D * (1+Cb) * Real.exp (M+1) * (scale / c₀ * Real.exp (-(k:ℝ)/16)) := by gcongr
    _ = _ := by ring

/-- Whole-trunk decay for an arbitrary segment geometry. -/
theorem trunk_decay (e : Exponents) (ξ : ℝ) (he : e.Admissible ξ) (C : ℝ) (hC : 0 < C)
    (J : ℕ) (c₀ D : ℝ) (hc : 0 < c₀) (hD : 0 < D) :
    ∃ M₀ : ℕ, ∃ P₀ > (1:ℝ), ∀ M ≥ M₀, ∃ K > 0, ∀ P ≥ P₀, ∀ scale L : ℝ,
      c₀ * P ^ e.sigma ≤ scale → 0 ≤ L → L ≤ D * Real.log P →
      ∀ p k : ℕ, InPerimeterBand P k p → ∀ g : SegmentGeometry ST1.Sphere ℕ,
        Joins g L → 0 ≤ g.lifetime → g.lifetime ≤ F14.segmentBudget p →
        (∀ N, firstLevel M k ≤ N → (k + N : ℝ) ≤ (1 - e.delta) * Real.log P →
          Recurrence e C J scale L k N (joiningModulus g (F14.segmentBudget p))) →
        ∀ u ∈ Icc 0 g.lifetime, ∀ v ∈ Icc 0 g.lifetime,
          g.distance (g.blue u) (g.blue v) ≤ K * scale * Real.exp (-(k:ℝ)/16) := by
  obtain ⟨ht, htr, hrs, hss, hσ, hd, hdu, ha, hab, hb⟩ := id he
  have hσ1 : e.sigma < 1 := hσ.trans_le (min_le_right _ _)
  have hδ := lt_of_lt_of_le hdu (min_le_right _ _)
  obtain ⟨M₀, P₀, hP₀, hmod⟩ := modulus_bound e ξ he C hC J c₀ D hc hD
  obtain ⟨Cb, hCb, hbud⟩ := P389.budget_linear
  refine ⟨M₀, P₀, hP₀, fun M hM => ⟨2 * Real.exp (M+1) + 16 * D * (1 + Cb) * Real.exp (M+1) / c₀,
    by positivity, ?_⟩⟩
  intro P hP scale L hs hL hLD p k hp g hg hl0 hl hrec u hu v hv
  have hP1 : 1 < P := lt_of_lt_of_le hP₀ hP
  have hP0 : 0 < P := by linarith
  have hlog : 0 < Real.log P := Real.log_pos hP1
  have hscale : 0 < scale := lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hP0 _)) hs
  have hT : (0:ℝ) ≤ F14.segmentBudget p := Nat.cast_nonneg _
  have hx := (Real.exp_pos (-(k:ℝ)/16)).le
  have hA : 0 ≤ 2 * Real.exp (M+1) * scale * Real.exp (-(k:ℝ)/16) := by positivity
  have hB : 0 ≤ 16 * D * (1 + Cb) * Real.exp (M+1) / c₀ * scale * Real.exp (-(k:ℝ)/16) := by
    positivity
  rw [add_mul, add_mul]
  rcases le_or_gt (k + firstLevel M k : ℝ) ((1 - e.delta/2) * Real.log P) with h | h
  · have hω := hmod P hP scale L hs hL hLD p k (firstLevel M k) hp (hM.trans (le_max_left _ _))
      _ (modulus_trivial hg hL hl0 hT) hrec _ le_rfl h
    have hQ : 0 ≤ proposedBound e scale k (firstLevel M k) := by unfold proposedBound; positivity
    have h1 := whole_trunk hg hL hT hl _ hω hQ u hu v hv
    linarith [decay_large e (by linarith) (by linarith) hscale.le M k]
  · have hexp : P * Real.exp (-(k:ℝ)) = Real.exp (Real.log P - k) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hP0]
    have hp1 : (1:ℝ) ≤ p := by exact_mod_cast hp.1
    have hkl : (k:ℝ) ≤ Real.log P := by
      have := hp1.trans (hp.2.2.trans hexp.le)
      have := Real.one_le_exp_iff.mp this
      linarith
    have hT' : (F14.segmentBudget p : ℝ) ≤ Cb * Real.exp (Real.log P - k) :=
      (hbud p hp.1).trans (mul_le_mul_of_nonneg_left (hp.2.2.trans hexp.le) hCb.le)
    have hs' : c₀ * Real.exp (e.sigma * Real.log P) ≤ scale := by
      rwa [Real.rpow_def_of_pos hP0, mul_comm (Real.log P)] at hs
    have h1 := decay_small (M := M) (k := k) hCb.le hD.le hc
      (show 1/4 < e.sigma by linarith) (show e.delta < 3/32 by linarith) hlog.le hkl hT' hL hLD
      hs' h
    have huv : |u - v| ≤ F14.segmentBudget p :=
      abs_le.mpr ⟨by linarith [hu.1, hv.2], by linarith [hu.2, hv.1]⟩
    have h2 := (join_trivial hg hL u hu v hv).trans
      (mul_le_mul_of_nonneg_right (by linarith : 1 + |u-v| ≤ 1 + F14.segmentBudget p) hL)
    linarith

#print axioms trunk_decay
end CriticalFK.P1257
