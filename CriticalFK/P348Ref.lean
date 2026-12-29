import CriticalFK.P348Prob

/-! P348: the conclusion for the two fields of the big disk, with a rate which does not depend on the labels and the tests. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348.Fix
open MoT.S03S2 S10 S15
variable {g : ShellGeometry} {U : Window} {V : Type*} [MeasurableSpace V] {cat : S14.AtomCatalogue (LocalPair U) ℕ}
  {draw : ℤ → ℕ → LocalPair U → ℝ → V} {R α Rl : ℝ} (F : Fix g U cat draw R α Rl)

/-- **Some residue class has many labels.** -/
theorem class_many {N q : ℕ} (hq : 0 < q) {G : Finset ℤ} (hG : GoodLabels α N G) :
    ∃ r < q, α * N / q ≤ (((Finset.range (N / q + 1)).filter fun l => ((N + r + q * l : ℕ) : ℤ) ∈ G).card : ℝ) := by
  by_contra h
  push Not at h
  let A : ℕ → Finset ℕ := fun r => (Finset.range (N / q + 1)).filter fun l => ((N + r + q * l : ℕ) : ℤ) ∈ G
  have h1 : G ⊆ (Finset.range q).biUnion fun r => (A r).image fun l => ((N + r + q * l : ℕ) : ℤ) := by
    intro i hi
    obtain ⟨h2, h3⟩ := hG.1 i hi
    obtain ⟨t, rfl⟩ : ∃ t : ℕ, i = ((N + t : ℕ) : ℤ) := ⟨(i - N).toNat, by push_cast; omega⟩
    have ht : t ≤ N := by push_cast at h3; omega
    have e : N + t % q + q * (t / q) = N + t := by rw [add_assoc, Nat.mod_add_div]
    refine Finset.mem_biUnion.2 ⟨t % q, Finset.mem_range.2 (Nat.mod_lt _ hq), Finset.mem_image.2 ⟨t / q, Finset.mem_filter.2 ⟨?_, ?_⟩, ?_⟩⟩
    · exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right ht))
    · rw [e]; exact hi
    · rw [e]
  have h4 : (G.card : ℝ) ≤ ∑ r ∈ Finset.range q, ((A r).card : ℝ) := by
    have := (Finset.card_le_card h1).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun r _ => Finset.card_image_le))
    exact_mod_cast this
  have hne : (Finset.range q).Nonempty := ⟨0, Finset.mem_range.2 hq⟩
  have h5 : ∑ r ∈ Finset.range q, ((A r).card : ℝ) < ∑ _r ∈ Finset.range q, α * N / q :=
    Finset.sum_lt_sum_of_nonempty hne fun r hr => h r (Finset.mem_range.1 hr)
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hq'.ne'] at h5
  linarith [hG.2]

/-- The unit of all exponents. -/
abbrev yy (N : ℕ) : ℝ := N * Real.log 2

/-- The last generation. -/
def JJ (N : ℕ) : ℕ := 2 ^ (16 * N)

theorem JJ_eq (N : ℕ) : (JJ N : ℝ) = Real.exp (16 * yy N) := by
  unfold JJ yy
  rw [show 16 * (N * Real.log 2) = ((16 * N : ℕ) : ℝ) * Real.log 2 by push_cast; ring, Real.exp_nat_mul, Real.exp_log (by norm_num)]
  push_cast; ring

theorem log2_half : 1 / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]

/-- The constant of the bad events of the cells. -/
def Ce : ℝ≥0∞ := F.M₀ (3 * 100) ^ 2 + (1 + Cl.cc F.M' ((2 + 0) * 8)) * F.M₀ (3 * (2 + 100 + (2 + 0) * 8)) ^ 2 +
  (1 + Cl.cc F.M' ((2 + 60) * 8)) * F.M₀ (3 * (2 + 0 + (2 + 60) * 8)) ^ 2 +
  ENNReal.ofReal (Real.exp (F.κc * F.w + 1) * (4 + (F.P 0 0).E + F.c)) * F.M₀ (3 * (3 + F.θ)) ^ 2

theorem Ce_fin : F.Ce ≠ ⊤ := by
  have h := F.hM₀
  have h1 := h (3 * 100); have h2 := h (3 * (2 + 100 + (2 + 0) * 8)); have h3 := h (3 * (2 + 0 + (2 + 60) * 8)); have h4 := h (3 * (3 + F.θ))
  unfold Ce Cl.cc; finiteness

theorem exp_part {x y : ℝ} {K : ℝ≥0∞} (h : x ≤ y) : ENNReal.ofReal (Real.exp x) * K ≤ ENNReal.ofReal (Real.exp y) * K :=
  mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)) le_rfl

theorem etaF_le (hα : 0 < α) {N r : ℕ} (h1 : yy N / 2 ≤ (F.P N r).u0) (h2 : (F.P N r).u0 ≤ 3 * yy N) :
    F.etaF N r (3 * yy N) (α / (2 * F.q) * N) 60 100 ≤ ENNReal.ofReal (Real.exp (-(36 * yy N))) * F.Ce := by
  have hlog := log2_half
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hy : 0 ≤ yy N := by positivity
  have hq : (0 : ℝ) < F.q := by exact_mod_cast F.hq
  have hok := (F.good 0 0).1.ok
  have hE := hok.E1; have hc := hok.c
  unfold etaF Ce
  rw [mul_add (ENNReal.ofReal _), mul_add (ENNReal.ofReal _), mul_add (ENNReal.ofReal _)]
  refine add_le_add (add_le_add (add_le_add (exp_part (by linarith)) (exp_part (by linarith))) (exp_part (by linarith))) ?_
  rw [← mul_assoc (ENNReal.ofReal (Real.exp (-(36 * yy N)))), ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) le_rfl
  have e1 : (F.P N r).κ * (F.P N r).w * (α / (2 * F.q) * N - 1) = 50 * yy N - F.κc * F.w := by
    change F.κc * (F.q * Real.log 2) * _ = 50 * (N * Real.log 2) - F.κc * (F.q * Real.log 2)
    rw [F.hκc]; field_simp; ring
  have e2 : ((F.P N r).n : ℝ) ≤ 2 * yy N + 1 := by
    have h3 : (F.P N r).n ≤ N + 1 := Nat.succ_le_succ (Nat.div_le_self _ _)
    have h4 : ((F.P N r).n : ℝ) ≤ N + 1 := by exact_mod_cast h3
    have h5 : (N : ℝ) ≤ 2 * yy N := by unfold yy; nlinarith
    linarith
  have e3 : (F.P N r).E = (F.P 0 0).E := rfl
  have e4 : (F.P N r).c = F.c := rfl
  rw [e1, e3, e4]
  have hE' : 1 ≤ (F.P 0 0).E := hE
  have hc' : 1 ≤ F.c := hc
  have h6 : 4 + (F.P 0 0).E + F.c + (F.P N r).u0 ≤ (4 + (F.P 0 0).E + F.c) * Real.exp (3 * yy N) := by
    have h7 := Real.add_one_le_exp (3 * yy N)
    calc _ ≤ (4 + (F.P 0 0).E + F.c) * (3 * yy N + 1) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h7 (by linarith)
  calc _ ≤ Real.exp (3 * (3 * yy N) - (50 * yy N - F.κc * F.w - (F.P N r).n)) * ((4 + (F.P 0 0).E + F.c) * Real.exp (3 * yy N)) :=
        mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
    _ = Real.exp (3 * (3 * yy N) - (50 * yy N - F.κc * F.w - (F.P N r).n) + 3 * yy N) * (4 + (F.P 0 0).E + F.c) := by rw [Real.exp_add]; ring
    _ ≤ Real.exp (-(36 * yy N) + (F.κc * F.w + 1)) * (4 + (F.P 0 0).E + F.c) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by linarith)) (by linarith)
    _ = _ := by rw [Real.exp_add]; ring

/-- The constant of the final bound. -/
def Cf : ℝ≥0∞ := ENNReal.ofReal (F.Cg * √2 * Real.exp (2 * F.C1)) +
  ENNReal.ofReal (8 * F.Cg * Real.exp (F.C1 / 2 - g.displacement + F.w / 4)) + 6 * (ENNReal.ofReal F.Cg * F.Ce)

theorem Cf_fin : F.Cf ≠ ⊤ := by have := F.Ce_fin; unfold Cf; finiteness

theorem low_num {N : ℕ} (hN : 0 < N) (hC : F.C1 ≤ N) : omLaw F.Rb (F.low (JJ N) (3 * yy N)) ≤
    ENNReal.ofReal (Real.exp (-(yy N / 4))) * ENNReal.ofReal (F.Cg * √2 * Real.exp (2 * F.C1)) := by
  have hlog := log2_half
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hy : 0 ≤ yy N := by positivity
  have hNy : (N : ℝ) ≤ 2 * yy N := by unfold yy; nlinarith
  have hT := F.T1
  have hJ1 := Real.add_one_le_exp (16 * yy N)
  rw [← JJ_eq] at hJ1
  have hJT : (JJ N : ℝ) ≤ Real.log F.M * JJ N := le_mul_of_one_le_left (Nat.cast_nonneg _) hT
  have hCg : 0 ≤ F.Cg := sq_nonneg _
  refine (F.low_le (by positivity) (by unfold JJ; positivity) (by linarith) (by linarith)).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Real.exp (8 * yy N) ≤ √(Real.log F.M * JJ N) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (8 * yy N) = 16 * yy N by push_cast; ring, ← JJ_eq]; exact hJT
  have h2 : √2 / √(Real.log F.M * JJ N) ≤ √2 * Real.exp (-(8 * yy N)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.exp_pos _) h1
  calc _ ≤ F.Cg * (√2 * Real.exp (-(8 * yy N)) * Real.exp (5 / 2 * (3 * yy N) + 2 * F.C1)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le) hCg
    _ = F.Cg * √2 * (Real.exp (-(8 * yy N)) * Real.exp (5 / 2 * (3 * yy N) + 2 * F.C1)) := by ring
    _ ≤ F.Cg * √2 * (Real.exp (-(yy N / 4)) * Real.exp (2 * F.C1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCg (Real.sqrt_nonneg _))
        rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    _ = _ := by ring

theorem high_num (N : ℕ) : omLaw F.Rb (F.high (Real.exp (-(Real.log 2 / 9) * N)) (labelHeight g.displacement N - F.w / 4)) ≤
    ENNReal.ofReal (Real.exp (-(yy N / 4))) * ENNReal.ofReal (8 * F.Cg * Real.exp (F.C1 / 2 - g.displacement + F.w / 4)) := by
  have hlog := log2_half
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNy : (N : ℝ) ≤ 2 * yy N := by unfold yy; nlinarith
  have hCg : 0 ≤ F.Cg := sq_nonneg _
  refine (F.high_le (by linarith [Real.log_two_lt_d9])).trans ?_
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (N : ℝ) ≤ 8 * Real.exp (yy N / 4) := by have := Real.add_one_le_exp (yy N / 4); linarith
  have e1 : F.C1 / 2 + 9 / 2 * (Real.log 2 / 9 * N) - (labelHeight g.displacement N - F.w / 4) =
      -(yy N / 2) + (F.C1 / 2 - g.displacement + F.w / 4) := by unfold labelHeight yy; push_cast; ring
  rw [e1]
  calc _ ≤ 8 * Real.exp (yy N / 4) * (F.Cg * Real.exp (-(yy N / 2) + (F.C1 / 2 - g.displacement + F.w / 4))) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg hCg (Real.exp_pos _).le)
    _ = 8 * F.Cg * (Real.exp (yy N / 4) * Real.exp (-(yy N / 2) + (F.C1 / 2 - g.displacement + F.w / 4))) := by ring
    _ = 8 * F.Cg * (Real.exp (-(yy N / 4)) * Real.exp (F.C1 / 2 - g.displacement + F.w / 4)) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ = _ := by ring

/-- **The conclusion in the big disk**, with a rate. -/
theorem ref (hα : 0 < α) (hm : g.gridMesh ≤ g.inner - g.clearance) : ∃ N₁ : ℕ, ∀ N ≥ N₁, ∀ (E : ℤ → Set V), (∀ i, MeasurableSet (E i)) →
    ∀ G : Finset ℤ, GoodLabels α N G → (∀ i ∈ G, (ShellTests.mk cat draw E).prototypeFailure R i ≤ ENNReal.ofReal F.q₀) →
    ∀ S : Set ℂ, (∀ x ∈ S, ‖x‖ ≤ Rl) →
    omLaw F.Rb {s | ¬ Cover g S (α / (2 * F.q)) (Real.log 2 / 9) (F.w / 4) (mult g.enlargement g.gridMesh F.L) N G (qO s) (sucO ⟨cat, draw, E⟩ g s)
      (F.selO (JJ N) (Real.exp (-(Real.log 2 / 9) * N)) G E s)} ≤ ENNReal.ofReal (Real.exp (-(yy N / 4))) * F.Cf := by
  have hlog := log2_half
  have hq : (0 : ℝ) < F.q := by exact_mod_cast F.hq
  refine ⟨⌈F.C1⌉₊ + F.q + ⌈2 * |g.displacement| / Real.log 2⌉₊ + 1, fun N hN E hE G hG hGE S hS => ?_⟩
  have hN1 : ((⌈F.C1⌉₊ : ℝ) + F.q + ⌈2 * |g.displacement| / Real.log 2⌉₊ + 1) ≤ N := by exact_mod_cast hN
  have c1 := Nat.le_ceil F.C1; have c2 := Nat.le_ceil (2 * |g.displacement| / Real.log 2)
  have hC10 : 0 ≤ F.C1 := le_max_right _ _
  have hd0 : 0 ≤ 2 * |g.displacement| / Real.log 2 := by positivity
  have hd : 2 * |g.displacement| + F.q * Real.log 2 ≤ yy N := by
    have h1 : 2 * |g.displacement| / Real.log 2 + F.q ≤ N := by linarith
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ Real.log 2)
    rw [add_mul, div_mul_cancel₀ _ (by linarith)] at h2; exact h2
  have hd1 := le_abs_self g.displacement; have hd2 := neg_abs_le g.displacement
  have hqw : 0 ≤ F.q * Real.log 2 := by positivity
  obtain ⟨r, hr, hcard⟩ := class_many F.hq hG
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hrq : (r : ℝ) * Real.log 2 ≤ F.q * Real.log 2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hr.le) (by linarith)
  have hrl : 0 ≤ (r : ℝ) * Real.log 2 := by positivity
  have hu : (F.P N r).u0 = yy N + r * Real.log 2 + g.displacement := by
    change labelHeight _ _ = _; unfold labelHeight yy; push_cast; ring
  have hy0 : 0 ≤ yy N := by linarith [abs_nonneg g.displacement]
  have hu1 : yy N / 2 ≤ (F.P N r).u0 := by rw [hu]; linarith
  have hu2 : (F.P N r).u0 ≤ 3 * yy N := by rw [hu]; linarith
  have hb : (F.P N r).u (F.P N r).n - (F.P N r).w ≤ 3 * yy N := by
    have h1 : (F.P N r).u (F.P N r).n - (F.P N r).w = (F.P N r).u0 + F.q * Real.log 2 * (N / F.q : ℕ) := by
      change (F.P N r).u0 + F.q * Real.log 2 * ((N / F.q + 1 : ℕ) : ℝ) - F.q * Real.log 2 = _
      push_cast; ring
    have h2 : (F.q : ℝ) * (N / F.q : ℕ) ≤ N := by exact_mod_cast Nat.mul_div_le N F.q
    have h3 : F.q * Real.log 2 * (N / F.q : ℕ) ≤ yy N := by
      calc _ = (F.q * (N / F.q : ℕ) : ℝ) * Real.log 2 := by ring
        _ ≤ N * Real.log 2 := mul_le_mul_of_nonneg_right h2 (by linarith)
    rw [h1, hu]; linarith
  have hcard' : 2 * (α / (2 * F.q) * N) ≤ (((Finset.range (F.P N r).n).filter fun l => ((N + r + F.q * l : ℕ) : ℤ) ∈ G).card : ℝ) := by
    refine le_trans (le_of_eq ?_) hcard; field_simp
  refine (measure_mono (F.not_cover hE hGE hm hS (J := JJ N) (by positivity) hb hu2 hcard')).trans ?_
  refine (measure_union_le _ _).trans ?_
  unfold Cf
  rw [mul_add, mul_add]
  refine add_le_add ((measure_union_le _ _).trans (add_le_add (F.low_num (by omega) (by linarith)) (F.high_num N))) ?_
  refine (F.sum_cells hE hGE (by linarith) (A := 60) (S := 100) (by norm_num) (by norm_num) (JJ N)).trans ?_
  have h4 : (((JJ N + 1) * (JJ N + 2) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(36 * yy N))) ≤ 6 * ENNReal.ofReal (Real.exp (-(yy N / 4))) := by
    have hJ1 : (1 : ℝ) ≤ JJ N := by rw [JJ_eq]; exact Real.one_le_exp (by positivity)
    rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by simp, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 : (((JJ N + 1) * (JJ N + 2) : ℕ) : ℝ) ≤ 6 * Real.exp (32 * yy N) := by
      have h6 : Real.exp (32 * yy N) = (JJ N : ℝ) * JJ N := by rw [JJ_eq, ← Real.exp_add]; congr 1; ring
      rw [h6]; push_cast; nlinarith
    calc _ ≤ 6 * Real.exp (32 * yy N) * Real.exp (-(36 * yy N)) := mul_le_mul_of_nonneg_right h5 (Real.exp_pos _).le
      _ = 6 * Real.exp (32 * yy N + -(36 * yy N)) := by rw [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (by norm_num)
  calc _ ≤ (((JJ N + 1) * (JJ N + 2) : ℕ) : ℝ≥0∞) * (ENNReal.ofReal F.Cg * (ENNReal.ofReal (Real.exp (-(36 * yy N))) * F.Ce)) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl (F.etaF_le hα hu1 hu2))
    _ = (((JJ N + 1) * (JJ N + 2) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(36 * yy N))) * (ENNReal.ofReal F.Cg * F.Ce) := by ring
    _ ≤ 6 * ENNReal.ofReal (Real.exp (-(yy N / 4))) * (ENNReal.ofReal F.Cg * F.Ce) := mul_le_mul' h4 le_rfl
    _ = _ := by ring

end CriticalFK.P348.Fix
