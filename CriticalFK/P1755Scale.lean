import CriticalFK.P1755Pair

/-! P1755: the exponents. For every address, an unbalanced ring is unlikely as the scale grows. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1755
open I01 S48 P1664 P1715

/-- Words with an unbalanced ring. -/
def Bad (A : ℝ) : Set (List F14.Step) := {w | ∃ a r, F14.Step.face a r ∈ w ∧ Off A r}

theorem rules_length (a : S12.Address) (B : ℕ) : (rulesOf a B).length ≤ a.length := by
  match a with
  | [] => simp [rulesOf]
  | 0 :: a => simp [rulesOf, down]
  | (i+1) :: a => simp [rulesOf, down]

/-- The chance that a ring of the caller at `a` is unbalanced. -/
theorem address_le {A : ℝ} (a : S12.Address) :
    {x : PalmSample | ∃ e ∈ mosaicTrace x a, ∃ s r, e.step = F14.Step.face s r ∧ Off A r} ⊆
      palmDeep (sideOf a) (rulesOf a) (Bad A) := by
  rintro x ⟨e, he, s, r, hs, hr⟩
  cases hc : mosaicCaller x a with
  | none => simp [mosaicTrace, hc] at he
  | some c =>
    have he' : e ∈ callerTrace x.2.1 c := by simpa [mosaicTrace, hc] using he
    have hW : callerSteps x.2.1 c ∈ Bad A := ⟨s, r, by rw [← hs]; exact List.mem_map_of_mem he', hr⟩
    obtain ⟨i, t, ht⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem he')
    refine ⟨i.child, ?_⟩
    rw [palmFound_eq hc]
    simp [spotAt, seen, hW, ht]

/-- The error of one generation. -/
def err (C δ P : ℝ) : ℝ := C * (3 * P ^ (-(δ / 4)) + 12 * (P ^ (15 / 4 : ℝ) * Real.exp (-(P ^ (1 / 4 : ℝ) / 12))))

theorem err_tendsto (C : ℝ) {δ : ℝ} (hδ : 0 < δ) : Tendsto (err C δ) atTop (𝓝 0) := by
  have h1 : Tendsto (fun P : ℝ => P ^ (-(δ / 4))) atTop (𝓝 0) := tendsto_rpow_neg_atTop (by positivity)
  have h2 : Tendsto (fun P : ℝ => P ^ (15 / 4 : ℝ) * Real.exp (-(P ^ (1 / 4 : ℝ) / 12))) atTop (𝓝 0) := by
    have h3 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 15 (1 / 12) (by norm_num)).comp
      (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num))
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with P hP
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul hP]
    congr 2
    · norm_num
    · ring
  have := ((h1.const_mul 3).add (h2.const_mul 12)).const_mul C
  simp only [mul_zero, add_zero] at this
  exact this

/-- One generation: perimeter `P^x`, rings up to `P^(x+δ)`. -/
theorem gen_bound {C δ x P : ℝ} (hC : 0 < C) (hδ : 0 < δ) (hx : 1 ≤ x) (hx2 : x + δ ≤ 5 / 4) (hP : 1 ≤ P) {p : ℝ}
    (hp : p ≤ P ^ x + 2) :
    C * p * ((P ^ (x + δ)) ^ (-(1 - δ / 2)) + (P ^ (x + δ) + 1) ^ 2 * Real.exp (-((P ^ (3 / 4 : ℝ)) ^ 2 / (12 * P ^ (x + δ))))) ≤
      err C δ P := by
  have hP0 : 0 < P := by linarith
  have hpow : ∀ {u v : ℝ}, u ≤ v → P ^ u ≤ P ^ v := fun h => Real.rpow_le_rpow_of_exponent_le hP h
  have hone : ∀ {u : ℝ}, 0 ≤ u → 1 ≤ P ^ u := fun h => Real.one_le_rpow hP h
  have h1 : p ≤ 3 * P ^ x := by have := hone (u := x) (by linarith); linarith
  have a1 : p * (P ^ (x + δ)) ^ (-(1 - δ / 2)) ≤ 3 * P ^ (-(δ / 4)) := by
    rw [← Real.rpow_mul hP0.le]
    calc _ ≤ 3 * P ^ x * P ^ ((x + δ) * -(1 - δ / 2)) := by gcongr
      _ = 3 * P ^ (x + (x + δ) * -(1 - δ / 2)) := by rw [mul_assoc, ← Real.rpow_add hP0]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow (by nlinarith)) (by norm_num)
  have a2 : p * ((P ^ (x + δ) + 1) ^ 2 * Real.exp (-((P ^ (3 / 4 : ℝ)) ^ 2 / (12 * P ^ (x + δ))))) ≤
      12 * (P ^ (15 / 4 : ℝ) * Real.exp (-(P ^ (1 / 4 : ℝ) / 12))) := by
    have b1 : p ≤ 3 * P ^ (5 / 4 : ℝ) := h1.trans (mul_le_mul_of_nonneg_left (hpow (by linarith)) (by norm_num))
    have b2 : P ^ (x + δ) + 1 ≤ 2 * P ^ (5 / 4 : ℝ) := by
      have := hpow hx2; have := hone (u := 5 / 4) (by norm_num); linarith
    have b3 : P ^ (1 / 4 : ℝ) / 12 ≤ (P ^ (3 / 4 : ℝ)) ^ 2 / (12 * P ^ (x + δ)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity), ← Real.rpow_natCast (P ^ (3 / 4 : ℝ)), ← Real.rpow_mul hP0.le]
      have b4 : P ^ (1 / 4 : ℝ) * P ^ (x + δ) ≤ P ^ (3 / 4 * ((2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_add hP0]; exact hpow (by push_cast; linarith)
      nlinarith
    calc _ ≤ 3 * P ^ (5 / 4 : ℝ) * ((2 * P ^ (5 / 4 : ℝ)) ^ 2 * Real.exp (-(P ^ (1 / 4 : ℝ) / 12))) := by gcongr
      _ = 12 * ((P ^ (5 / 4 : ℝ)) ^ 3 * Real.exp (-(P ^ (1 / 4 : ℝ) / 12))) := by ring
      _ = _ := by
        rw [← Real.rpow_natCast (P ^ (5 / 4 : ℝ)), ← Real.rpow_mul hP0.le]; norm_num
  have : C * p * ((P ^ (x + δ)) ^ (-(1 - δ / 2)) + (P ^ (x + δ) + 1) ^ 2 * Real.exp (-((P ^ (3 / 4 : ℝ)) ^ 2 / (12 * P ^ (x + δ))))) =
      C * (p * (P ^ (x + δ)) ^ (-(1 - δ / 2)) + p * ((P ^ (x + δ) + 1) ^ 2 * Real.exp (-((P ^ (3 / 4 : ℝ)) ^ 2 / (12 * P ^ (x + δ)))))) := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (add_le_add a1 a2) hC.le

/-- Below at most `d` rules, an unbalanced ring is unlikely. -/
theorem fan_small (d : ℕ) {δ : ℝ} (hδ : 0 < δ) (hd : (2 * d + 3) * δ ≤ 1 / 4) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ P : ℝ in atTop,
    ∀ fs : List Rule, fs.length ≤ d → ∀ k : ℕ, 0 < k → (k : ℝ) ≤ P ^ (1 + δ) →
      fanLaw k (deep none fs (Bad (P ^ (3 / 4 : ℝ)))) ≤ (d + 1 : ℕ) * ENNReal.ofReal (err C δ P) := by
  have hdδ : (0 : ℝ) ≤ d * δ := by positivity
  have hδ1 : δ ≤ 1 / 12 := by nlinarith
  obtain ⟨C, hC, hpoor⟩ := poor_le (s := 1 - δ / 2) (by linarith)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop 1, (tendsto_rpow_atTop hδ).eventually_ge_atTop 4,
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).eventually_ge_atTop 2] with P hP h4 h2 fs hfs k hk hkP
  have hP0 : 0 < P := by linarith
  have hpow : ∀ {u v : ℝ}, u ≤ v → P ^ u ≤ P ^ v := fun h => Real.rpow_le_rpow_of_exponent_le hP h
  set A := P ^ (3 / 4 : ℝ) with hAd
  have hA : 0 < A := by positivity
  let e : ℕ → ℝ := fun j => 1 + (2 * j + 1) * δ
  let K : ℕ → ℝ := fun j => P ^ e j
  let N : ℕ → ℝ := fun j => P ^ (e j + δ)
  have he1 : ∀ j, 1 ≤ e j := fun j => by have : (0 : ℝ) ≤ (2 * j + 1) * δ := by positivity
                                         simp only [e]; linarith
  have he2 : ∀ j ≤ d, e j + δ ≤ 5 / 4 := fun j hj => by
    have h1 : (j : ℝ) * δ ≤ d * δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hδ.le
    simp only [e]; nlinarith
  have hN1 : ∀ j, 1 ≤ N j := fun j => Real.one_le_rpow hP (by have := he1 j; linarith)
  have hAN : ∀ j, A ≤ 3 / 4 * N j := fun j => by
    have h1 : P ^ (1 / 4 : ℝ) * A = P := by rw [hAd, ← Real.rpow_add hP0]; norm_num
    have h3 : P ≤ N j := by simpa using hpow (u := 1) (v := e j + δ) (by have := he1 j; linarith)
    nlinarith
  have hstep : ∀ j, K j + 2 + N j + A ≤ K (j+1) := fun j => by
    have h1 : K (j+1) = P ^ δ * N j := by
      simp only [K, N]; rw [← Real.rpow_add hP0]; congr 1; simp only [e]; push_cast; ring
    have h3 : K j ≤ N j := hpow (by linarith)
    have h5 : 2 ≤ N j := by
      refine h2.trans (hpow ?_); have := he1 j; linarith
    have h6 := hAN j
    have h7 := hN1 j
    rw [h1]; nlinarith
  let Z : ℕ → Set P657.Word := fun j => {q | (q.1.perimeter : ℝ) ≤ K j + 2 ∧ q.2 ∈ Poor (1 - δ / 2) (N j) A q.1}
  have h := walk_small (W := Bad A) (Z := Z) (K := K) (η := ENNReal.ofReal (err C δ P)) (d := d) ?_ ?_ ?_ fs 0 (by omega) k hk
    (by simpa [K, e] using hkP) none (by simp [P1714.Weak])
  · exact h.trans (by gcongr)
  · intro j hj b
    by_cases hb : (b.perimeter : ℝ) ≤ K j + 2
    · refine (measure_mono fun s hs => hs.2).trans ((hpoor (N j) A (hN1 j) hA (hAN j) b).trans (ENNReal.ofReal_le_ofReal ?_))
      exact gen_bound hC hδ (he1 j) (he2 j hj) hP hb
    · exact (measure_mono_null (t := ∅) (fun s hs => hb hs.1) measure_empty).trans_le zero_le
  · rintro j hj b l hb hl ⟨a, r, h1, h3⟩
    exact (rich (by linarith) (by linarith) (by linarith [hN1 j]) hA.le (fun h => hl ⟨hb, h⟩)).1 a r h1 h3
  · intro j hj b l hb hl a ha
    have := (rich (by linarith) (by linarith) (by linarith [hN1 j]) hA.le (fun h => hl ⟨hb, h⟩)).2 a ha
    linarith [hstep j]

/-- **At a fixed address an unbalanced ring is unlikely.** -/
theorem address_small (a : S12.Address) : Tendsto (fun P : ℝ => pairLaw P
    {x : PalmSample | ∃ e ∈ mosaicTrace x a, ∃ s r, e.step = F14.Step.face s r ∧ Off (P ^ (3 / 4 : ℝ)) r}) atTop (𝓝 0) := by
  set d := a.length
  let δ : ℝ := 1 / (4 * (2 * d + 3))
  have hδ : 0 < δ := by positivity
  obtain ⟨C, hC, h1⟩ := fan_small d hδ (le_of_eq (by simp only [δ]; field_simp))
  obtain ⟨D, hD, h2⟩ := index_tail
  have hlim : Tendsto (fun P : ℝ => ENNReal.ofReal (D * Real.exp (-(P ^ (1 + δ) / (4 * P)))) +
      (d + 1 : ℕ) * ENNReal.ofReal (err C δ P)) atTop (𝓝 0) := by
    have t1 : Tendsto (fun P : ℝ => D * Real.exp (-(P ^ (1 + δ) / (4 * P)))) atTop (𝓝 0) := by
      have t2 : Tendsto (fun P : ℝ => D * Real.exp (-(P ^ δ / 4))) atTop (𝓝 (D * 0)) :=
        ((Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_rpow_atTop hδ).atTop_div_const (by norm_num : (0 : ℝ) < 4))).const_mul D)
      rw [mul_zero] at t2
      refine t2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with P hP
      rw [Real.rpow_add hP, Real.rpow_one]
      congr 3; field_simp
    have u1 := ENNReal.tendsto_ofReal t1
    have u2 := ENNReal.Tendsto.const_mul (a := ((d + 1 : ℕ) : ℝ≥0∞)) (ENNReal.tendsto_ofReal (err_tendsto C hδ))
      (Or.inr (ENNReal.natCast_ne_top _))
    simpa using u1.add u2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim (.of_forall fun _ => zero_le) ?_
  filter_upwards [h1, h2, eventually_gt_atTop 0] with P h1 h2 hP
  refine (measure_mono (address_le a)).trans
    ((pair_deep hP (sideOf a) (rulesOf a) _ (K := P ^ (1 + δ)) fun B k hk hkK => h1 _ (rules_length a B) k hk hkK).trans ?_)
  exact add_le_add (h2 _ _) le_rfl

end CriticalFK.P1755
#print axioms CriticalFK.P1755.address_small
