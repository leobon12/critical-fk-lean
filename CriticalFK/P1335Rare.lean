import CriticalFK.P1335Mean
import CriticalFK.P1335Pick
import CriticalFK.P1361

/-! P1335: an integer relation between the discrepancies of distinct long loops has a probability which tends to zero. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1335
open I01

/-- The fronts which are used. -/
def Fronts (δ P R v : ℝ) (h K : ℕ) : Set Reading :=
  {ρ | δ * P ≤ ρ.1.2 ∧ (ρ.1.2 : ℝ) ≤ P / δ ∧ above ρ ≤ h ∧ (frontVol ρ : ℝ) ≤ 2 * R * unit P ∧ (cand δ P (v * unit P) h ρ).card ≤ K}

def wide (δ P : ℝ) : Finset ℕ := Finset.range (⌊2 * P / δ⌋₊ + 1)
def window (δ P : ℝ) : Finset ℕ := (Finset.range (⌊P / δ⌋₊ + 1)).filter fun l => δ * P ≤ (l : ℕ)

/-- A fixed good set behind: a bounded number of loops. -/
theorem good_count (H : OrderFact) {δ R v v₀ R₁ : ℝ} (h K : ℕ) (hδ : 0 < δ) (hv : 0 < v₀) (hR : 0 < R) :
    ∀ᶠ P : ℝ in atTop, ∀ x, loops (Fronts δ P R v h K) (fun _ => wide δ P) {j | v₀ * unit P ≤ j ∧ (j : ℝ) ≤ R₁ * unit P} x ≤
      ENNReal.ofReal ((h + 1) * (2 * R + |R₁| + 1) / v₀) := by
  filter_upwards [unit_large (3 / δ)] with P ⟨hP, hu, hl⟩ x
  set S := Finset.univ.filter fun L => L ≠ center x ∧ nearRead x L ∈ Fronts δ P R v h K ∧ far x L ∈ wide δ P ∧
    (vol x L : ℤ) ∈ {j : ℤ | v₀ * unit P ≤ j ∧ (j : ℝ) ≤ R₁ * unit P} with hS
  refine (show loops _ _ _ x = ((S.card : ℕ) : ℝ≥0∞) by unfold loops; rw [hS]; congr!).trans_le ?_
  rcases S.eq_empty_or_nonempty with h0 | ⟨L, hL⟩
  · rw [h0]; simp
  obtain ⟨-, -, ⟨-, h2, h3, h4, -⟩, h5, h6, h7⟩ := Finset.mem_filter.1 hL
  have hN : 2 * ((x.1 : ℝ) + 1) ≤ (2 * R + |R₁| + 1) * unit P := by
    have e1 := total H L
    rw [← frontVol_read, ← near_far] at e1
    have e2 : (frontVol (nearRead x L) : ℝ) + (near x L + far x L) + vol x L = 2 * ((x.1 : ℝ) + 1) := by exact_mod_cast e1
    have e3 : (far x L : ℝ) ≤ 2 * P / δ :=
      (Nat.le_floor_iff (by positivity)).1 (Nat.lt_succ_iff.1 (Finset.mem_range.1 h5))
    have e4 : (near x L : ℝ) ≤ P / δ := h2
    have e5 : (vol x L : ℝ) ≤ R₁ * unit P := by exact_mod_cast h7
    have e6 : R₁ * unit P ≤ |R₁| * unit P := mul_le_mul_of_nonneg_right (le_abs_self _) hu.le
    have e7 : 3 / δ * P = P / δ + 2 * P / δ := by ring
    nlinarith
  have h8 := many H S (V := v₀ * unit P) (mul_pos hv hu) (fun A hA => by
      have := (Finset.mem_filter.1 hA).2.2.1.2.2.1
      rwa [above_read H] at this) (fun A hA => by exact_mod_cast (Finset.mem_filter.1 hA).2.2.2.2.1) hN
  have h9 : ((h:ℝ) + 1) * ((2 * R + |R₁| + 1) * unit P) / (v₀ * unit P) = (h + 1) * (2 * R + |R₁| + 1) / v₀ := by
    field_simp
  rw [h9] at h8
  rw [← ENNReal.ofReal_natCast]
  exact ENNReal.ofReal_le_ofReal h8

theorem mass_le (k l : ℕ) (V : Set ℤ) : farMass k l V ≤ ringWeight k l := by
  have := P484.volume_limit.1 l
  have h : IsProbabilityMeasure (S03.volumeLaw l) := by
    unfold S03.volumeLaw
    exact (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).2 inferInstance
  calc farMass k l V ≤ ringWeight k l * 1 := by unfold farMass; gcongr; exact prob_le_one
    _ = _ := mul_one _

variable {r : ℕ} {γ : Fin r → ℤ} {κ : ℤ}

/-- The four ways in which a relation can hold. -/
theorem split (H : OrderFact) (hr : 0 < r) (hγ : ∀ i, γ i ≠ 0) {δ R v P : ℝ} {h K : ℕ} (hR : 0 < R) (hv : 0 < v) (hu : 0 < unit P)
    (hK : 1 + h + (h + 1) * (2 * R) / v ≤ (K : ℝ)) :
    {x | Rel r γ κ δ P h x} ⊆ {x | ¬ P1177.Localized R P x} ∪ {x | (palmBlue x : ℤ) - palmRed x = κ / γ ⟨0, hr⟩} ∪
      {x | 1 ≤ loops (Fronts δ P R v h K) (fun _ => window δ P) {j | (j : ℝ) < v * unit P} x} ∪
      {x | 1 ≤ loops (Fronts δ P R v h K) (fun ρ => (picks γ κ δ P (v * unit P) h ρ).filter fun l => δ * P ≤ (l : ℕ) ∧ ((l : ℕ) : ℝ) ≤ P / δ) univ x} := by
  rintro x ⟨L, hi, hB, hs⟩
  by_cases hloc : P1177.Localized R P x
  swap
  · exact .inl (.inl (.inl hloc))
  have hN : 2 * ((x.1 : ℝ) + 1) ≤ 2 * R * unit P := by
    have h1 := hloc.1
    unfold P1177.areaCutoff at h1
    push_cast at h1
    unfold unit
    rw [mul_assoc, ← mul_div_assoc]; linarith
  have hfront : ∀ A : Loop x, Big δ P h x A → nearRead x A ∈ Fronts δ P R v h K ∧ δ * P ≤ far x A ∧ (far x A : ℝ) ≤ P / δ := by
    rintro A ⟨-, h1, h2, h3⟩
    have h4 : (δ * P ≤ near x A ∧ (near x A : ℝ) ≤ P / δ) ∧ δ * P ≤ far x A ∧ (far x A : ℝ) ≤ P / δ := by
      unfold near far; split_ifs
      · exact ⟨h1, h2⟩
      · exact ⟨h2, h1⟩
    refine ⟨⟨h4.1.1, h4.1.2, by rw [above_read H]; exact h3, ?_, ?_⟩, h4.2⟩
    · have e1 := total H A
      rw [← frontVol_read] at e1
      have e2 : (frontVol (nearRead x A) : ℝ) + size x A + vol x A = 2 * ((x.1 : ℝ) + 1) := by exact_mod_cast e1
      have : (0:ℝ) ≤ size x A := Nat.cast_nonneg _
      have : (0:ℝ) ≤ vol x A := Nat.cast_nonneg _
      linarith
    · have h5 := cand_card H (δ := δ) (P := P) (mul_pos hv hu) A h3 hN
      have h6 : ((h:ℝ) + 1) * (2 * R * unit P) / (v * unit P) = (h + 1) * (2 * R) / v := by field_simp
      rw [h6] at h5
      exact_mod_cast h5.trans hK
  by_cases hc : ∀ i, L i = center x
  · exact .inl (.inl (.inr (all_center hr hγ hi hs hc)))
  push Not at hc
  by_cases hvol : ∀ i, L i = center x ∨ v * unit P ≤ vol x (L i)
  · obtain ⟨i, h1, h2⟩ := pick H hγ hi hB hs hvol hc
    obtain ⟨h3, h4⟩ := hfront _ h1
    exact .inr (one_le_loops ⟨h1.1, h3, Finset.mem_filter.2 ⟨h2, h4⟩, mem_univ _⟩)
  · push Not at hvol
    obtain ⟨i, h1, h2⟩ := hvol
    obtain ⟨h3, h4⟩ := hfront _ ((hB i).resolve_left h1)
    refine .inl (.inr (one_le_loops ⟨h1, h3, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor h4.2)), h4.1⟩, ?_⟩))
    change (((vol x (L i) : ℕ) : ℤ) : ℝ) < _
    exact_mod_cast h2

/-- **No relation between long loops.** -/
theorem rare (H2 : OrderFact) (H4 : NearFact) (H5 : SwapFact) (H6 : KernelFact) (H7 : CentralFact) (hr : 0 < r) (hγ : ∀ i, γ i ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (h : ℕ) : Tendsto (fun P : ℝ => pairLaw P {x | Rel r γ κ δ P h x}) atTop (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨e', he0, he1⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  set e : ℝ := e' / 4 with he
  have hepos : 0 < e := by have : (0:ℝ) < e' := by exact_mod_cast he0
                           positivity
  have hsum : ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e ≤ ε := by
    rw [← ENNReal.ofReal_add hepos.le hepos.le, ← ENNReal.ofReal_add (by positivity) hepos.le, ← ENNReal.ofReal_add (by positivity) hepos.le,
      show e + e + e + e = e' by rw [he]; ring, ENNReal.ofReal_coe_nnreal]
    exact he1.le
  have hE : (0 : ℝ≥0∞) < ENNReal.ofReal e := ENNReal.ofReal_pos.2 hepos
  obtain ⟨R, hR, hloc⟩ := P1361.Gap1_of _ hE
  obtain ⟨v₀, R₁, hv₀, hker⟩ := H6 δ hδ hδ1
  set M : ℝ := (h + 1) * (2 * R + |R₁| + 1) / v₀ with hM
  have hMpos : 0 < M := by positivity
  obtain ⟨v, hv, hk1⟩ := hker (e / M) (by positivity)
  set K : ℕ := ⌈1 + (h:ℝ) + (h + 1) * (2 * R) / v⌉₊ with hK
  set J : ℕ := r * K ^ r with hJ
  obtain ⟨_, _, hk2⟩ := hker (e / ((J + 1) * M)) (by positivity)
  filter_upwards [hloc, hk1, hk2, unit_large 0, good_count H2 (δ := δ) (R := R) (v := v) (v₀ := v₀) (R₁ := R₁) h K hδ hv₀ hR,
    (H7 (κ / γ ⟨0, hr⟩)).eventually_le_const hE] with P p1 p2 p3 ⟨p4, p5, _⟩ p6 p7
  have hprob := P659.pairLaw_probability P660.ring_law (show 0 < P by linarith)
  obtain ⟨A, hA⟩ := read_mean H4 H5 P
  have hgood : ∫⁻ x, loops (Fronts δ P R v h K) (fun _ => wide δ P) {j | v₀ * unit P ≤ j ∧ (j : ℝ) ≤ R₁ * unit P} x ∂pairLaw P ≤ ENNReal.ofReal M := by
    refine (lintegral_mono p6).trans ?_
    rw [lintegral_const, measure_univ, mul_one]
  have q1 : pairLaw P {x | 1 ≤ loops (Fronts δ P R v h K) (fun _ => window δ P) {j | (j : ℝ) < v * unit P} x} ≤ ENNReal.ofReal e := by
    refine (loops_prob _ _ _ fun x hx => hx).trans ((loops_le hA (ε := ENNReal.ofReal (e / M)) (G := fun _ => wide δ P)
      (W := {j | v₀ * unit P ≤ j ∧ (j : ℝ) ≤ R₁ * unit P}) fun ρ hρ => (p2 ρ.1.2 hρ.1 hρ.2.1).2).trans ?_)
    calc _ ≤ ENNReal.ofReal (e / M) * ENNReal.ofReal M := by gcongr
      _ = ENNReal.ofReal e := by rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hMpos.ne']
  have q2 : pairLaw P {x | 1 ≤ loops (Fronts δ P R v h K) (fun ρ => (picks γ κ δ P (v * unit P) h ρ).filter fun l => δ * P ≤ (l : ℕ) ∧ ((l : ℕ) : ℝ) ≤ P / δ) univ x} ≤
      ENNReal.ofReal e := by
    refine (loops_prob _ _ _ fun x hx => hx).trans ((loops_le hA (ε := J * ENNReal.ofReal (e / ((J + 1) * M))) (G := fun _ => wide δ P)
      (W := {j | v₀ * unit P ≤ j ∧ (j : ℝ) ≤ R₁ * unit P}) fun ρ hρ => ?_).trans ?_)
    · calc _ ≤ ∑ l ∈ (picks γ κ δ P (v * unit P) h ρ).filter (fun l => δ * P ≤ (l : ℕ) ∧ ((l : ℕ) : ℝ) ≤ P / δ), ENNReal.ofReal (e / ((J + 1) * M)) *
            ∑ l ∈ wide δ P, farMass ρ.1.2 l {j | v₀ * unit P ≤ j ∧ (j : ℝ) ≤ R₁ * unit P} := by
              refine Finset.sum_le_sum fun l hl => (mass_le _ _ _).trans ?_
              obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hl
              exact (p3 ρ.1.2 hρ.1 hρ.2.1).1 l h1 h2
        _ ≤ _ := by
              rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
              gcongr
              exact (Finset.card_filter_le _ _).trans (picks_card γ κ δ P _ h ρ hρ.2.2.2.2)
    · calc _ ≤ J * ENNReal.ofReal (e / ((J + 1) * M)) * ENNReal.ofReal M := by gcongr
        _ = ENNReal.ofReal (J * (e / ((J + 1) * M)) * M) := by
              rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
        _ ≤ ENNReal.ofReal e := by
              refine ENNReal.ofReal_le_ofReal ?_
              have : (J:ℝ) * (e / ((J + 1) * M)) * M = e * (J / (J + 1)) := by field_simp
              rw [this]
              exact mul_le_of_le_one_right hepos.le ((div_le_one (by positivity)).2 (by linarith))
  calc pairLaw P {x | Rel r γ κ δ P h x} ≤ _ := measure_mono (split H2 hr hγ hR hv p5 (Nat.le_ceil _))
    _ ≤ ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e + ENNReal.ofReal e := by
          refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add p1 p7)) q1)) q2)
    _ ≤ ε := hsum

end CriticalFK.P1335
