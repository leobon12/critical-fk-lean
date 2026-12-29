import CriticalFK.P450Bounds

/-!
# P450: the equation (E*) — `S42.Q10_power`, `S42.Q10_growth`, `S42.Q10_unique`, without hypotheses

Growth: with `L = liminf φ/√β`, `R = limsup φ/√β` one has `L R ≥ πC`; if `L < R`, monotonicity of `φ` keeps `φ/√x` away
from `L` on `[β, qβ]` when `φ/√β` is near `R`, and the equation gives `R < πC/L`. No translation limit is needed.
Uniqueness: if `D > 1` is the best constant with `φ ≤ D ψ`, `ψ ≤ D φ`, the equation gives `φ ≤ D ψ - (D-1) φ(0)`, better than `D`
on bounded sets; near `∞` the ratio tends to 1.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology

namespace CriticalFK.P450

theorem Q10_power_of : S42.Q10_power := by
  intro C hC β hβ
  have hs : 0 < √β := Real.sqrt_pos.2 hβ
  have hP : 0 < Real.pi * C := by positivity
  have hA : 0 < √(Real.pi * C) := Real.sqrt_pos.2 hP
  obtain ⟨i1, e1⟩ := kernel_both hβ
  have hf : (fun x : ℝ => 1 / ((x + β) * √(Real.pi * C * x))) =
      fun x : ℝ => 1 / √(Real.pi * C) * (1 / ((x + β) * √x)) := by
    funext x
    rw [Real.sqrt_mul hP.le, one_div_mul_one_div]
    congr 1
    ring
  simp only
  rw [hf]
  refine ⟨i1.const_mul _, ?_⟩
  rw [integral_const_mul, e1, mul_zero, Real.sqrt_zero, zero_add, Real.sqrt_mul hP.le]
  have h1 : √(Real.pi * C) * √(Real.pi * C) = Real.pi * C := Real.mul_self_sqrt hP.le
  have h2 : √β * √β = β := Real.mul_self_sqrt hβ.le
  field_simp
  rw [sq, sq, h1, h2]

theorem tendsto_div_sqrt (K : ℝ) : Tendsto (fun β : ℝ => K / √β) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop

variable {C : ℝ} {φ ψ : ℝ → ℝ}

theorem Sol.growth (h : Sol C φ) : Tendsto (fun β => φ β / √β) atTop (𝓝 √(Real.pi * C)) := by
  have hC := h.C0
  have hP : 0 < Real.pi * C := by positivity
  have ha := h.pos 0 le_rfl
  set r : ℝ → ℝ := fun β => φ β / √β with hr
  set s0 : ℝ := √(C / 2) with hs0
  have hs0p : 0 < s0 := Real.sqrt_pos.2 (by positivity)
  have hlo : ∀ᶠ β in atTop, s0 ≤ r β := by
    filter_upwards [eventually_gt_atTop 0] with β hβ
    exact (le_div_iff₀ (Real.sqrt_pos.2 hβ)).2 (h.sq_lower hβ)
  have hhi : ∀ᶠ β in atTop, r β ≤ φ 0 + Real.pi * C / s0 := by
    filter_upwards [eventually_ge_atTop 1] with β hβ
    have hβ0 : 0 < β := by linarith
    have hs1 : 1 ≤ √β := Real.one_le_sqrt.2 hβ
    have h1 := h.upper (B := 0) (m := s0) (q := 1) (d := 0) (β := β) le_rfl hs0p le_rfl le_rfl hβ0 hβ0.le
      (fun x hx => h.sq_lower hx) (fun x hx => absurd hx.2 (by linarith [hx.1]))
    refine (div_le_iff₀ (by linarith)).2 ?_
    simp only [mul_zero, zero_div, add_zero, sub_zero] at h1
    nlinarith
  have bA : IsBoundedUnder (· ≤ ·) atTop r := ⟨_, eventually_map.2 hhi⟩
  have bB : IsBoundedUnder (· ≥ ·) atTop r := ⟨_, eventually_map.2 hlo⟩
  set L := liminf r atTop with hL
  set R := limsup r atTop with hR
  have hsL : s0 ≤ L := le_liminf_of_le bA.isCoboundedUnder_ge hlo
  have hLR : L ≤ R := liminf_le_limsup bA bB
  have hL0 : 0 < L := hs0p.trans_le hsL
  have hR0 : 0 < R := hL0.trans_le hLR
  -- first inequality
  have h1 : Real.pi * C / L ≤ R := by
    by_contra hcon
    push Not at hcon
    obtain ⟨M, hM1, hM2⟩ := exists_between hcon
    have hM0 : 0 < M := hR0.trans hM1
    obtain ⟨B, hB⟩ := eventually_atTop.1 (eventually_lt_of_limsup_lt hM1 bA)
    obtain ⟨K, hK⟩ := h.lower (B := max B 0) (M := M) (le_max_right _ _) hM0 (fun x hx => by
      have hx0 : 0 < x := (le_max_right _ _).trans_lt hx
      exact ((div_lt_iff₀ (Real.sqrt_pos.2 hx0)).1 (hB x ((le_max_left _ _).trans hx.le))).le)
    have hLM : L < Real.pi * C / M := by
      rw [lt_div_iff₀ hM0]
      have := (lt_div_iff₀ hL0).1 hM2
      linarith
    obtain ⟨c, hc1, hc2⟩ := exists_between hLM
    have h2 : ∀ᶠ β in atTop, c ≤ r β := by
      filter_upwards [(tendsto_div_sqrt K).eventually_lt_const (sub_pos.2 hc2), eventually_gt_atTop 0] with β hβ1 hβ
      have hs : 0 < √β := Real.sqrt_pos.2 hβ
      refine (le_div_iff₀ hs).2 (le_trans ?_ (hK β hβ))
      have := (div_lt_iff₀ hs).1 hβ1
      linarith
    exact absurd (le_liminf_of_le bA.isCoboundedUnder_ge h2) (not_le.2 hc1)
  -- second inequality
  have h2 : R ≤ L := by
    by_contra hcon
    push Not at hcon
    obtain ⟨M0, hM1, hM2⟩ := exists_between hcon
    have hM0 : 0 < M0 := hL0.trans hM1
    obtain ⟨t, ht1, ht2⟩ := exists_between ((one_lt_div hL0).2 hM1)
    have ht0 : 0 < t := by linarith
    have htL : L * t < M0 := by have := (lt_div_iff₀ hL0).1 ht2; linarith
    have hq : 1 < t ^ 2 := by nlinarith
    set D : ℝ := 1 / (L * t) - 1 / M0 with hD
    have hD0 : 0 < D := sub_pos.2 (one_div_lt_one_div_of_lt (by positivity) htL)
    set g : ℝ := C * ((t ^ 2 - 1) / (t ^ 2 + 1) * D) with hg
    have hg0 : 0 < g := by
      have : 0 < t ^ 2 - 1 := by linarith
      positivity
    set m : ℝ := Real.pi * C / (Real.pi * C / L + g / 2) with hm
    have hm0 : 0 < m := by positivity
    have hmL : m < L := by
      rw [hm, div_lt_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ hL0.ne']
      nlinarith
    have hPm : Real.pi * C / m = Real.pi * C / L + g / 2 := by
      rw [hm, div_div_cancel₀ hP.ne']
    obtain ⟨B, hB⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hmL bB)
    set K : ℝ := φ 0 + C * max B 0 / φ 0 with hK
    set M' : ℝ := max M0 (R - g / 4) with hM'
    have hM'R : M' < R := max_lt hM2 (by linarith)
    have hf := frequently_lt_of_lt_limsup bB.isCoboundedUnder_le hM'R
    obtain ⟨β, hβ1, hβ2, hβ3, hβ4⟩ := (hf.and_eventually
      (((tendsto_div_sqrt K).eventually_lt_const (show (0 : ℝ) < g / 8 by linarith)).and
        ((eventually_gt_atTop 0).and (eventually_ge_atTop (max B 0))))).exists
    have hs : 0 < √β := Real.sqrt_pos.2 hβ3
    have hφβ : M0 * √β ≤ φ β := ((le_max_left _ _).trans_lt hβ1 |> (lt_div_iff₀ hs).1).le
    have h3 := h.upper (B := max B 0) (m := m) (q := t ^ 2) (d := D / √β) (β := β) (le_max_right _ _) hm0 hq.le
      (by positivity) hβ3 hβ4
      (fun x hx => by
        have hx0 : 0 < x := (le_max_right _ _).trans_lt hx
        exact ((lt_div_iff₀ (Real.sqrt_pos.2 hx0)).1 (hB x ((le_max_left _ _).trans hx.le))).le)
      (fun x hx => by
        have hx0 : 0 < x := hβ3.trans hx.1
        have hsx : 0 < √x := Real.sqrt_pos.2 hx0
        have h4 : 1 / φ x ≤ 1 / (M0 * √β) := one_div_le_one_div_of_le (by positivity)
          (hφβ.trans (h.mono (mem_Ici.2 hβ3.le) (mem_Ici.2 hx0.le) hx.1.le))
        have h5 : √x ≤ t * √β := by
          rw [← Real.sqrt_sq ht0.le, ← Real.sqrt_mul (by positivity)]
          exact Real.sqrt_le_sqrt hx.2
        have h6 : 1 / (L * (t * √β)) ≤ 1 / (m * √x) := one_div_le_one_div_of_le (by positivity) (by gcongr)
        have h7 : D / √β = 1 / (L * (t * √β)) - 1 / (M0 * √β) := by
          rw [hD]; field_simp
        linarith)
    rw [hPm] at h3
    have h8 : C * β * ((t ^ 2 - 1) / (t ^ 2 + 1) * (D / √β)) = g * √β := by
      have : β / √β = √β := Real.div_sqrt
      calc _ = g * (β / √β) := by rw [hg]; ring
        _ = _ := by rw [this]
    rw [h8] at h3
    have h9 : (R - g / 4) * √β < φ β := (lt_div_iff₀ hs).1 ((le_max_right _ _).trans_lt hβ1)
    have h10 : K < g / 8 * √β := (div_lt_iff₀ hs).1 hβ2
    have h11 : Real.pi * C / L * √β ≤ R * √β := by gcongr
    have h12 : 0 < g * √β := by positivity
    linarith
  have h3 : L = R := le_antisymm hLR h2
  have h4 : ∀ β, 0 < β → 0 < r β := fun β hβ => div_pos (h.pos β hβ.le) (Real.sqrt_pos.2 hβ)
  -- the common value
  have h5 : R ≤ Real.pi * C / L := by
    refine le_of_forall_pos_le_add fun e he => ?_
    set m : ℝ := Real.pi * C / (Real.pi * C / L + e / 2) with hm
    have hm0 : 0 < m := by positivity
    have hmL : m < L := by
      rw [hm, div_lt_iff₀ (by positivity), mul_add, mul_div_cancel₀ _ hL0.ne']
      nlinarith
    have hPm : Real.pi * C / m = Real.pi * C / L + e / 2 := by
      rw [hm, div_div_cancel₀ hP.ne']
    obtain ⟨B, hB⟩ := eventually_atTop.1 (eventually_lt_of_lt_liminf hmL bB)
    refine limsup_le_of_le bB.isCoboundedUnder_le ?_
    filter_upwards [(tendsto_div_sqrt (φ 0 + C * max B 0 / φ 0)).eventually_lt_const (half_pos he),
      eventually_gt_atTop 0, eventually_ge_atTop (max B 0)] with β h6 hβ hβB
    have hs : 0 < √β := Real.sqrt_pos.2 hβ
    have h7 := h.upper (B := max B 0) (m := m) (q := 1) (d := 0) (β := β) (le_max_right _ _) hm0 le_rfl le_rfl hβ hβB
      (fun x hx => by
        have hx0 : 0 < x := (le_max_right _ _).trans_lt hx
        exact ((lt_div_iff₀ (Real.sqrt_pos.2 hx0)).1 (hB x ((le_max_left _ _).trans hx.le))).le)
      (fun x hx => absurd hx.2 (by linarith [hx.1]))
    rw [hPm] at h7
    simp only [mul_zero, sub_zero] at h7
    have h8 := (div_lt_iff₀ hs).1 h6
    refine (div_le_iff₀ hs).2 ?_
    linarith
  have h6 : R = √(Real.pi * C) := by
    have h7 : R = Real.pi * C / L := le_antisymm h5 h1
    rw [h3, eq_div_iff hR0.ne'] at h7
    rw [← h7, Real.sqrt_mul_self hR0.le]
  exact tendsto_of_le_liminf_of_limsup_le (by rw [← hL, h3, h6]) (by rw [← hR, h6]) bA bB

/-- The equation reverses the order. -/
theorem Sol.compare (h : Sol C φ) (k : Sol C ψ) (h0 : φ 0 = ψ 0) {D : ℝ}
    (hDle : ∀ x, 0 ≤ x → ψ x ≤ D * φ x) {β : ℝ} (hβ : 0 ≤ β) : φ β ≤ D * ψ β - (D - 1) * φ 0 := by
  rcases hβ.eq_or_lt with rfl | hβ
  · rw [h0]; linarith
  have hC := h.C0
  have key : ∫ x in Ioi (0 : ℝ), 1 / ((x + β) * φ x) ≤ D * ∫ x in Ioi (0 : ℝ), 1 / ((x + β) * ψ x) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (h.eq β hβ).1 ((k.eq β hβ).1.const_mul _) measurableSet_Ioi ?_
    intro x hx
    have hx0 : 0 < x := hx
    have h1 := h.pos x hx0.le
    have h2 := k.pos x hx0.le
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left (hDle x hx0.le) (by positivity : 0 ≤ x + β)
    linarith
  have h3 := mul_le_mul_of_nonneg_left key (mul_pos hC hβ).le
  have h4 := (h.eq β hβ).2
  have h5 := (k.eq β hβ).2
  have h6 : C * β * (D * ∫ x in Ioi (0 : ℝ), 1 / ((x + β) * ψ x)) = D * (ψ β - ψ 0) := by
    rw [h5]; ring
  rw [h6, ← h0] at h3
  linarith

/-- Far out the ratio is below every `D > 1`. -/
theorem Sol.far (h : Sol C φ) (k : Sol C ψ) {D : ℝ} (hD : 1 < D) : ∀ᶠ β in atTop, φ β ≤ D * ψ β := by
  have hA : √(Real.pi * C) ≠ 0 := (Real.sqrt_pos.2 (mul_pos Real.pi_pos h.C0)).ne'
  have h1 := h.growth.div k.growth hA
  rw [div_self hA] at h1
  filter_upwards [h1.eventually_lt_const hD, eventually_gt_atTop 0] with β h2 hβ
  have hs : 0 < √β := Real.sqrt_pos.2 hβ
  simp only [Pi.div_apply] at h2
  rw [div_div_div_cancel_right₀ hs.ne'] at h2
  exact ((div_lt_iff₀ (k.pos β hβ.le)).1 h2).le

theorem Sol.unique (h : Sol C φ) (k : Sol C ψ) (h0 : φ 0 = ψ 0) : EqOn φ ψ (Ici 0) := by
  have ha := h.pos 0 le_rfl
  let S : Set ℝ := {D | 1 ≤ D ∧ ∀ x, 0 ≤ x → φ x ≤ D * ψ x ∧ ψ x ≤ D * φ x}
  have hbdd : BddBelow S := ⟨1, fun D hD => hD.1⟩
  -- a common bound on a bounded interval
  have hcut : ∀ E : ℝ, 1 < E → ∃ B N : ℝ, φ 0 ≤ N ∧ (∀ x, B ≤ x → φ x ≤ E * ψ x ∧ ψ x ≤ E * φ x) ∧
      ∀ x, 0 ≤ x → x ≤ B → φ x ≤ N ∧ ψ x ≤ N := by
    intro E hE
    obtain ⟨B, hB⟩ := eventually_atTop.1 ((h.far k hE).and (k.far h hE))
    refine ⟨max B 0, max (φ (max B 0)) (ψ (max B 0)), (h.zero_le (le_max_right _ _)).trans (le_max_left _ _),
      fun x hx => hB x ((le_max_left _ _).trans hx), fun x hx hxB => ⟨?_, ?_⟩⟩
    · exact (h.mono (mem_Ici.2 hx) (mem_Ici.2 (le_max_right _ _)) hxB).trans (le_max_left _ _)
    · exact (k.mono (mem_Ici.2 hx) (mem_Ici.2 (le_max_right _ _)) hxB).trans (le_max_right _ _)
  have hne : S.Nonempty := by
    obtain ⟨B, N, hN, h1, h2⟩ := hcut 2 (by norm_num)
    have hN0 : 0 < N := ha.trans_le hN
    refine ⟨max 2 (N / φ 0), le_max_of_le_left (by norm_num), fun x hx => ?_⟩
    have p1 := h.pos x hx
    have p2 := k.pos x hx
    rcases le_total B x with hB | hB
    · have := h1 x hB
      have e := le_max_left 2 (N / φ 0)
      exact ⟨this.1.trans (by gcongr), this.2.trans (by gcongr)⟩
    · have := h2 x hx hB
      have e := le_max_right 2 (N / φ 0)
      have e0 : N / φ 0 * φ 0 = N := div_mul_cancel₀ _ ha.ne'
      have q1 := h.zero_le hx
      have q2 := k.zero_le hx
      rw [← h0] at q2
      constructor
      · calc φ x ≤ N / φ 0 * φ 0 := by rw [e0]; exact this.1
          _ ≤ _ := by gcongr
      · calc ψ x ≤ N / φ 0 * φ 0 := by rw [e0]; exact this.2
          _ ≤ _ := by gcongr
  set D := sInf S with hDdef
  have hD1 : 1 ≤ D := le_csInf hne fun D hD => hD.1
  have hDS : D ∈ S := by
    refine ⟨hD1, fun x hx => ?_⟩
    have p1 := h.pos x hx
    have p2 := k.pos x hx
    constructor
    · rw [← div_le_iff₀ p2]
      exact le_csInf hne fun E hE => (div_le_iff₀ p2).2 (hE.2 x hx).1
    · rw [← div_le_iff₀ p1]
      exact le_csInf hne fun E hE => (div_le_iff₀ p1).2 (hE.2 x hx).2
  have hD : D = 1 := by
    by_contra hcon
    have hD2 : 1 < D := lt_of_le_of_ne hD1 (Ne.symm hcon)
    obtain ⟨B, N, hN, h1, h2⟩ := hcut ((1 + D) / 2) (by linarith)
    have hN0 : 0 < N := ha.trans_le hN
    set e := (D - 1) * φ 0 / N with he
    have he0 : 0 < e := by
      have : 0 < D - 1 := by linarith
      positivity
    have heN : e * N = (D - 1) * φ 0 := div_mul_cancel₀ _ hN0.ne'
    have hmem : max ((1 + D) / 2) (D - e) ∈ S := by
      refine ⟨le_max_of_le_left (by linarith), fun x hx => ?_⟩
      have p1 := h.pos x hx
      have p2 := k.pos x hx
      rcases le_total B x with hB | hB
      · have := h1 x hB
        have e := le_max_left ((1 + D) / 2) (D - e)
        exact ⟨this.1.trans (by gcongr), this.2.trans (by gcongr)⟩
      · have q := h2 x hx hB
        have e' := le_max_right ((1 + D) / 2) (D - e)
        have c1 := h.compare k h0 (fun y hy => (hDS.2 y hy).2) hx
        have c2 := k.compare h h0.symm (fun y hy => (hDS.2 y hy).1) hx
        rw [← h0] at c2
        have m1 := mul_le_mul_of_nonneg_left q.1 he0.le
        have m2 := mul_le_mul_of_nonneg_left q.2 he0.le
        constructor
        · calc φ x ≤ (D - e) * ψ x := by linarith
            _ ≤ _ := by gcongr
        · calc ψ x ≤ (D - e) * φ x := by linarith
            _ ≤ _ := by gcongr
    have := csInf_le hbdd hmem
    exact absurd this (not_le.2 (max_lt (by linarith) (by linarith)))
  intro x hx
  have := hDS.2 x hx
  rw [hD, one_mul, one_mul] at this
  exact le_antisymm this.1 this.2

theorem Q10_growth_of : S42.Q10_growth := fun _ _ hC _ hp he => Sol.growth ⟨hC, hp, he⟩

theorem Q10_unique_of : S42.Q10_unique := fun _ _ _ hC _ _ hp hq he hf h0 =>
  Sol.unique ⟨hC, hp, he⟩ ⟨hC, hq, hf⟩ h0

end CriticalFK.P450
