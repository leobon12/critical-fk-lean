import CriticalFK.P348Point
import CriticalFK.P348Drift

/-! P348: the potential goes down in the mean in one step, charges included. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P348
open Par

/-- All means of one step. `M` bounds the exponential moments of the noise size. -/
structure Noise {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) (T : ℝ≥0) (M : ℝ → ℝ) (ξ Y : Z → ℝ) : Prop where
  prob : IsProbabilityMeasure ν
  mξ : Measurable ξ
  mY : Measurable Y
  law : ν.map ξ = gaussianReal 0 T
  le : ∀ z, |ξ z| ≤ Y z
  int : ∀ s, 0 ≤ s → Integrable (fun z => Real.exp (s * Y z)) ν
  exp : ∀ s, 0 ≤ s → ∫ z, Real.exp (s * Y z) ∂ν ≤ M s

/-- The numbers which make the step work. -/
structure Good (P : Par) (T : ℝ≥0) (m : ℝ) : Prop where
  ok : P.Ok
  f : P.f = 1 / 4
  θ : P.θ = 4 * P.Θ
  K : P.K = Real.exp (-(2 * P.κ + 3) * P.w)
  m1 : 1 ≤ m
  Km : P.K * m ≤ 1 / 4
  drift : ∀ u : ℝ, P.c ≤ u → ∫ t, √(u - t) ∂gaussianReal 0 T ≤ √u - (T : ℝ) / 16 / (u * √u)
  L : ∀ r : ℝ, 0 < r → P.k0 * r ≤ P.E → P.E / P.L ≤ P.k0 * (T / 16 / r ^ 3)
  rest : ∀ d : ℝ, 0 < d → Real.exp (-d) * P.K * (((1 + P.E) * m) ^ 2 + ((4 + P.c) * m) ^ 2) ≤
    P.k0 * (T / 16 / ((P.c + d) * √(P.c + d)))

theorem Θ_pos {P : Par} (h : P.Ok) : 1 ≤ P.Θ := by
  have := h.κ; have := h.C0; unfold Par.Θ
  have : 0 ≤ (2 * P.κ + 16 * (9 * P.κ + 4)) * P.C0 := by positivity
  linarith

/-- The bound of the main term; two cases, as the potential G1 is or is not at its top. -/
theorem main_term {P : Par} {T : ℝ≥0} {m : ℝ} (g : Good P T m) {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {M : ℝ → ℝ} {ξ Y : Z → ℝ} (N : Noise ν T M ξ Y) {s : St} (hs : P.Inv s) :
    ∃ U : Z → ℝ, Integrable U ν ∧ (∀ z, P.T1 s (ξ z) ≤ U z) ∧
      ∫ z, U z ∂ν ≤ 1 + P.G1 (P.d s) s.a + P.G2 (P.d s) - P.k0 * (T / 16 / ((P.c + P.d s) * √(P.c + P.d s))) := by
  have := N.prob
  have h := g.ok
  have hE := h.E1; have hk := h.k0; have hd := hs.1; have hc := h.c
  have hL : (0:ℝ) < P.L := by exact_mod_cast h.L
  set u := P.c + P.d s with hu
  have hu0 : 0 < u := by linarith
  have hsq : 0 < √u := Real.sqrt_pos.2 hu0
  have iS : Integrable (fun z => √(u - ξ z)) ν := by
    have h1 : Integrable (fun t => √(u - t)) (ν.map ξ) := by
      rw [N.law]; simpa [sub_eq_add_neg] using integrable_sqrt_affine T u (-1)
    exact h1.comp_measurable N.mξ
  have eS : ∫ z, √(u - ξ z) ∂ν ≤ √u - T / 16 / (u * √u) := by
    have h1 := integral_map (μ := ν) (φ := ξ) (f := fun t => √(u - t)) N.mξ.aemeasurable (by fun_prop)
    rw [← h1, N.law]
    exact g.drift u (by linarith)
  have hr : 0 ≤ P.k0 * (T / 16 / (u * √u)) := by positivity
  have hG2 : P.G2 (P.d s) = P.k0 * √u := rfl
  have t2 : ∀ z, P.G2 (P.d s - ξ z) = P.k0 * √(u - ξ z) := fun z => by unfold G2; rw [hu]; ring_nf
  have t2' : ∀ z, 0 ≤ P.k0 * √(u - ξ z) := fun z => by positivity
  by_cases hcase : P.E ≤ P.k0 * √u + P.E * s.a / P.L
  · have hG1 : P.G1 (P.d s) s.a = P.E := min_eq_left hcase
    refine ⟨fun z => 1 + P.E + P.k0 * √(u - ξ z), (integrable_const _).add (iS.const_mul _), fun z => ?_, ?_⟩
    · unfold T1
      split_ifs
      · rw [t2]; linarith [P.G1_le (P.d s - ξ z) (s.a + 1)]
      · linarith [t2' z]
      · linarith [t2' z]
    · rw [integral_add (integrable_const _) (iS.const_mul _), integral_const_mul]
      have := mul_le_mul_of_nonneg_left eS hk.le
      simp only [integral_const, probReal_univ, one_smul]
      rw [hG1, hG2]; linarith
  · have hlt := not_le.1 hcase
    have hG1 : P.G1 (P.d s) s.a = P.k0 * √u + P.E * s.a / P.L := min_eq_right hlt.le
    have ha : ¬ P.L ≤ s.a := by
      intro hh
      have h1 : (P.L : ℝ) ≤ s.a := by exact_mod_cast hh
      have h2 : P.E ≤ P.E * s.a / P.L := by rw [le_div_iff₀ hL]; nlinarith
      have : 0 ≤ P.k0 * √u := by positivity
      linarith
    have hb : 0 ≤ P.E * (s.a + 1) / P.L := by positivity
    refine ⟨fun z => 1 + P.E * (s.a + 1) / P.L + 2 * (P.k0 * √(u - ξ z)), (integrable_const _).add ((iS.const_mul _).const_mul _),
      fun z => ?_, ?_⟩
    · unfold T1
      split_ifs
      · have h3 : P.G1 (P.d s - ξ z) (s.a + 1) ≤ P.k0 * √(u - ξ z) + P.E * (s.a + 1) / P.L := by
          refine (min_le_right _ _).trans (le_of_eq ?_)
          push_cast; rw [hu]; ring_nf
        rw [t2]; linarith
      · linarith [t2' z]
    · rw [integral_add (integrable_const _) ((iS.const_mul _).const_mul _), integral_const_mul, integral_const_mul]
      have h4 := mul_le_mul_of_nonneg_left eS hk.le
      have h5 := g.L (√u) hsq (by have : 0 ≤ P.E * s.a / P.L := by positivity
                                  linarith)
      have h6 : √u ^ 3 = u * √u := by rw [pow_succ, Real.sq_sqrt hu0.le]
      rw [h6] at h5
      have h7 : P.E * (s.a + 1) / P.L = P.E * s.a / P.L + P.E / P.L := by ring
      simp only [integral_const, probReal_univ, one_smul]
      rw [hG1, hG2, h7]; linarith

theorem alg2 {K D E y m a : ℝ} (hK : 0 < K) (hD : 0 < D) (hE : 0 ≤ E) (hy : 0 ≤ y) (ha : a ≤ m) :
    K * (1 + E) * (y * D) * a ≤ K * D * (y ^ 2 / 4 + ((1 + E) * m) ^ 2) := by
  have h0 : 0 ≤ (1 + E) * y := by positivity
  have h1 : (1 + E) * y * a ≤ (1 + E) * y * m := mul_le_mul_of_nonneg_left ha h0
  have h2 := sq_nonneg (y / 2 - (1 + E) * m)
  have h3 : (1 + E) * y * a ≤ y ^ 2 / 4 + ((1 + E) * m) ^ 2 := by linarith
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_pos hK hD).le
  linarith

theorem alg4 {K D c y m a b : ℝ} (hK : 0 < K) (hD : 0 < D) (hc : 1 ≤ c) (hKm : K * m ≤ 1 / 4)
    (ha : a ≤ y * m) (hb : b ≤ y ^ 2 * m) :
    K * D * ((4 + c) * a + K * b) ≤ K * D * (y ^ 2 / 2 + ((4 + c) * m) ^ 2) := by
  have h1 : (4 + c) * a ≤ (4 + c) * (y * m) := mul_le_mul_of_nonneg_left ha (by linarith)
  have h2 := sq_nonneg (y / 2 - (4 + c) * m)
  have h3 : K * b ≤ K * (y ^ 2 * m) := mul_le_mul_of_nonneg_left hb hK.le
  have h4 := mul_le_mul_of_nonneg_left hKm (sq_nonneg y)
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_pos hK hD).le

theorem mean_T2 {P : Par} {T : ℝ≥0} {m : ℝ} (g : Good P T m) {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {M : ℝ → ℝ} {ξ Y : Z → ℝ} (N : Noise ν T M ξ Y) (hM : M (P.θ + 1) ≤ m) {s : St} :
    ∫ z, P.T2 s (Y z) ∂ν ≤ P.K * Real.exp (-P.d s) * (Real.exp (P.θ * s.p / 2) ^ 2 / 4 + ((1 + P.E) * m) ^ 2) := by
  unfold T2
  rw [integral_const_mul]
  exact alg2 g.ok.K.1 (Real.exp_pos _) (by linarith [g.ok.E1]) (Real.exp_pos _).le
    ((N.exp (P.θ + 1) (by linarith [g.ok.θ])).trans hM)

theorem mean_T4 {P : Par} {T : ℝ≥0} {m : ℝ} (g : Good P T m) {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {M : ℝ → ℝ} {ξ Y : Z → ℝ} (N : Noise ν T M ξ Y) (hM : M P.Θ ≤ m ∧ M (P.Θ + P.θ) ≤ m) {s : St} (hp : 0 ≤ s.p) :
    ∫ z, P.T4 s (Y z) ∂ν ≤ P.K * Real.exp (-P.d s) * (Real.exp (P.θ * s.p / 2) ^ 2 / 2 + ((4 + P.c) * m) ^ 2) := by
  have h := g.ok
  have hΘ := Θ_pos h
  have hθ := g.θ
  unfold T4
  rw [integral_const_mul, integral_add ((N.int _ (by linarith)).const_mul _) ((N.int _ (by linarith)).const_mul _),
    integral_const_mul, integral_const_mul]
  have q0 : Real.exp (-(2 * P.κ + 3) * P.w - P.d s) = P.K * Real.exp (-P.d s) := by rw [g.K, ← Real.exp_add]; congr 1
  have q1 := (N.exp P.Θ (by linarith)).trans hM.1
  have q2 := (N.exp (P.Θ + P.θ) (by linarith)).trans hM.2
  have w0 : 0 ≤ P.Θ * s.p := mul_nonneg (by linarith) hp
  have q3 : Real.exp (P.Θ * s.p) ≤ Real.exp (P.θ * s.p / 2) := Real.exp_le_exp.2 (by rw [hθ]; linarith)
  have q4 : Real.exp ((P.Θ + P.θ / 2) * s.p) ≤ Real.exp (P.θ * s.p / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.2 ?_
    push_cast; rw [hθ]; linarith
  rw [q0, mul_assoc (4 + P.c), mul_assoc P.K (Real.exp ((P.Θ + P.θ / 2) * s.p))]
  refine alg4 h.K.1 (Real.exp_pos _) h.c g.Km ?_ ?_
  · exact mul_le_mul q3 q1 (integral_nonneg fun z => (Real.exp_pos _).le) (Real.exp_pos _).le
  · exact mul_le_mul q4 q2 (integral_nonneg fun z => (Real.exp_pos _).le) (by positivity)

theorem step {P : Par} {T : ℝ≥0} {m : ℝ} (g : Good P T m) {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}
    {M : ℝ → ℝ} {ξ Y : Z → ℝ} (N : Noise ν T M ξ Y) (hM : M (P.θ + 1) ≤ m ∧ M P.Θ ≤ m ∧ M (P.Θ + P.θ) ≤ m)
    {φ : Set Z} (hφ : MeasurableSet φ) {s : St} (hs : P.Inv s) (hl : s.l < P.n)
    (ht : s.fr → s.p ≤ P.w / 8 → ν.real φ * P.Cw ≤ 1 / 4) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (P.κ * P.w * P.ch s (ξ z) (Y z) (z ∈ φ)) * P.pf s (ξ z) * P.V (P.next s (ξ z) (Y z))) ∂ν ≤
      ENNReal.ofReal (P.V s) := by
  have := N.prob
  have h := g.ok
  have hE := h.E1; have hd := hs.1; have hp := hs.2.1; have hc := h.c; have hK := h.K; have hw := h.w
  have hΘ := Θ_pos h
  have hθ := g.θ
  obtain ⟨U, iU, hU, eU⟩ := main_term g N hs
  have hCw : 0 ≤ P.Cw := by unfold Cw; positivity
  let W3 : Z → ℝ := φ.indicator fun _ => if s.fr ∧ s.p ≤ P.w / 8 then P.Cw else 0
  have i3 : Integrable W3 ν := (integrable_const _).indicator hφ
  have t3 : ∀ z, P.T3 s (z ∈ φ) ≤ W3 z := by
    intro z
    unfold T3
    by_cases hz : z ∈ φ
    · simp [W3, hz]
    · simp [W3, hz]
  have e3 : ∫ z, W3 z ∂ν ≤ if s.fr then P.f else 0 := by
    rw [integral_indicator_const _ hφ, smul_eq_mul]
    by_cases hr : s.fr
    · by_cases hq : s.p ≤ P.w / 8
      · rw [if_pos ⟨hr, hq⟩, if_pos hr, g.f]; exact ht hr hq
      · rw [if_neg (fun hh => hq hh.2), if_pos hr, g.f]; norm_num
    · simp [hr]
  have i2 : Integrable (fun z => P.T2 s (Y z)) ν := (N.int _ (by linarith)).const_mul _
  have i4 : Integrable (fun z => P.T4 s (Y z)) ν :=
    (((N.int _ (by linarith)).const_mul _).add ((N.int _ (by linarith)).const_mul _)).const_mul _
  set y := Real.exp (P.θ * s.p / 2) with hy
  set D := Real.exp (-P.d s) with hD
  have hD0 : 0 < D := Real.exp_pos _
  have hy1 : 1 ≤ y := Real.one_le_exp (by have := mul_nonneg h.θ hp; linarith)
  have hyy : Real.exp (P.θ * s.p - P.d s) = y ^ 2 * D := by
    rw [hy, hD, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hm := g.m1
  have e2 := mean_T2 g N hM.1 (s := s)
  have e4 := mean_T4 g N hM.2 (s := s) hp
  rw [← hy, ← hD] at e2 e4
  have hrest := g.rest (P.d s) hd
  have hV : P.V s = 1 + P.G1 (P.d s) s.a + P.G2 (P.d s) + (if s.fr then P.f else 0) + P.K * (y ^ 2 * D) := by
    unfold V; rw [if_neg (not_le.2 hl), hyy]
  have hpt : ∀ z, Real.exp (P.κ * P.w * P.ch s (ξ z) (Y z) (z ∈ φ)) * P.pf s (ξ z) * P.V (P.next s (ξ z) (Y z)) ≤
      U z + P.T2 s (Y z) + W3 z + P.T4 s (Y z) := by
    intro z
    have hT20 : 0 ≤ P.T2 s (Y z) := by unfold T2; have := hK.1; positivity
    have hT40 : 0 ≤ P.T4 s (Y z) := by unfold T4; have := hK.1; positivity
    have hW0 : 0 ≤ W3 z := indicator_nonneg (fun _ _ => by split_ifs <;> linarith) z
    have hT1 : 0 ≤ P.T1 s (ξ z) := by
      have := G1_nonneg h (P.d s - ξ z) (s.a + 1); have := G2_nonneg h (P.d s - ξ z)
      unfold T1; split_ifs <;> positivity
    by_cases hB : P.big s (Y z) ∨ P.w / 8 ≤ ξ z - P.d s
    · have := point_big h hs hl (N.le z) (z ∈ φ) hB
      linarith [hU z]
    · have := point_small h hs hl (N.le z) (z ∈ φ) (fun hh => hB (Or.inl hh)) (fun hh => hB (Or.inr hh))
      linarith [hU z, t3 z]
  have iA := ((iU.add i2).add i3).add i4
  calc _ ≤ ∫⁻ z, ENNReal.ofReal (U z + P.T2 s (Y z) + W3 z + P.T4 s (Y z)) ∂ν :=
        lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hpt z)
    _ = ENNReal.ofReal (∫ z, (U z + P.T2 s (Y z) + W3 z + P.T4 s (Y z)) ∂ν) := by
        refine (ofReal_integral_eq_lintegral_ofReal iA (ae_of_all _ fun z => ?_)).symm
        have hn := G1_nonneg h
        refine le_trans ?_ (hpt z)
        have h0 : 0 ≤ Y z := (abs_nonneg _).trans (N.le z)
        have hv : 0 ≤ P.V (P.next s (ξ z) (Y z)) := by
          have := hn (P.d (P.next s (ξ z) (Y z))) (P.next s (ξ z) (Y z)).a
          have := G2_nonneg h (P.d (P.next s (ξ z) (Y z)))
          have := hK.1; have := h.f.1
          unfold V; split_ifs <;> positivity
        have hpf : 0 ≤ P.pf s (ξ z) := by unfold pf; split_ifs <;> positivity
        positivity
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : ∫ z, (U z + P.T2 s (Y z) + W3 z + P.T4 s (Y z)) ∂ν =
            ∫ z, U z ∂ν + ∫ z, P.T2 s (Y z) ∂ν + ∫ z, W3 z ∂ν + ∫ z, P.T4 s (Y z) ∂ν := by
          have j2 : Integrable (fun z => U z + P.T2 s (Y z)) ν := iU.add i2
          have j3 : Integrable (fun z => U z + P.T2 s (Y z) + W3 z) ν := j2.add i3
          rw [integral_add j3 i4, integral_add j2 i3, integral_add iU i2]
        rw [e, hV]
        rw [← hD] at hrest
        have : 0 ≤ P.K * D * y ^ 2 := by have := hK.1; positivity
        linarith

end CriticalFK.P348
