import CriticalFK.P1260Cover
import CriticalFK.P1260Growth
import CriticalFK.P1260Transfer
import CriticalFK.P526Root

/-! P1260: covering by coarse trunks (`P508.Gap8`) for the recursion started at a central loop. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1260
open I01 F14 S19

/-- The start rule of P1259: a uniform link in the first nonempty window. -/
def centralRule : StartRule := fun _ x => P1259.centralStart x

theorem rootCodes_central {n : ℕ} (x : I01.FiniteSample n) :
    rootCodes centralRule x = P1259.rootBalancedCodes x := by
  unfold rootCodes P1259.rootBalancedCodes centralRule
  dsimp only
  cases embeddedCut (markedLoop ⟨n, x, P1259.centralStart x⟩) <;> rfl

/-- One critical disk is tame, uniformly in the window of perimeters. -/
theorem disk_tame (h : S19.P10_6) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {η δ₁ : ℝ} (hη : 0 < η)
    (hδ₁ : 0 < δ₁) : ∃ C ≥ (1:ℝ), ∃ δ ∈ Ioo 0 δ₁, ∃ A > (0:ℝ), ∀ᶠ n in atTop, ∀ p,
      PerimeterWindow a b n p →
        diskLaw p {x | diskCode x.1 x.2 ∈
          {d | ¬ (PerimeterWindow a b n d.perimeter ∧ TameCode (C * S03.B n) A δ d)}} ≤
          ENNReal.ofReal η := by
  obtain ⟨C₀, hC₀, h1⟩ := h.1 a b ha hab (η/2) (half_pos hη)
  obtain ⟨δ₀, hδ₀, h2⟩ := h.2.2 a b (max C₀ 1) ha hab (hC₀.trans_le (le_max_left _ _))
  have hm : 0 < min δ₀ δ₁ := lt_min hδ₀ hδ₁
  obtain ⟨A, hA, h2⟩ := h2 (min δ₀ δ₁ / 2)
    ⟨half_pos hm, (half_lt_self hm).trans_le (min_le_left _ _)⟩ (η/2) (half_pos hη)
  refine ⟨max C₀ 1, le_max_right _ _, min δ₀ δ₁ / 2,
    ⟨half_pos hm, (half_lt_self hm).trans_le (min_le_right _ _)⟩, A, hA, ?_⟩
  filter_upwards [h1 _ (le_max_left _ _), h2] with n h1 h2 p hp
  have hD := P504.D10_2_of p
  have hlaw : (diskLaw p).map (diskRealization p).recursion = treeLaw p := hD.2.2.2.2.2.2
  have hmeas : Measurable (diskRealization p).recursion := hD.2.1
  refine (measure_mono (t := (diskRealization p).recursion ⁻¹'
    ({t | ∃ a, FirstCrossing (max C₀ 1 * S03.B n) t a} ∪
      {t | ∃ (a : List ℕ) (k : ℕ), BeforeCrossing (max C₀ 1 * S03.B n) t a ∧
        A * Real.exp (min δ₀ δ₁ / 2 * k) < bandVisits (max C₀ 1 * S03.B n) k t a})) ?_).trans ?_
  · intro x hx
    by_contra hc
    refine hx ⟨?_, ?_, ?_⟩
    · have e := P503.represents_perimeter (P503.DiskEncoding_of.1 _ x.1 x.2).2.1
      rw [e]; exact hp
    · exact fun h => hc (Or.inl h)
    · intro a k hb
      by_contra hl
      exact hc (Or.inr ⟨a, k, hb, not_le.1 hl⟩)
  · rw [← Measure.map_apply hmeas .of_discrete, hlaw]
    refine (measure_union_le _ _).trans ((add_le_add (h1 p hp) (h2 p hp)).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

/-- The text of `P508.Gap8` for a start rule. -/
def Covering (S : StartRule) : Prop := ∀ η > 0, ∀ ε > 0, ∃ K : ℕ, ∀ᶠ n in atTop,
  finiteLaw n (coarseCover S n ε K)ᶜ ≤ ENNReal.ofReal η

theorem pow_small {r Q ε : ℝ} (h0 : 0 < r) (h1 : r < 1) (hε : 0 < ε) (K₀ : ℕ) :
    ∃ K ≥ K₀, Q * r ^ (K+1) ≤ ε := by
  have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp
    (tendsto_add_atTop_nat 1)).const_mul Q
  rw [mul_zero] at h
  obtain ⟨K, hK, hK'⟩ := ((h.eventually_lt_const hε).and (eventually_ge_atTop K₀)).exists
  exact ⟨K, hK', le_of_lt hK⟩

theorem covering_core (hE : P1259.CentralExists) (hG : E9_13_actual) (hP : S19.P10_6)
    (hL : S19.L10_7) (hT : TrunkDecay centralRule) : Covering centralRule := by
  intro η hη ε hε
  obtain ⟨σ, hσ, c₀, hc₀, hgrow⟩ := unit_growth hG
  obtain ⟨β, hβ, hT⟩ := hT
  obtain ⟨Cβ, hCβ, hT⟩ := hT (η/4) (by positivity)
  obtain ⟨m, hm⟩ := hE (η/4) (by positivity)
  obtain ⟨A', hA', hdeg⟩ := hL.2.2
  set b₀ : ℝ := ((m+1 : ℕ) : ℝ) + 1 with hb₀
  have hb1 : 1 < b₀ := by rw [hb₀]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
  have ha : 0 < 1 / b₀ := by positivity
  have hab : 1 / b₀ < b₀ := ((div_lt_one (by linarith)).2 hb1).trans hb1
  obtain ⟨R, hR, htr⟩ := cut_transfer hL ha hab
  obtain ⟨C, hC, δ, hδ, A, hA, htame⟩ := disk_tame hP ha hab.le (η := η/(8*R)) (δ₁ := min β σ)
    (by positivity) (lt_min hβ hσ)
  have hδβ : δ < β := hδ.2.trans_le (min_le_left _ _)
  have hδσ : δ < σ := hδ.2.trans_le (min_le_right _ _)
  have hr1 : Real.exp (-(β-δ)) < 1 := by rw [Real.exp_lt_one_iff]; linarith
  obtain ⟨K, hKb, hK⟩ := pow_small (Q := A * Cβ * Real.exp (β * (1 + Real.log C)) /
    (1 - Real.exp (-(β-δ)))) (Real.exp_pos _) hr1 (half_pos hε) ⌈Real.log b₀⌉₊
  refine ⟨K, ?_⟩
  have hU : Tendsto (fun n => perimeterUnit n) atTop atTop :=
    P70.B_tendsto.comp (tendsto_add_atTop_nat 1)
  have hdeg' := (ENNReal.tendsto_nhds_zero.1 hdeg) (ENNReal.ofReal (η/4))
    (ENNReal.ofReal_pos.2 (by positivity))
  filter_upwards [hgrow, hT, hm, hdeg', (tendsto_add_atTop_nat 1).eventually htr,
    (tendsto_add_atTop_nat 1).eventually htame, hU.eventually_ge_atTop 1,
    links_small hA' hA hC hδ.1 hδσ hc₀ (half_pos hε)] with n hgrow hT hm hdeg htr htame hu hlinks
  set Z : Set DiskCode := {d | ¬ (PerimeterWindow (1/b₀) b₀ (n+1) d.perimeter ∧
    TameCode (C * S03.B (n+1)) A δ d)} with hZ
  have := P502.seedsLaw_probability
  have hmono : ∀ y : ST1.Sample (ST4.size n), P1259.centralFlags y.1 (m+1) = [] →
      P1259.centralFlags y.1 m = [] := by
    intro y h
    simp only [P1259.centralFlags, Finset.toList_eq_nil, Finset.filter_eq_empty_iff,
      Finset.mem_univ, true_implies] at h ⊢
    exact fun t ht => h ⟨ht.1, P1259.window_mono m.le_succ ht.2.1,
      P1259.window_mono m.le_succ ht.2.2⟩
  have hsub : (coarseCover centralRule n ε K)ᶜ ⊆ ({y | P1259.centralFlags y.1 m = []} ×ˢ univ) ∪
      ((diameterFailure centralRule n β Cβ ∪
        {x | x.1.1 ∈ {c | ¬ DegreeBound c (A' * Real.log (n+1 : ℝ))}}) ∪
      ({x | P1259.centralFlags x.1.1 (m+1) ≠ [] ∧ rootCode true x.1.1 x.2 ∈ Z} ∪
        {x | P1259.centralFlags x.1.1 (m+1) ≠ [] ∧ rootCode false x.1.1 x.2 ∈ Z})) := by
    intro x hx
    by_contra hc
    simp only [mem_union, not_or] at hc
    obtain ⟨hc1, ⟨hc2, hc3⟩, hc4, hc5⟩ := hc
    have hfl : P1259.centralFlags x.1.1 (m+1) ≠ [] := fun h => hc1 ⟨hmono x.1 h, trivial⟩
    have hz : ∀ j, rootCode j x.1.1 x.2 ∉ Z := by
      intro j hj
      cases j
      · exact hc5 ⟨hfl, hj⟩
      · exact hc4 ⟨hfl, hj⟩
    have hdb : DegreeBound x.1.1 (A' * Real.log (n+1 : ℝ)) := not_not.1 hc3
    have hS : (centralRule n x).2 = false := P1259.centralStart_false x
    obtain ⟨pair, hp⟩ := P505.embeddedCut_exists P505.ring_law
      (markedLoop ⟨n, x, P1259.centralStart x⟩) hS
    have hp' : embeddedCut (P1259.loopOf x.1.1 (P1259.startOf x.1.1 x.2)) = some pair := hp
    have s1 : P1259.side true (P1259.loopOf x.1.1 (P1259.startOf x.1.1 x.2)) = pair.1.filling := by
      simp [P1259.side, hp']
    have s2 : P1259.side false (P1259.loopOf x.1.1 (P1259.startOf x.1.1 x.2)) = pair.2.filling := by
      simp [P1259.side, hp']
    have hcodes : ∀ z ∈ rootCodes centralRule x, z.1 ∉ Z := by
      have he : rootCodes centralRule x =
          [(diskCode pair.1.filling.2 (P1259.tape true x.2), pair.1),
            (diskCode pair.2.filling.2 (P1259.tape false x.2), pair.2)] := by
        rw [rootCodes_central]
        unfold P1259.rootBalancedCodes; dsimp only; rw [hp]; rfl
      rw [he]
      have z1 := hz true
      have z2 := hz false
      unfold rootCode at z1 z2
      rw [s1] at z1
      rw [s2] at z2
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact z1
      · obtain rfl := List.mem_singleton.1 hz
        exact z2
    set D : ℕ := ⌊A' * Real.log (n+1 : ℝ)⌋₊ with hD
    have hlog : 0 ≤ A' * Real.log (n+1 : ℝ) :=
      mul_nonneg hA'.le (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    have hDle : (D:ℝ) ≤ A' * Real.log (n+1 : ℝ) := Nat.floor_le hlog
    have hb0 : 0 ≤ b n := le_trans (mul_nonneg hc₀.le (Real.rpow_nonneg (by linarith) _)) hgrow
    have hcov := covers_of (S := centralRule) (x := x) hS (D := D) (K := K) (β := β) (δ := δ)
      (A := A) (G := Cβ * b n) (C := C) hβ hδ.1 hδβ hA (mul_nonneg hCβ.le hb0) hC hu
      (fun a => Nat.le_floor (hdb a).2)
      (by
        intro w hw u hu v hv
        by_contra hlt
        exact hc2 ⟨w, hw, u, hu, v, hv, not_le.1 hlt⟩)
      (by
        intro z hzr
        obtain ⟨hw, ht⟩ := not_not.1 (hcodes z hzr)
        refine ⟨hw.1, ?_, ht⟩
        have hq : (0:ℝ) < z.1.perimeter := by exact_mod_cast hw.1
        have h1 : perimeterUnit n / z.1.perimeter ≤ b₀ := by
          have := hw.2.1
          rw [one_div, inv_mul_le_iff₀ (by linarith)] at this
          rw [div_le_iff₀ hq]; exact this
        have h2 : Real.log (perimeterUnit n / z.1.perimeter) ≤ Real.log b₀ :=
          Real.log_le_log (by positivity) h1
        exact ((Nat.floor_mono h2).trans (Nat.floor_le_ceil _)).trans hKb)
    refine hx fun d => ?_
    obtain ⟨w, hw, hband, t, ht, hdist⟩ := hcov d
    refine ⟨w, hw, hband, t, ht, hdist.trans ?_⟩
    have h1 := hlinks D hDle
    have h2 : ε/2 * (c₀ * perimeterUnit n ^ σ) ≤ ε/2 * b n := by gcongr
    have h3 := mul_le_mul_of_nonneg_right hK hb0
    have h4 : tailBound β δ A (Cβ * b n) C (perimeterUnit n) (linkCost D) K =
        A * Cβ * Real.exp (β * (1 + Real.log C)) / (1 - Real.exp (-(β-δ))) *
          Real.exp (-(β-δ)) ^ (K+1) * b n +
        A * linkCost D * ((Real.log (C * perimeterUnit n) + 1) * (C * perimeterUnit n) ^ δ) := by
      unfold tailBound; ring
    rw [h4]
    linarith
  have hr : ∀ j, finiteLaw n {x | P1259.centralFlags x.1.1 (m+1) ≠ [] ∧
      rootCode j x.1.1 x.2 ∈ Z} ≤ ENNReal.ofReal (η/8) := fun j => by
    refine (root_bound Z j (m+1)).trans ((htr Z j _ htame).trans ?_)
    rw [← ENNReal.ofReal_mul hR.le]
    apply ENNReal.ofReal_le_ofReal
    apply le_of_eq; field_simp
  have h0 : finiteLaw n ({y | P1259.centralFlags y.1 m = []} ×ˢ univ) ≤ ENNReal.ofReal (η/4) := by
    rw [finiteLaw, Measure.prod_prod, measure_univ, mul_one]; exact hm
  have hdeg2 : finiteLaw n {x | x.1.1 ∈ {c | ¬ DegreeBound c (A' * Real.log (n+1 : ℝ))}} ≤
      ENNReal.ofReal (η/4) := by
    rw [P526.finiteLaw_class]; exact hdeg
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h0
    ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add hT hdeg2))
      ((measure_union_le _ _).trans (add_le_add (hr true) (hr false)))))).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal; linarith

end CriticalFK.P1260
