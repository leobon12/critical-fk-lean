import CriticalFK.P1754Mass
import CriticalFK.P1754Full
import CriticalFK.P1402Plan

/-! P1754: `P1402.Gap4`, the mass of the nuisance stage of one raw key given its blocks. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1754
open I01 P1298 P1429 P1428

variable {c : FiniteChartCode} {r : ℕ} {L : (Fin r → ℝ) →ₗ[ℝ] (Fin c.firsts → ℝ)}
  {A : (Fin (rowCount c) → ℝ) →ₗ[ℝ] (Fin c.firsts → ℝ)}

/-- What `top_close` gives for the finite set W of functionals. -/
def Close (c : FiniteChartCode) (L : (Fin r → ℝ) →ₗ[ℝ] (Fin c.firsts → ℝ))
    (W : Finset (Fin c.firsts → ℝ)) : Prop :=
  ∀ η > 0, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ a, (∀ w ∈ W, η ≤ |∑ k, w k * a k|) →
    ∀ m, topMass c L a ≤ lowMass c L m a + tail m * C

variable (c L A) in
/-- Limit of the whole mass, as a function of the rows. -/
def topRow (y : RowNumbers c) : ℝ := (topMass c L (A (flatReal c y))).toReal

variable (c L A) in
def lowRow (m : ℕ) (y : RowNumbers c) : ℝ := (lowMass c L m (A (flatReal c y))).toReal

theorem lowRow_continuous (hF : IsFibre c L A) (m : ℕ) : Continuous (lowRow c L A m) :=
  (low_continuous c L hF.inj m).comp
    (A.continuous_of_finiteDimensional.comp (flatReal_continuous c))

/-- Near rows off the hyperplanes the cutoff is uniformly harmless and the limit is positive. -/
theorem near_rows (hF : IsFibre c L A) {W : Finset (Fin c.firsts → ℝ)} (hW : Close c L W)
    (y : RowNumbers c) (hy : ∀ w ∈ W, ∑ k, w k * A (flatReal c y) k ≠ 0) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧ ∀ᶠ z in 𝓝 y, 0 < topRow c L A z ∧
      ∀ m, |lowRow c L A m z - topRow c L A z| ≤ t m := by
  have h1 : ∃ η : ℝ, 0 < η ∧ ∀ w ∈ W, η < |∑ k, w k * A (flatReal c y) k| := by
    have h2 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ w ∈ W, η < |∑ k, w k * A (flatReal c y) k| :=
      (eventually_all_finset W).2 fun w hw =>
        nhdsWithin_le_nhds (gt_mem_nhds (abs_pos.2 (hy w hw)))
    obtain ⟨η, h3, h4⟩ := (h2.and self_mem_nhdsWithin).exists
    exact ⟨η, h4, h3⟩
  obtain ⟨η, hη, h1⟩ := h1
  obtain ⟨C, hC, h⟩ := hW η hη
  have hA : Continuous fun z => A (flatReal c z) :=
    A.continuous_of_finiteDimensional.comp (flatReal_continuous c)
  have ht : Tendsto (fun m => tail m * C) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const tail_tendsto (.inr hC)
  have hfin : ∀ᶠ m in atTop, tail m * C < ∞ := ht.eventually (gt_mem_nhds ENNReal.zero_lt_top)
  have h5 : ∀ᶠ z in 𝓝 y, ∀ w ∈ W, η < |∑ k, w k * A (flatReal c z) k| :=
    (eventually_all_finset W).2 fun w hw => by
      have hc : Continuous fun z => |∑ k, w k * A (flatReal c z) k| :=
        (continuous_finsetSum _ fun k _ => continuous_const.mul ((continuous_apply k).comp hA)).abs
      exact (hc.tendsto y).eventually (lt_mem_nhds (h1 w hw))
  -- below the finite level the bound is the whole quantity, which is locally bounded
  obtain ⟨m₀, hm₀⟩ := hfin.exists
  have hb := ((lowRow_continuous hF m₀).tendsto y).eventually (gt_mem_nhds (lt_add_one _))
  let D := lowRow c L A m₀ y + 1 + (tail m₀ * C).toReal
  refine ⟨fun m => if tail m * C < ∞ then (tail m * C).toReal else D, ?_, ?_⟩
  · have h6 : Tendsto (fun m => (tail m * C).toReal) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    exact h6.congr' (hfin.mono fun m hm => (ite_eq_left hm).symm)
  · filter_upwards [h5, hb] with z hz hz2
    have q := h (A (flatReal c z)) fun w hw => (hz w hw).le
    have qf := fun m => low_finite c L hF.inj m (A (flatReal c z))
    have hT : topMass c L (A (flatReal c z)) ≠ ∞ :=
      ((q m₀).trans_lt (ENNReal.add_lt_top.2 ⟨(qf m₀).lt_top, hm₀⟩)).ne
    have hle : ∀ m, lowRow c L A m z ≤ topRow c L A z := fun m =>
      ENNReal.toReal_mono hT (low_top c L m _)
    have hup : ∀ m, tail m * C < ∞ → topRow c L A z ≤ lowRow c L A m z + (tail m * C).toReal := by
      intro m hm
      have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨qf m, hm.ne⟩) (q m)
      rwa [ENNReal.toReal_add (qf m) hm.ne] at this
    refine ⟨(ENNReal.toReal_pos (low_pos c L m₀ _) (qf m₀)).trans_le (hle m₀), fun m => ?_⟩
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hle m))]
    split_ifs with hm
    · linarith [hup m hm]
    · have : 0 ≤ lowRow c L A m z := ENNReal.toReal_nonneg
      simp only [D]
      linarith [hup m₀ hm₀]

theorem topRow_continuousAt (hF : IsFibre c L A) {W : Finset (Fin c.firsts → ℝ)}
    (hW : Close c L W) (y : RowNumbers c) (hy : ∀ w ∈ W, ∑ k, w k * A (flatReal c y) k ≠ 0) :
    ContinuousAt (topRow c L A) y := by
  obtain ⟨t, ht, h⟩ := near_rows hF hW y hy
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds (by positivity : 0 < ε / 3))).exists
  have h1 := (Metric.continuousAt_iff'.1 ((lowRow_continuous hF m).continuousAt (x := y))) (ε / 3) (by positivity)
  filter_upwards [h, h1] with z hz h2
  have h3 := abs_le.1 (hz.2 m)
  have h4 := abs_le.1 (h.self_of_nhds.2 m)
  rw [Real.dist_eq] at h2 ⊢
  have h5 := abs_lt.1 h2
  exact abs_lt.2 ⟨by linarith [h3.1, h3.2, h4.1, h4.2, h5.1], by linarith [h3.1, h3.2, h4.1, h4.2, h5.2]⟩

/-- Mass of one nuisance atom through the whole scaled mass. -/
theorem atom_mass (hc : c.Separable) {P : ℝ} (hP : 1 < P) (k : RawChartKey c)
    (hk : completedReferenceLaw c P {k} ≠ 0) :
    0 < whole c P k.1 ∧ (nuisanceLaw c P k.1).real {k.2} =
      heat c (keyScales c P k) / whole c P k.1 * (P1299.std (P1299.keyPair c P k).2 *
        P1300.nuisanceWeight P1300.At.now c P k.2) := by
  obtain ⟨h1, h2⟩ := key_facts c hc P hP k hk
  obtain ⟨t0, t1, he⟩ := nuisance_total c hc P hP k.1 h1
  have hs0 := completionScale_ne_zero c hP
  have hst : completionScale c P ≠ ∞ := ENNReal.ofReal_ne_top
  have hw : whole c P k.1 = (completionScale c P).toReal *
      (S13.atomicLaw (nuisanceMass c P k.1) univ).toReal := by
    rw [whole, ENNReal.toReal_mul, P309.atomicLaw_univ]
  have p1 := ENNReal.toReal_pos hs0 hst
  have p2 := ENNReal.toReal_pos t0 t1
  have e1 : S13.atomicLaw (nuisanceMass c P k.1) {k.2} = nuisanceMass c P k.1 k.2 := by
    rw [S13.atomicLaw, Measure.sum_apply _ (measurableSet_singleton _),
      tsum_eq_single k.2 fun n hn => by
        rw [Measure.smul_apply, Measure.dirac_apply' _ (measurableSet_singleton _),
          indicator_of_notMem (by simpa using hn), smul_zero]]
    simp
  have e2 : (completionScale c P).toReal = P1300.nuisanceScale P1300.At.now c P := by
    have hP0 : 0 < P := by linarith
    have hT := P1298.peelingTime_pos hP
    rw [scale_eq c hc hP, ENNReal.toReal_ofReal]
    unfold P1300.nuisanceScale; positivity
  refine ⟨by rw [hw]; positivity, ?_⟩
  rw [measureReal_def, he, Measure.smul_apply, smul_eq_mul, e1, ENNReal.toReal_mul,
    ENNReal.toReal_inv, numerator c hP k h2, hw, P1300.nuisanceWeight, ← e2]
  field_simp

theorem Gap4_of : CriticalFK.P1402.Gap4 := by
  intro c hc _ P hP1 hP
  obtain ⟨r, L, A, hF⟩ := fibre_exists c hc
  obtain ⟨W, hW0, hW⟩ := top_close c L hF.inj
  obtain ⟨G, m, e, hm, he, hG, hGood⟩ := usual_blocks hc hF P hP1 hP
  let R : ChartScales → RowNumbers c := fun s => rowsAt c (headOf c s)
  have hR : Continuous R := (rowsAt_continuous c).comp (headOf_continuous c)
  have hprob := fun j => P1402.reference_probability c (P j)
  refine ⟨fun j k => k.1 ∈ G j, fun s => heat c s / topRow c L A (R s), off c A W, ?_,
    off_full c hc hF W hW0 P hP1 hP, ?_, ?_, ?_⟩
  · have h1 : Tendsto (fun j => ((Measure.pi fun b => referenceBlockLaw c b (P j)) (G j)ᶜ).toReal)
        atTop (𝓝 0) := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hG
    refine h1.congr fun j => ?_
    rw [← reference_fst c hc (hP1 j)]; rfl
  · intro s hs
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : ContinuousAt (fun s => topRow c L A (R s)) s :=
      (topRow_continuousAt hF hW (R s) hs).comp hR.continuousAt
    obtain ⟨t, -, h⟩ := near_rows hF hW (R s) hs
    exact (heat_continuous c).continuousAt.div h1 h.self_of_nhds.1.ne'
  · intro s hs
    obtain ⟨t, -, h⟩ := near_rows hF hW (R s) hs
    exact div_pos (heat_pos c s) h.self_of_nhds.1
  · intro x hx K hK δ hδ
    set y := R x with hy
    obtain ⟨t, ht, hnear⟩ := near_rows hF hW y hx
    set T := topRow c L A y
    have hT : 0 < T := hnear.self_of_nhds.1
    set H := heat c x + 1
    have hH : 0 < H := by have := heat_pos c x; positivity
    -- tolerance
    let τ := min (T / 8) (δ * (T / 2 * (T / 2)) / (4 * H))
    have hτ : 0 < τ := lt_min (by positivity) (by positivity)
    have hcont := (Metric.continuousAt_iff'.1 (topRow_continuousAt hF hW y hx)) τ hτ
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hnear.and hcont)
    refine ⟨R ⁻¹' Metric.ball y (ρ / 2) ∩ {s | heat c s < H},
      (Metric.isOpen_ball.preimage hR).inter (isOpen_lt (heat_continuous c) continuous_const),
      ⟨Metric.mem_ball_self (by positivity), show heat c x < heat c x + 1 from lt_add_one _⟩, ?_⟩
    have hsq := (Real.tendsto_sqrt_atTop.comp hP)
    have hrow : Tendsto (fun j => rowConst c * (c.key.schema.chunks * (K / Real.sqrt (P j)) + e j +
        1 / P j)) atTop (𝓝 0) := by
      have h1 := (((hsq.const_div_atTop K).const_mul (c.key.schema.chunks : ℝ)).add he).add
        (hP.const_div_atTop 1)
      simpa using h1.const_mul (rowConst c)
    have hsum : Tendsto (fun j => e j + t (m j)) atTop (𝓝 0) := by
      simpa using he.add (ht.comp hm)
    have hmR : ∀ᶠ j in atTop, dist y 0 + ρ ≤ (m j : ℝ) :=
      (tendsto_natCast_atTop_atTop.comp hm).eventually_ge_atTop _
    filter_upwards [hGood, hrow.eventually (gt_mem_nhds (by positivity : 0 < ρ / 4)),
      hsum.eventually (gt_mem_nhds hτ), hmR] with j g1 g2 g3 g4 k hk hV htube
    obtain ⟨⟨hk0, -⟩, hkG⟩ := hk
    obtain ⟨hV1, hV2⟩ := hV
    obtain ⟨f1, f2⟩ := key_facts c hc (P j) (hP1 j) k hk0
    obtain ⟨f3, f4⟩ := g1 k.1 hkG f1
    set s := (P1299.keyPair c (P j) k).1
    have hs : s = keyScales c (P j) k := rfl
    set z := rowsOf c (P j) k.1
    have d1 : dist z (R s) ≤ ρ / 4 := by
      refine (dist_pi_le_iff (by positivity)).2 fun b => (dist_pi_le_iff (by positivity)).2 fun i => ?_
      rw [Real.dist_eq]
      refine (rows_close (hP1 j) hK.le f2 (fun i => (htube i).2.2) b i).trans (le_trans ?_ g2.le)
      have := rowConst_nonneg c
      gcongr
    have d2 : dist (R s) y < ρ := (Metric.mem_ball.1 hV1).trans (by linarith)
    have d3 : dist z y < ρ := (dist_triangle _ _ _).trans_lt (by
      have := Metric.mem_ball.1 hV1; linarith)
    obtain ⟨⟨a1, a2⟩, a3⟩ := hball d3
    obtain ⟨⟨b1, -⟩, b3⟩ := hball d2
    have hz : ∀ b i, |z b i| ≤ (m j : ℝ) := fun b i => by
      have h1 : dist (z b i) 0 ≤ dist z 0 :=
        (dist_le_pi_dist (z b) 0 i).trans (dist_le_pi_dist z 0 b)
      rw [Real.dist_0_eq_abs] at h1
      have h2 := dist_triangle z y 0
      linarith
    have c1 := abs_le.1 (f4 hz)
    have c2 := abs_le.1 (a2 (m j))
    rw [Real.dist_eq] at a3 b3
    have c3 := abs_lt.1 a3
    have c4 := abs_lt.1 b3
    have hτ1 : τ ≤ T / 8 := min_le_left _ _
    have hτ2 : τ * (4 * H) ≤ δ * (T / 2 * (T / 2)) :=
      (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    obtain ⟨hNpos, hatom⟩ := atom_mass hc (hP1 j) k hk0
    set N := whole c (P j) k.1
    set T' := topRow c L A (R s)
    have u1 : |N - T'| ≤ 3 * τ := by
      change -e j ≤ N - lowRow c L A (m j) z ∧ N - lowRow c L A (m j) z ≤ e j at c1
      exact abs_le.2 ⟨by linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2],
        by linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, c4.1, c4.2]⟩
    have u2 : T / 2 ≤ T' := by linarith [c4.1]
    have u3 : T / 2 ≤ N := by linarith [(abs_le.1 u1).1, c4.1]
    set w := P1299.std (P1299.keyPair c (P j) k).2 * P1300.nuisanceWeight P1300.At.now c (P j) k.2
    have hw : 0 ≤ w := by
      have hP0 : 0 < P j := by linarith [hP1 j]
      have := P1298.peelingTime_pos (hP1 j)
      have h1 : 0 ≤ P1299.std (P1299.keyPair c (P j) k).2 := (Real.exp_pos _).le
      have h2 : 0 ≤ P1300.nuisanceWeight P1300.At.now c (P j) k.2 := by
        unfold P1300.nuisanceWeight P1300.nuisanceScale; positivity
      exact mul_nonneg h1 h2
    have hh := heat_pos c s
    have hhH : heat c s < H := hV2
    have v1 : |heat c s / N - heat c s / T'| ≤ δ := by
      have e1 : heat c s / N - heat c s / T' = heat c s * (T' - N) / (N * T') := by
        field_simp
      have e2 : 0 < N * T' := mul_pos hNpos b1
      rw [e1, abs_div, abs_of_pos e2, div_le_iff₀ e2, abs_mul, abs_of_pos hh, abs_sub_comm]
      calc _ ≤ H * (3 * τ) := by gcongr
        _ ≤ τ * (4 * H) := by nlinarith
        _ ≤ _ := hτ2
        _ ≤ _ := by gcongr
    change |(nuisanceLaw c (P j) k.1).real {k.2} - heat c s / T' * w| ≤ δ * w
    rw [hatom]
    change |heat c s / N * w - heat c s / T' * w| ≤ δ * w
    rw [← sub_mul, abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right v1 hw

#print axioms Gap4_of

end CriticalFK.P1754
