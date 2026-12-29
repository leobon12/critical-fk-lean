import CriticalFK.P1754Total
import CriticalFK.P1405Main

/-! P1754: for usual blocks the whole scaled nuisance mass is close to the cutoff limit, at a cutoff
level which grows slowly with the scale. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1754
open I01 P1298 P1429 P1428

variable (c : FiniteChartCode)

/-- Whole scaled mass of the nuisance stage. -/
def whole (P : ℝ) (a : BlockAtoms c) : ℝ :=
  (completionScale c P * ∑' n, nuisanceMass c P a n).toReal

/-- The cutoff mass and the losses cover the whole mass. -/
theorem whole_le (m : ℕ) (P : ℝ) (hP : 1 < P) (a : BlockAtoms c) :
    completionScale c P * ∑' n, nuisanceMass c P a n ≤ scaledNuisance c m P a univ +
      ∑ i : P1431.FreeSweep c, P1405.eventTotal c P a i.1 (P1405.touched m (F05.peelingTime P)) := by
  refine le_trans ?_ (add_le_add le_rfl (P1405.loss_bound c m P hP a))
  have hcut := (recordCut_continuous c m).measurable
  have e : scaledNuisance c m P a univ = completionScale c P *
      ∫⁻ n, ENNReal.ofReal (recordCut c m (nuisanceRecord c P n))
        ∂S13.atomicLaw (nuisanceMass c P a) := by
    rw [scaledNuisance, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_map hcut.ennreal_ofReal (nuisanceRecord_measurable c P), lintegral_smul_measure,
      smul_eq_mul]
  rw [e, ← mul_add, ← lintegral_add_left (measurable_of_countable _), ← P309.atomicLaw_univ,
    ← lintegral_one]
  refine mul_le_mul_right (lintegral_mono fun n => ?_) _
  have h := recordCut_mem c m (nuisanceRecord c P n)
  simp only
  rw [← ENNReal.ofReal_add h.1 (by linarith [h.2]), add_sub_cancel, ENNReal.ofReal_one]

variable {c}

/-- The cutoff masses are uniformly close to their limits. -/
theorem uniform_mass {r : ℕ} {L : (Fin r → ℝ) →ₗ[ℝ] (Fin c.firsts → ℝ)} {A} (hF : IsFibre c L A)
    (P : ℕ → ℝ) (hP : Tendsto P atTop atTop) (m : ℕ) (R ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ j in atTop, ∀ a ∈ supported c, (∀ b i, |rowsOf c (P j) a b i| ≤ R) →
      discrepancySize c (P j) a ≤ η →
      |(scaledNuisance c m (P j) a).real univ -
        (lowMass c L m (A (flatReal c (rowsOf c (P j) a)))).toReal| ≤ ε := by
  by_contra hn
  push Not at hn
  have hp : ∀ n : ℕ, ∃ j, (n : ℝ) ≤ P j ∧ 1 < P j ∧ ∃ a ∈ supported c,
      (∀ b i, |rowsOf c (P j) a b i| ≤ R) ∧ discrepancySize c (P j) a ≤ 1 / ((n : ℝ) + 1) ∧
      ε < |(scaledNuisance c m (P j) a).real univ -
        (lowMass c L m (A (flatReal c (rowsOf c (P j) a)))).toReal| := by
    intro n
    have h1 := (hn (1 / ((n : ℝ) + 1)) (by positivity)).and_eventually
      ((hP.eventually_ge_atTop (n : ℝ)).and (hP.eventually_gt_atTop 1))
    obtain ⟨j, ⟨a, h2, h3, h4, h5⟩, h6, h7⟩ := h1.exists
    exact ⟨j, h6, h7, a, h2, h3, h4, h5⟩
  choose j hj1 hj2 a ha haR had hae using hp
  have hPt : Tendsto (fun n => P (j n)) atTop atTop :=
    tendsto_atTop_mono hj1 tendsto_natCast_atTop_atTop
  let S : Set (RowNumbers c) := Set.pi univ fun _ => Set.pi univ fun _ => Icc (-R) R
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hin : ∀ n, rowsOf c (P (j n)) (a n) ∈ S := fun n b _ i _ => abs_le.1 (haR n b i)
  obtain ⟨y, -, φ, hφ, hy⟩ := hS.tendsto_subseq hin
  have hsmall := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h1 := hF.lim m (fun k => P (j (φ k))) (fun k => a (φ k)) y (fun k => hj2 _)
    (hPt.comp hφ.tendsto_atTop) (fun k => ha _)
    (squeeze_zero (fun k => discrepancySize_nonneg c _ _) (fun k => had (φ k))
      (hsmall.comp hφ.tendsto_atTop)) hy
  have h2 : Continuous fun y => (lowMass c L m (A (flatReal c y))).toReal :=
    (low_continuous c L hF.inj m).comp
      (A.continuous_of_finiteDimensional.comp (flatReal_continuous c))
  have h3 := (h1.sub ((h2.tendsto y).comp hy)).abs
  rw [sub_self, abs_zero] at h3
  obtain ⟨k, hk⟩ := (h3.eventually (gt_mem_nhds hε)).exists
  exact absurd hk (not_lt.2 (hae (φ k)).le)

/-- A slowly growing level at which statements for every fixed level hold. -/
theorem diagonal (Q : ℕ → ℕ → Prop) (h : ∀ l, ∀ᶠ j in atTop, Q l j) :
    ∃ n : ℕ → ℕ, Tendsto n atTop atTop ∧ ∀ᶠ j in atTop, Q (n j) j := by
  choose J hJ using fun l => eventually_atTop.1 (h l)
  let R : ℕ → ℕ → Prop := fun j l => ∀ i ≤ l, J i ≤ j
  refine ⟨fun j => Nat.findGreatest (R j) j, tendsto_atTop.2 fun l => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (l + ∑ i ∈ Finset.range (l + 1), J i)] with j hj
    refine Nat.le_findGreatest (by omega) fun i hi => ?_
    have : J i ≤ ∑ i ∈ Finset.range (l + 1), J i := Finset.single_le_sum (f := J)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
    omega
  · filter_upwards [eventually_ge_atTop (J 0)] with j hj
    have h0 : R j 0 := fun i hi => by rw [Nat.le_zero.1 hi]; exact hj
    exact hJ _ j (Nat.findGreatest_spec (P := R j) (Nat.zero_le j) h0 _ le_rfl)

/-- **Usual blocks.** The sets G j have almost full mass; on them the whole mass is close to the cutoff
limit at level m j, where m j tends to infinity. -/
theorem usual_blocks (hc : c.Separable) {r : ℕ} {L : (Fin r → ℝ) →ₗ[ℝ] (Fin c.firsts → ℝ)} {A}
    (hF : IsFibre c L A) (P : ℕ → ℝ) (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop) :
    ∃ (G : ℕ → Set (BlockAtoms c)) (m : ℕ → ℕ) (e : ℕ → ℝ), Tendsto m atTop atTop ∧
      Tendsto e atTop (𝓝 0) ∧
      Tendsto (fun j => (Measure.pi fun b => referenceBlockLaw c b (P j)) (G j)ᶜ) atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, ∀ a ∈ G j, a ∈ supported c → discrepancySize c (P j) a ≤ e j ∧
        ((∀ b i, |rowsOf c (P j) a b i| ≤ (m j : ℝ)) →
          |whole c (P j) a - (lowMass c L (m j) (A (flatReal c (rowsOf c (P j) a)))).toReal| ≤ e j) := by
  let F : ℝ := Fintype.card (P1431.FreeSweep c)
  have hF0 : 0 ≤ F := by positivity
  have hpos : ∀ l : ℕ, 0 < 1 / ((l : ℝ) + 1) := fun l => by positivity
  choose M P₀ hM using fun (l : ℕ) (i : P1431.FreeSweep c) =>
    P1405.loss_small c hc i.1 i.2 _ (hpos l)
  let μ : ℕ → ℕ := fun l => l + ∑ i, M l i
  have hμ : ∀ l i, M l i ≤ μ l := fun l i => (Finset.single_le_sum (f := M l)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (Nat.le_add_left _ _)
  choose η hη hu using fun l : ℕ => uniform_mass hF P hP (μ l) (μ l : ℝ) _ (hpos l)
  let κ : ℕ → ℝ := fun l => min (η l) (1 / ((l : ℝ) + 1))
  have hκ : ∀ l, 0 < κ l := fun l => lt_min (hη l) (hpos l)
  let E : ℕ → ℕ → Set (BlockAtoms c) := fun l j => {a | discrepancySize c (P j) a < κ l ∧
    ∀ i : P1431.FreeSweep c, P1405.eventTotal c (P j) a i.1
      (P1405.touched (μ l) (F05.peelingTime (P j))) < ENNReal.ofReal (1 / ((l : ℝ) + 1))}
  let Q : ℕ → ℕ → Prop := fun l j =>
    (Measure.pi fun b => referenceBlockLaw c b (P j)) (E l j)ᶜ ≤
      ENNReal.ofReal ((1 + F) * (1 / ((l : ℝ) + 1))) ∧
    ∀ a ∈ supported c, (∀ b i, |rowsOf c (P j) a b i| ≤ (μ l : ℝ)) →
      discrepancySize c (P j) a ≤ η l →
      |(scaledNuisance c (μ l) (P j) a).real univ -
        (lowMass c L (μ l) (A (flatReal c (rowsOf c (P j) a)))).toReal| ≤ 1 / ((l : ℝ) + 1)
  have hQ : ∀ l, ∀ᶠ j in atTop, Q l j := by
    intro l
    have hd := (ENNReal.tendsto_nhds_zero.1 ((discrepancy_vanishes c _ (hκ l)).comp hP))
      (ENNReal.ofReal (1 / ((l : ℝ) + 1))) (ENNReal.ofReal_pos.2 (hpos l))
    have hp0 : ∀ᶠ j in atTop, ∀ i, P₀ l i ≤ P j :=
      eventually_all.2 fun i => hP.eventually_ge_atTop (P₀ l i)
    filter_upwards [hu l, hd, hp0] with j h1 h2 h3
    refine ⟨?_, h1⟩
    let V : P1431.FreeSweep c → Set (BlockAtoms c) := fun i =>
      {a | ENNReal.ofReal (1 / ((l : ℝ) + 1)) ≤ P1405.eventTotal c (P j) a i.1
        (P1405.touched (μ l) (F05.peelingTime (P j)))}
    have hsub : (E l j)ᶜ ⊆ {a | κ l ≤ discrepancySize c (P j) a} ∪ ⋃ i, V i := by
      intro a ha
      by_contra hn
      simp only [mem_union, mem_iUnion, not_or, not_exists, V, mem_ofPred_eq, not_le] at hn
      exact ha hn
    have h4 : (Measure.pi fun b => referenceBlockLaw c b (P j)) (⋃ i, V i) ≤
        ENNReal.ofReal (F * (1 / ((l : ℝ) + 1))) := by
      refine (measure_iUnion_le _).trans ?_
      rw [tsum_fintype]
      refine (Finset.sum_le_sum fun i _ => hM l i (μ l) (hμ l i) (P j) (h3 i) (hP1 j)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.ofReal_mul hF0,
        ENNReal.ofReal_natCast]
    refine (measure_mono hsub).trans ((measure_union_le _ _).trans ((add_le_add h2 h4).trans ?_))
    rw [← ENNReal.ofReal_add (hpos l).le (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  obtain ⟨n, hn, hQn⟩ := diagonal Q hQ
  have hsmall : Tendsto (fun j => 1 / ((n j : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hn
  have he : Tendsto (fun j => (1 + F) * (1 / ((n j : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using hsmall.const_mul (1 + F)
  refine ⟨fun j => E (n j) j, fun j => μ (n j), fun j => (1 + F) * (1 / ((n j : ℝ) + 1)),
    tendsto_atTop_mono (fun j => Nat.le_add_right _ _) hn, he, ?_, ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal he) (.of_forall fun _ => zero_le)
      (hQn.mono fun j hj => hj.1)
  · filter_upwards [hQn] with j hj a ha hs
    set l := n j
    have hl := hpos l
    have q0 : 1 / ((l : ℝ) + 1) ≤ (1 + F) * (1 / ((l : ℝ) + 1)) :=
      le_mul_of_one_le_left hl.le (by linarith)
    refine ⟨(ha.1.le.trans (min_le_right _ _)).trans q0, fun hR => ?_⟩
    have h1 := hj.2 a hs hR (ha.1.le.trans (min_le_left _ _))
    obtain ⟨t0, t1, -⟩ := nuisance_total c hc (P j) (hP1 j) a hs
    rw [P309.atomicLaw_univ] at t1
    have hN : completionScale c (P j) * ∑' n, nuisanceMass c (P j) a n ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top t1
    have h2 := scaled_mass_le c (μ l) (P j) a
    have hS := ne_top_of_le_ne_top hN h2
    have h3 : (scaledNuisance c (μ l) (P j) a).real univ ≤ whole c (P j) a := ENNReal.toReal_mono hN h2
    have h4 : whole c (P j) a ≤ (scaledNuisance c (μ l) (P j) a).real univ +
        F * (1 / ((l : ℝ) + 1)) := by
      have h5 := (whole_le c (μ l) (P j) (hP1 j) a).trans (add_le_add le_rfl
        (Finset.sum_le_sum fun i _ => (ha.2 i).le))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)] at h5
      have h6 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hS, ENNReal.ofReal_ne_top⟩) h5
      rwa [ENNReal.toReal_add hS ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)] at h6
    have h7 := abs_le.1 h1
    have h8 : 0 ≤ F * (1 / ((l : ℝ) + 1)) := by positivity
    have h9 : (1 + F) * (1 / ((l : ℝ) + 1)) = 1 / ((l : ℝ) + 1) + F * (1 / ((l : ℝ) + 1)) := by ring
    rw [h9]
    exact abs_le.2 ⟨by linarith [h7.1], by linarith [h7.2]⟩

end CriticalFK.P1754
