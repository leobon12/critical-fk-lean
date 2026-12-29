import CriticalFK.P1299Average

/-! The convergence theorem: the laws of (x,z) have asymptotically Gaussian fibres. -/
noncomputable section
open Set MeasureTheory Filter Topology
namespace CriticalFK.P1299

variable {ι : Type} [Fintype ι] {X : Type} [TopologicalSpace X] [MeasurableSpace X]
  [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
theorem cutoff_continuous {s : X → ι → ℝ} (hs : Continuous s) (K : ℝ) :
    Continuous (cutoff s K) := by
  unfold cutoff
  exact continuous_finsetProd _ fun i _ => (step_continuous K).comp ((continuous_apply i).comp hs)

theorem gapAt_measurable {s : X → ι → ℝ} (hs : Continuous s) (K : ℝ)
    {g : X × (ι → ℝ) → ℝ} (hg : Continuous g) :
    Measurable fun w : (ι → ℝ) × (X × (ι → ℝ)) => gapAt s K g w.1 w.2 := by
  have h1 : Continuous fun w : (ι → ℝ) × (X × (ι → ℝ)) => cutoff s K w.2.1 :=
    (cutoff_continuous hs K).comp (by fun_prop)
  have h2 : Continuous fun w : (ι → ℝ) × (X × (ι → ℝ)) => g (w.2.1, w.2.2 + w.1) :=
    hg.comp (by fun_prop)
  have h3 : Continuous fun w : (ι → ℝ) × (X × (ι → ℝ)) => bump w.2.2 :=
    bump_continuous.comp (by fun_prop)
  have h4 : Continuous fun w : (ι → ℝ) × (X × (ι → ℝ)) => g w.2 := hg.comp continuous_snd
  have h5 : Continuous fun w : (ι → ℝ) × (X × (ι → ℝ)) => bump (w.2.2 - w.1) :=
    bump_continuous.comp (by fun_prop)
  have h6 : Measurable fun w : (ι → ℝ) × (X × (ι → ℝ)) => ratio (s w.2.1) w.1 w.2.2 := by
    unfold ratio
    refine Real.measurable_exp.comp (Measurable.neg (Finset.measurable_fun_sum _ fun i _ => ?_))
    have hsi : Continuous fun w : (ι → ℝ) × (X × (ι → ℝ)) => s w.2.1 i :=
      (continuous_apply i).comp (hs.comp (by fun_prop))
    have hn : Continuous fun w : (ι → ℝ) × (X × (ι → ℝ)) =>
        2 * w.2.2 i * w.1 i + w.1 i ^ 2 := by fun_prop
    exact hn.measurable.div (hsi.measurable.const_mul 4)
  exact (h1.measurable.mul ((h2.measurable.mul h3.measurable).mul h6)).sub
    (h1.measurable.mul (h4.measurable.mul h5.measurable))

variable {s : X → ι → ℝ} {m : ℕ → Measure (X × (ι → ℝ))}

theorem gapAt_nonneg_limit (hs : Continuous s) [∀ j, IsFiniteMeasure (m j)]
    (hQ : ShiftBound s m) {K : ℝ} (hK : 1 ≤ K) {g : X × (ι → ℝ) → ℝ} (hg : Continuous g)
    (h0 : ∀ p, 0 ≤ g p) (h1 : ∀ p, g p ≤ 1) (h : ι → ℝ) :
    Tendsto (fun j => ∫ p, gapAt s K g h p ∂m j) atTop (𝓝 0) := by
  have hK0 : 0 < K := by linarith
  let q : X × (ι → ℝ) → ℝ := fun p => cutoff s K p.1 * (g p * bump (p.2 - h))
  have hgabs : ∀ p, |g p| ≤ 1 := fun p => by rw [abs_of_nonneg (h0 p)]; exact h1 p
  have hqc : Continuous q := ((cutoff_continuous hs K).comp continuous_fst).mul
    (hg.mul (bump_continuous.comp (by fun_prop)))
  have hq0 : ∀ p, 0 ≤ q p := fun p =>
    mul_nonneg (cutoff_nonneg _ _ _) (mul_nonneg (h0 p) (bump_nonneg _))
  have hq1 : ∀ p, q p ≤ 1 := fun p => unit_mul (cutoff_le _ _ _)
    (mul_nonneg (h0 p) (bump_nonneg _)) (unit_mul (h1 p) (bump_nonneg _) (bump_le _))
  have hqs : ∀ p ∉ tube s (2 * K + ‖h‖), q p = 0 := by
    intro p hp
    by_contra hn
    refine hp fun i => ?_
    have a : cutoff s K p.1 ≠ 0 := left_ne_zero_of_mul hn
    have b : bump (p.2 - h) ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hn)
    have c := cutoff_support hK0 a i
    refine ⟨(inv_anti₀ (by positivity) (by linarith [norm_nonneg h])).trans c.1,
      c.2.trans (by linarith [norm_nonneg h]), ?_⟩
    have d := bump_support' b i
    have e := norm_le_pi_norm h i
    rw [Real.norm_eq_abs] at e
    calc |p.2 i| = |(p.2 - h) i + h i| := by simp
      _ ≤ |(p.2 - h) i| + |h i| := abs_add_le _ _
      _ ≤ _ := by linarith
  have hlim := shift_limit hs hQ (by positivity) h hqc hq0 hqs hq1
  refine hlim.congr fun j => ?_
  have hqi : Integrable q (m j) := Integrable.of_bound hqc.measurable.aestronglyMeasurable 1
    (.of_forall fun p => by rw [Real.norm_of_nonneg (hq0 p)]; exact hq1 p)
  have hgi : Integrable (gapAt s K g h) (m j) := Integrable.of_bound
    ((gapAt_measurable hs K hg).comp measurable_prodMk_left).aestronglyMeasurable
    (bound ι K ‖h‖) (.of_forall fun p => gapAt_bound hK hgabs le_rfl p)
  have e : ∀ p : X × (ι → ℝ), q (p.1, p.2 + h) * ratio (s p.1) h p.2 = gapAt s K g h p + q p := by
    intro p
    simp only [q, gapAt, add_sub_cancel_right]
    ring
  simp only [e]
  rw [integral_add hgi hqi, add_sub_cancel_right]

/-- MAIN THEOREM. One-sided shift bounds and compact containment make the fibre law Gaussian
with variances 2 s, in the mean over x and for every bounded continuous test. -/
theorem gaussian_fibres [FirstCountableTopology X] (hs : Continuous s)
    [∀ j, IsFiniteMeasure (m j)] {B : ℝ} (hB : ∀ j, (m j).real univ ≤ B)
    (hT : ∀ ε > 0, ∃ K > 0, ∀ᶠ j in atTop, (m j).real (tube s K)ᶜ ≤ ε)
    (hQ : ShiftBound s m) {f : X × (ι → ℝ) → ℝ} (hf : Continuous f)
    (h0 : ∀ p, 0 ≤ f p) (h1 : ∀ p, f p ≤ 1) :
    Tendsto (fun j => ∫ p, (f p - mean (s p.1) fun z => f (p.1, z)) ∂m j) atTop (𝓝 0) := by
  have hB0 : 0 ≤ B := measureReal_nonneg.trans (hB 0)
  have hfabs : ∀ p, |f p| ≤ 1 := fun p => by rw [abs_of_nonneg (h0 p)]; exact h1 p
  let f' : X × (ι → ℝ) → ℝ := fun p => mean (s p.1) fun z => f (p.1, z)
  have hf' : Continuous f' := (mean_continuous hs hf hfabs).comp continuous_fst
  have h0' : ∀ p, 0 ≤ f' p := fun p => mul_nonneg (inv_nonneg.2 stdMass_pos.le)
    (integral_nonneg fun ξ => mul_nonneg (h0 _) (std_pos ξ).le)
  have h1' : ∀ p, f' p ≤ 1 := fun p =>
    (le_abs_self _).trans (mean_abs_le _ fun z => hfabs _)
  let g : X × (ι → ℝ) → ℝ := fun p => f p - f' p
  have hg : Continuous g := hf.sub hf'
  have hgb : ∀ p, |g p| ≤ 1 := fun p => abs_sub_le_iff.2
    ⟨by linarith [h1 p, h0' p], by linarith [h1' p, h0 p]⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hc := bumpMass_pos (ι := ι)
  obtain ⟨K₁, hK₁, hT₁⟩ := hT (ε / 3) (by positivity)
  let K := max K₁ 1
  have hK : 1 ≤ K := le_max_right _ _
  have hK0 : 0 < K := by linarith
  let E : ℝ := Real.exp (Fintype.card ι * (2 * K))
  have hE : 0 < E := Real.exp_pos _
  let τ : ℝ := ε * bumpMass ι / (3 * (E * (B + 1)))
  have hτ : 0 < τ := by positivity
  obtain ⟨R₀, hR₀⟩ := tail_small (ι := ι) (K := 2 * K) (by positivity) hτ
  let R := max (R₀ + 1) (K + 1)
  have hR1 : K + 1 ≤ R := le_max_right _ _
  have hR2 : R₀ ≤ R - 1 := by have := le_max_left (R₀ + 1) (K + 1); linarith
  let V : Measure (ι → ℝ) := volume.restrict (Metric.closedBall 0 R)
  have hV : IsFiniteMeasure V := ⟨by
    rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  have hhV : ∀ᵐ h ∂V, ‖h‖ ≤ R :=
    (ae_restrict_mem Metric.isClosed_closedBall.measurableSet).mono fun h hh =>
      mem_closedBall_zero_iff.1 hh
  have hgm := gapAt_measurable hs K hg
  -- the limit for one shift
  have L1 : ∀ h, Tendsto (fun j => ∫ p, gapAt s K g h p ∂m j) atTop (𝓝 0) := by
    intro h
    have a := (gapAt_nonneg_limit hs hQ hK hf h0 h1 h).sub
      (gapAt_nonneg_limit hs hQ hK hf' h0' h1' h)
    rw [sub_zero] at a
    refine a.congr fun j => ?_
    have i : ∀ {u : X × (ι → ℝ) → ℝ}, Continuous u → (∀ p, |u p| ≤ 1) →
        Integrable (gapAt s K u h) (m j) := fun hu hb => Integrable.of_bound
      ((gapAt_measurable hs K hu).comp measurable_prodMk_left).aestronglyMeasurable
      (bound ι K ‖h‖) (.of_forall fun p => gapAt_bound hK hb le_rfl p)
    rw [← integral_sub (i hf hfabs) (i hf' fun p => by rw [abs_of_nonneg (h0' p)]; exact h1' p)]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [gapAt, g]
    ring
  -- the limit for the average over all shifts
  have L2 : Tendsto (fun j => ∫ h, ∫ p, gapAt s K g h p ∂m j ∂V) atTop (𝓝 0) := by
    have a := tendsto_integral_of_dominated_convergence (μ := V)
      (F := fun j h => ∫ p, gapAt s K g h p ∂m j) (f := fun _ => 0)
      (fun _ => bound ι K R * B)
      (fun j => (hgm.stronglyMeasurable.integral_prod_right (ν := m j)).aestronglyMeasurable)
      (integrable_const _) (fun j => hhV.mono fun h hh => ?_) (.of_forall L1)
    · simpa using a
    · refine (norm_integral_le_of_norm_le_const (.of_forall fun p =>
        gapAt_bound hK hgb hh p)).trans ?_
      exact mul_le_mul_of_nonneg_left (hB j) (by unfold bound; positivity)
  have L3 := (Metric.tendsto_nhds.1 L2) (ε * bumpMass ι / 3) (by positivity)
  filter_upwards [L3, hT₁] with j h3 hT₁
  rw [Real.dist_eq, sub_zero] at h3 ⊢
  -- exchange the integrals
  have hswap : ∫ h, ∫ p, gapAt s K g h p ∂m j ∂V = ∫ p, ∫ h, gapAt s K g h p ∂V ∂m j := by
    refine integral_integral_swap (Integrable.of_bound hgm.aestronglyMeasurable (bound ι K R) ?_)
    have hq : Measure.QuasiMeasurePreserving Prod.fst (V.prod (m j)) V :=
      Measure.quasiMeasurePreserving_fst
    exact (hq.ae hhV).mono fun w hw => gapAt_bound hK hgb hw w.2
  rw [hswap] at h3
  let u : X × (ι → ℝ) → ℝ := fun p => ∫ h, gapAt s K g h p ∂V
  let v : X × (ι → ℝ) → ℝ := fun p => cutoff s K p.1 * (g p * share R p.2)
  have hu : Measurable u :=
    (hgm.stronglyMeasurable.integral_prod_left (μ := V)).measurable
  have huv : ∀ p, |u p + v p| ≤ E * τ := by
    rintro ⟨x, z⟩
    refine gapAt_average hK hgb (hg.comp (Continuous.prodMk_right x)) (fun hsx => ?_)
      (fun s hs hsK => hR₀ _ hR2 s hs hsK) hτ.le z
    have hd := dens_integrable hsx
    have i1 : Integrable fun z => f (x, z) * dens (s x) z :=
      hd.bdd_mul (c := 1) (hf.comp (Continuous.prodMk_right x)).aestronglyMeasurable
        (.of_forall fun z => hfabs _)
    have e1 : ∀ z, g (x, z) * dens (s x) z = f (x, z) * dens (s x) z -
        f' (x, 0) * dens (s x) z := fun z => by simp only [g, f']; ring
    simp only [e1]
    rw [integral_sub i1 (hd.const_mul _), integral_const_mul, integral_dens hsx, sub_self]
  have hsh : Measurable (share (ι := ι) R) := by
    have : Continuous fun w : (ι → ℝ) × (ι → ℝ) => bump (w.2 - w.1) :=
      bump_continuous.comp (by fun_prop)
    exact (this.measurable.stronglyMeasurable.integral_prod_left (μ := V)).measurable
  have hvm : Measurable v := ((cutoff_continuous hs K).measurable.comp measurable_fst).mul
    (hg.measurable.mul (hsh.comp measurable_snd))
  have hvb : ∀ p, |bumpMass ι * g p - v p| ≤ (tube s K₁)ᶜ.indicator (fun _ => bumpMass ι) p := by
    intro p
    have e : bumpMass ι * g p - v p = g p * (bumpMass ι - cutoff s K p.1 * share R p.2) := by
      simp only [v]; ring
    have a0 : 0 ≤ cutoff s K p.1 * share R p.2 :=
      mul_nonneg (cutoff_nonneg _ _ _) (share_nonneg _ _)
    have a1 : cutoff s K p.1 * share R p.2 ≤ bumpMass ι :=
      (mul_le_of_le_one_left (share_nonneg _ _) (cutoff_le _ _ _)).trans (share_le _ _)
    by_cases hp : p ∈ tube s K₁
    · have hp' : p ∈ tube s K := tube_mono s hK₁ (le_max_left _ _) hp
      have b1 : cutoff s K p.1 = 1 := Finset.prod_eq_one fun i _ =>
        step_one hK0 (hp' i).1 (hp' i).2.1
      have b2 : share R p.2 = bumpMass ι := share_eq hR1
        ((pi_norm_le_iff_of_nonneg hK0.le).2 fun i => (hp' i).2.2)
      rw [indicator_of_notMem (notMem_compl_iff.2 hp), e, b1, b2]
      simp
    · rw [indicator_of_mem (mem_compl hp), e, abs_mul, abs_of_nonneg (sub_nonneg.2 a1)]
      calc _ ≤ 1 * (bumpMass ι - cutoff s K p.1 * share R p.2) :=
            mul_le_mul_of_nonneg_right (hgb p) (by linarith)
        _ ≤ _ := by linarith
  have hgi : Integrable g (m j) := Integrable.of_bound hg.measurable.aestronglyMeasurable 1
    (.of_forall hgb)
  have hub : ∀ p, |u p| ≤ E * τ + bumpMass ι + bumpMass ι := fun p => by
    have a := huv p
    have b := hvb p
    have c : (tube s K₁)ᶜ.indicator (fun _ => bumpMass ι) p ≤ bumpMass ι :=
      indicator_le_self' (fun _ _ => hc.le) p
    have d : |bumpMass ι * g p| ≤ bumpMass ι := by
      rw [abs_mul, abs_of_pos hc]; exact mul_le_of_le_one_right hc.le (hgb p)
    have e : u p = (u p + v p) + (bumpMass ι * g p - v p) - bumpMass ι * g p := by ring
    rw [e]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add a ?_)) d)
    exact b.trans c
  have hui : Integrable u (m j) := Integrable.of_bound hu.aestronglyMeasurable _ (.of_forall hub)
  have hvi : Integrable v (m j) := by
    refine Integrable.of_bound hvm.aestronglyMeasurable (E * τ + (E * τ + bumpMass ι + bumpMass ι))
      (.of_forall fun p => ?_)
    have e : v p = (u p + v p) - u p := by ring
    rw [Real.norm_eq_abs, e]
    exact (abs_sub _ _).trans (add_le_add (huv p) (hub p))
  have hmt : MeasurableSet (tube s K₁) := by
    have : tube s K₁ = ⋂ i, {p : X × (ι → ℝ) | K₁⁻¹ ≤ s p.1 i ∧ s p.1 i ≤ K₁ ∧ |p.2 i| ≤ K₁} := by
      ext p; simp [tube]
    rw [this]
    refine MeasurableSet.iInter fun i => ?_
    have hsi : Measurable fun p : X × (ι → ℝ) => s p.1 i :=
      ((continuous_apply i).comp (hs.comp continuous_fst)).measurable
    have hzi : Measurable fun p : X × (ι → ℝ) => |p.2 i| :=
      (continuous_abs.comp ((continuous_apply i).comp continuous_snd)).measurable
    exact (measurableSet_le measurable_const hsi).inter
      ((measurableSet_le hsi measurable_const).inter (measurableSet_le hzi measurable_const))
  -- the three errors
  have I1 : |∫ p, (u p + v p) ∂m j| ≤ E * τ * B := by
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le_const (C := E * τ) (.of_forall huv)).trans
      (mul_le_mul_of_nonneg_left (hB j) (by positivity))
  have I2 : |∫ p, (bumpMass ι * g p - v p) ∂m j| ≤ bumpMass ι * (ε / 3) := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le ((integrable_const (bumpMass ι)).indicator hmt.compl)
      (.of_forall hvb)).trans ?_
    rw [integral_indicator_const _ hmt.compl, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hT₁ hc.le
  have I3 : E * τ * B ≤ ε * bumpMass ι / 3 := by
    have : E * τ * B = ε * bumpMass ι / 3 * (B / (B + 1)) := by
      simp only [τ]; field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).2 (by linarith))
  have e1 : bumpMass ι * ∫ p, g p ∂m j = (∫ p, (bumpMass ι * g p - v p) ∂m j) +
      (∫ p, (u p + v p) ∂m j) - ∫ p, u p ∂m j := by
    rw [integral_sub (hgi.const_mul _) hvi, integral_add hui hvi, integral_const_mul]
    ring
  have e2 : bumpMass ι * |∫ p, g p ∂m j| < bumpMass ι * ε := by
    rw [← abs_of_pos hc, ← abs_mul, abs_of_pos hc, e1]
    calc _ ≤ |∫ p, (bumpMass ι * g p - v p) ∂m j| + |∫ p, (u p + v p) ∂m j| +
          |∫ p, u p ∂m j| := (abs_sub _ _).trans (add_le_add_left (abs_add_le _ _) _)
      _ < bumpMass ι * (ε / 3) + ε * bumpMass ι / 3 + ε * bumpMass ι / 3 :=
          add_lt_add_of_le_of_lt (add_le_add I2 (I1.trans I3)) h3
      _ = _ := by ring
  exact lt_of_mul_lt_mul_left e2 hc.le

#print axioms gaussian_fibres
end CriticalFK.P1299
