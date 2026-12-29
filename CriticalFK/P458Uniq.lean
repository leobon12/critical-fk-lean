import CriticalFK.P458Law

/-! P458, part 11: the law of a canonical family is determined by the kernels up to a constant factor: `Q12_unique`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P458
open S42 S41

variable {ι Ω Ω' : Type} [Fintype ι] [MeasurableSpace Ω] [MeasurableSpace Ω'] {n1 n3 n1' n3' : ℝ → ℝ → ℝ≥0∞} {c c' : ℝ}
  {Q B Q' B' : ℝ × ℝ → Measure OChain} {J : Measure Ω} {J' : Measure Ω'}
  {a : ι → Ω → ℝ} {T : Ω → ℝ} {N : ι → Ω → Nest} {a' : ι → Ω' → ℝ} {T' : Ω' → ℝ} {N' : ι → Ω' → Nest}

/-- Integrals of a function of variables whose laws are proportional. -/
theorem lint_of_law {X : Type} [MeasurableSpace X] {y : Ω → X} {y' : Ω' → X} {k : ℝ≥0∞} (hy : AEMeasurable y J) (hy' : AEMeasurable y' J')
    (h : J'.map y' = k • J.map y) {g : X → ℝ≥0∞} (hg : Measurable g) : ∫⁻ ω, g (y' ω) ∂J' = k * ∫⁻ ω, g (y ω) ∂J := by
  rw [← lintegral_map' hg.aemeasurable hy', h, lintegral_smul_measure, lintegral_map' hg.aemeasurable hy, smul_eq_mul]

theorem aem_root (F : Family n1 Q B J a T N) : AEMeasurable (fun ω => (stt a T ω, fun i => (N i ω).row [])) J := by
  have m : Measurable fun x : Smp ι => ((x.1, fun i => (x.2 i).row []) : ((ι → ℝ) × ℝ) × (ι → LChain)) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun i => meas_smp_row i [])
  exact m.comp_aemeasurable (fam_sm F)

/-- **The starts and the chains at the root.** -/
theorem law_root (H : Masses n1 n3 c) (H' : Masses n1' n3' c') (hQ : IsChainKernel n1 n3 Q) (hQ' : IsChainKernel n1' n3' Q')
    (F : Family n1 Q B J a T N) (F' : Family n1' Q' B' J' a' T' N') (hc : ∀ᵐ ω ∂J, ∀ i, Canonical (N i ω)) (hc' : ∀ᵐ ω ∂J', ∀ i, Canonical (N' i ω))
    {κ : ℝ≥0∞} (h0 : κ ≠ 0) (h1 : κ ≠ ⊤) (hn : ∀ᵐ p ∂volume.restrict quadrant, n1' p.1 p.2 = κ * n1 p.1 p.2)
    (hK : ∀ᵐ p ∂volume.restrict quadrant, Q' p = Q p) : ∃ k : ℝ≥0∞, 0 < k ∧ k < ⊤ ∧
      J'.map (fun ω => (stt a' T' ω, fun i => (N' i ω).row [])) = k • J.map (fun ω => (stt a T ω, fun i => (N i ω).row [])) := by
  obtain ⟨u, u0, u1, hu⟩ := F.root
  obtain ⟨u', u0', u1', hu'⟩ := F'.root
  have q0 : κ ^ Fintype.card ι ≠ 0 := pow_ne_zero _ h0
  have q1 : κ ^ Fintype.card ι ≠ ⊤ := ENNReal.pow_ne_top h1
  refine ⟨u' * κ ^ Fintype.card ι * u⁻¹, ?_, ?_, ?_⟩
  · exact ENNReal.mul_pos (mul_ne_zero u0'.ne' q0) (ENNReal.inv_ne_zero.2 u1.ne)
  · exact ENNReal.mul_lt_top (ENNReal.mul_lt_top u1' q1.lt_top) (ENNReal.inv_lt_top.2 u0)
  refine law_ext (aem_root F) (aem_root F') (sf_stt H' hQ' F') fun D S C hD hC => ?_
  rw [root_formula hc hu S hD hC, root_formula hc' hu' S hD hC, ← mul_assoc, mul_assoc _ _ u, ENNReal.inv_mul_cancel u0.ne' u1.ne, mul_one, mul_assoc]
  congr 1
  have h2 := Measure.ae_ae_of_ae_prod (base_ae (ι := ι) (hn.and hK))
  rw [← lintegral_const_mul' _ _ q1]
  refine lintegral_congr_ae (h2.mono fun x hx => ?_)
  show _ = _ * _
  rw [← lintegral_const_mul' _ _ q1]
  refine lintegral_congr_ae (hx.mono fun t ht => ?_)
  show _ * _ = _ * (_ * _)
  have h3 : ∀ i, n1' (x i) t * ∫⁻ y, rtest S C i y ∂Q' (x i, t) = κ * (n1 (x i) t * ∫⁻ y, rtest S C i y ∂Q (x i, t)) := fun i => by
    have h4 := ht i
    rw [show n1' (x i) t = κ * n1 (x i) t from h4.1, show Q' (x i, t) = Q (x i, t) from h4.2, mul_assoc]
  simp only [h3]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  ring

/-- **All levels.** -/
theorem law_level (H' : Masses n1' n3' c') (hQ' : IsChainKernel n1' n3' Q') (hB : IsBeadKernel n3 B)
    (F : Family n1 Q B J a T N) (F' : Family n1' Q' B' J' a' T' N') (hc : ∀ᵐ ω ∂J, ∀ i, Canonical (N i ω)) (hc' : ∀ᵐ ω ∂J', ∀ i, Canonical (N' i ω))
    (hK : ∀ᵐ ω ∂J', ∀ i m τ p, N' i ω (m :: τ) = some p → B' p.2 = B p.2) {k : ℝ≥0∞}
    (h : J'.map (fun ω => (stt a' T' ω, fun i => (N' i ω).row [])) = k • J.map (fun ω => (stt a T ω, fun i => (N i ω).row []))) (n : ℕ) :
    J'.map (lv (n + 1) a' T' N') = k • J.map (lv (n + 1) a T N) := by
  induction n with
  | zero =>
    have h1 := congrArg (Measure.map glue1) h
    rw [Measure.map_smul _ meas_glue1.aemeasurable, AEMeasurable.map_map_of_aemeasurable meas_glue1.aemeasurable (aem_root F),
      AEMeasurable.map_map_of_aemeasurable meas_glue1.aemeasurable (aem_root F')] at h1
    rw [← Measure.map_congr (glue1_eq F), ← Measure.map_congr (glue1_eq F')]
    exact h1
  | succ n ih =>
    have m : Measurable fun x : Smp ι => (((x.1, fun i => (x.2 i).upToLevel (n + 1)), fun r => (x.2 r.1).row r.2.1) : Smp ι × (Nod ι n → LChain)) :=
      (measurable_fst.prodMk (measurable_pi_iff.2 fun i => (meas_upLevel _).comp ((measurable_pi_apply i).comp measurable_snd))).prodMk
        (measurable_pi_iff.2 fun r => meas_smp_row r.1 r.2.1)
    have m1 : AEMeasurable (fun ω => (lv (n + 1) a T N ω, fun r : Nod ι n => (N r.1 ω).row r.2.1)) J := m.comp_aemeasurable (fam_sm F)
    have m2 : AEMeasurable (fun ω => (lv (n + 1) a' T' N' ω, fun r : Nod ι n => (N' r.1 ω).row r.2.1)) J' := m.comp_aemeasurable (fam_sm F')
    have h1 := law_ext m1 m2 (k := k) (sf_lv H' hQ' F' (n + 1)) fun D S C hD hC => by
      rw [step_formula F hc S hD hC, step_formula F' hc' S hD hC,
        ← lint_of_law (aem_lv F (n + 1)) (aem_lv F' (n + 1)) ih (meas_nxt hB.meas S hD hC)]
      refine lintegral_congr_ae (hK.mono fun ω hω => ?_)
      show _ * _ = _ * _
      congr 1
      refine Finset.prod_congr rfl fun r _ => ?_
      have up : (lv (n + 1) a' T' N' ω).2 r.1 r.2.1 = N' r.1 ω r.2.1 := ite_eq_left r.2.2.le
      rw [up]
      cases h3 : N' r.1 ω r.2.1 with
      | none => rfl
      | some p =>
        obtain ⟨i, σ, hσ⟩ := r
        cases σ with
        | nil => simp at hσ
        | cons j τ =>
          have h4 : B' p.2 = B p.2 := hω i j τ p h3
          simp only [Option.elim_some, h4]
    have h2 := congrArg (Measure.map glue2) h1
    rw [Measure.map_smul _ meas_glue2.aemeasurable, AEMeasurable.map_map_of_aemeasurable meas_glue2.aemeasurable m1,
      AEMeasurable.map_map_of_aemeasurable meas_glue2.aemeasurable m2] at h2
    have e1 : (glue2 ∘ fun ω => (lv (n + 1) a T N ω, fun r : Nod ι n => (N r.1 ω).row r.2.1)) = lv (n + 2) a T N := funext glue2_eq
    have e2 : (glue2 ∘ fun ω => (lv (n + 1) a' T' N' ω, fun r : Nod ι n => (N' r.1 ω).row r.2.1)) = lv (n + 2) a' T' N' := funext glue2_eq
    rw [e1, e2] at h2
    exact h2

/-- **The whole law.** -/
theorem law_all (H' : Masses n1' n3' c') (hQ' : IsChainKernel n1' n3' Q') (F : Family n1 Q B J a T N) (F' : Family n1' Q' B' J' a' T' N')
    {k : ℝ≥0∞} (h : ∀ n, J'.map (lv (n + 1) a' T' N') = k • J.map (lv (n + 1) a T N)) : J'.map (smp a' T' N') = k • J.map (smp a T N) := by
  have m : Measurable fun x : Smp ι => ((x.1, fun r => x.2 r.1 r.2) : ((ι → ℝ) × ℝ) × (ι × List ℕ → Option (ℝ × (ℝ × ℝ)))) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun r => meas_smp_node r.1 r.2)
  have m1 : AEMeasurable (fun ω => (stt a T ω, fun r : ι × List ℕ => N r.1 ω r.2)) J := m.comp_aemeasurable (fam_sm F)
  have m2 : AEMeasurable (fun ω => (stt a' T' ω, fun r : ι × List ℕ => N' r.1 ω r.2)) J' := m.comp_aemeasurable (fam_sm F')
  have h1 := law_ext m1 m2 (k := k) (sf_stt H' hQ' F') fun D S C hD hC => by
    let n := S.sup fun r => r.2.length
    let g : Smp ι → ℝ≥0∞ := fun x => D.indicator 1 x.1 * ∏ r ∈ S, (C r).indicator 1 (x.2 r.1 r.2)
    have mg : Measurable g := ((measurable_one.indicator hD).comp measurable_fst).mul
      (Finset.measurable_fun_prod _ fun r _ => (measurable_one.indicator (hC r)).comp (meas_smp_node r.1 r.2))
    have e : ∀ {Ω : Type} (a : ι → Ω → ℝ) (T : Ω → ℝ) (N : ι → Ω → Nest) (ω : Ω),
        D.indicator 1 (stt a T ω) * ∏ r ∈ S, (C r).indicator 1 (N r.1 ω r.2) = g (lv (n + 1) a T N ω) := fun a T N ω => by
      show _ * _ = _ * _
      congr 1
      refine Finset.prod_congr rfl fun r hr => ?_
      have h2 : r.2.length ≤ n := Finset.le_sup (f := fun r : ι × List ℕ => r.2.length) hr
      have h3 : (lv (n + 1) a T N ω).2 r.1 r.2 = N r.1 ω r.2 := ite_eq_left (by omega)
      rw [h3]
    simp only [e]
    exact lint_of_law (aem_lv F _) (aem_lv F' _) (h n) mg
  have mc : Measurable fun q : ((ι → ℝ) × ℝ) × (ι × List ℕ → Option (ℝ × (ℝ × ℝ))) => ((q.1, fun i σ => q.2 (i, σ)) : Smp ι) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun σ => (measurable_pi_apply (i, σ)).comp measurable_snd)
  have h2 := congrArg (Measure.map fun q : ((ι → ℝ) × ℝ) × (ι × List ℕ → Option (ℝ × (ℝ × ℝ))) => ((q.1, fun i σ => q.2 (i, σ)) : Smp ι)) h1
  rw [Measure.map_smul _ mc.aemeasurable, AEMeasurable.map_map_of_aemeasurable mc.aemeasurable m1,
    AEMeasurable.map_map_of_aemeasurable mc.aemeasurable m2] at h2
  exact h2

theorem Q12_unique_of (h1 : CriticalFK.S42.Q10_masses) (h2 : CriticalFK.S42.Q10_kernels) : CriticalFK.S42.Q12_unique := by
  intro ι Ω Ω' _ _ _ n1 n3 n1' n3' c c' Q B Q' B' J J' a T N a' T' N' _ H H' hQ hB hQ' hB' F F' hc hc'
  obtain ⟨k₀, k0, -, hm⟩ := h1 n1 n3 n1' n3' c c' H H'
  have hK := h2 n1 n3 n1' n3' c c' Q Q' B B' H H' hQ hQ' hB hB'
  obtain ⟨k, p0, p1, hk⟩ := law_root H H' hQ hQ' F F' hc hc' (κ := ENNReal.ofReal k₀⁻¹) (ENNReal.ofReal_pos.2 (inv_pos.2 k0)).ne'
    ENNReal.ofReal_ne_top (hm.mono fun p hp => hp.2) (hK.mono fun p hp => hp.1)
  have hb : ∀ᵐ p ∂beadM n3', p ∈ {p | B' p = B p} := (withDensity_absolutelyContinuous _ _).ae_le (hK.mono fun p hp => hp.2)
  exact ⟨k, p0, p1, law_all H' hQ' F F' (law_level H' hQ' hB F F' hc hc' (beads_in H' hQ' hB' F' hb) hk)⟩

end CriticalFK.P458
