import CriticalFK.P100Bessel

/-! Scaling of a branch sample: the path is scaled, and the signs of the excursions are
carried along by a permutation of `ℕ` which depends on the path only. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P100
open CriticalFK.S05

/-! ## Excursions -/

theorem same_symm {w : RadialPath} {s t : ℝ≥0} (h : sameExcursion w s t) : sameExcursion w t s := by
  intro u hu; rw [min_comm, max_comm] at hu; exact h u hu

theorem same_trans {w : RadialPath} {s t r : ℝ≥0} (h : sameExcursion w s t)
    (h' : sameExcursion w t r) : sameExcursion w s r := by
  intro u hu
  by_cases h1 : u ∈ Icc (min s t) (max s t)
  · exact h u h1
  · refine h' u ⟨?_, ?_⟩
    · rcases le_total s t with a | a <;> rcases le_total t r with b | b <;>
        rcases le_total s r with c | c <;>
        simp only [a, b, c, min_eq_left, min_eq_right, max_eq_left, max_eq_right, mem_Icc,
          not_and, not_le] at h1 hu ⊢ <;>
        first
        | exact hu.1
        | exact (h1 hu.1).le
        | exact hu.1.trans' ‹_›
        | exact a.trans hu.1
        | exact b.trans hu.1
        | (by_contra hc; push Not at hc; exact absurd (h1 (by order)) (by order))
        | order
    · rcases le_total s t with a | a <;> rcases le_total t r with b | b <;>
        rcases le_total s r with c | c <;>
        simp only [a, b, c, min_eq_left, min_eq_right, max_eq_left, max_eq_right, mem_Icc,
          not_and, not_le] at h1 hu ⊢ <;>
        first
        | exact hu.2
        | order
        | (by_contra hc; push Not at hc; exact absurd (h1 (by order)) (by order))

theorem same_self {w : RadialPath} {t : ℝ≥0} (h : 0 < w t) : sameExcursion w t t := by
  intro u hu; simp only [min_self, max_self, Icc_self, mem_singleton_iff] at hu; rwa [hu]

theorem same_pos {w : RadialPath} {s t : ℝ≥0} (h : sameExcursion w s t) : 0 < w s ∧ 0 < w t :=
  ⟨h s ⟨min_le_left _ _, le_max_left _ _⟩, h t ⟨min_le_right _ _, le_max_right _ _⟩⟩

theorem rational_cofinal (q : ℚ) : rationalTime (Encodable.encode q) = Real.toNNReal (q : ℝ) := by
  simp [rationalTime]

/-- a rational time in the excursion of `t` -/
theorem exists_index {w : RadialPath} {t : ℝ≥0} (h : 0 < w t) :
    ∃ n, sameExcursion w (rationalTime n) t := by
  have ho : ∀ᶠ u in 𝓝 t, 0 < w u := w.continuous.continuousAt.eventually (lt_mem_nhds h)
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 ho
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (t : ℝ) < t + ε by linarith)
  have hq : (0 : ℝ) ≤ q := t.2.trans h1.le
  refine ⟨Encodable.encode q, ?_⟩
  rw [rational_cofinal]
  intro u hu
  have e : ((Real.toNNReal (q : ℝ) : ℝ≥0) : ℝ) = q := Real.coe_toNNReal _ hq
  have hle : t ≤ Real.toNNReal (q : ℝ) := by
    rw [← NNReal.coe_le_coe, e]; exact h1.le
  rw [min_eq_right hle, max_eq_left hle] at hu
  refine hb ?_
  have a1 : (t : ℝ) ≤ u := NNReal.coe_le_coe.2 hu.1
  have a2 : (u : ℝ) ≤ q := by rw [← e]; exact NNReal.coe_le_coe.2 hu.2
  rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]; linarith

theorem index_spec {w : RadialPath} {t : ℝ≥0} (h : 0 < w t) :
    sameExcursion w (rationalTime (excursionIndex w t)) t := by
  have hx := exists_index h
  unfold excursionIndex
  rw [dite_eq_left hx]
  exact Nat.find_spec hx

theorem index_congr {w : RadialPath} {s t : ℝ≥0} (h : sameExcursion w s t) :
    excursionIndex w s = excursionIndex w t := by
  have a : (fun n => sameExcursion w (rationalTime n) s) =
      fun n => sameExcursion w (rationalTime n) t :=
    funext fun n => propext ⟨fun k => same_trans k h, fun k => same_trans k (same_symm h)⟩
  have e : ∀ {p q : ℕ → Prop}, p = q → (if k : ∃ n, p n then Nat.find k else 0) =
      if k : ∃ n, q n then Nat.find k else 0 := by rintro p _ rfl; rfl
  exact e a

/-- the numbers which are the index of an excursion -/
def Ex (w : RadialPath) (n : ℕ) : Prop :=
  0 < w (rationalTime n) ∧ excursionIndex w (rationalTime n) = n

theorem index_mem {w : RadialPath} {t : ℝ≥0} (h : 0 < w t) : Ex w (excursionIndex w t) :=
  ⟨(same_pos (index_spec h)).1, index_congr (index_spec h)⟩

theorem infinite_compl {w : RadialPath} (h0 : w 0 = 0) : Infinite {n // ¬ Ex w n} := by
  let f : ℕ → {n // ¬ Ex w n} := fun k => ⟨Encodable.encode (-(k : ℚ)), fun h => by
    have := h.1
    rw [rational_cofinal, Real.toNNReal_of_nonpos (by push_cast; simp), h0] at this
    exact lt_irrefl _ this⟩
  refine Infinite.of_injective f fun a b hab => ?_
  have := Encodable.encode_injective (congrArg Subtype.val hab)
  exact_mod_cast neg_injective this

/-! ## The permutation -/

variable {c : ℝ≥0}

theorem scale_pos (hc : 0 < c) (w : RadialPath) (t : ℝ≥0) : 0 < scaleP c w t ↔ 0 < w (c * t) := by
  rw [scaleP_apply]; exact div_pos_iff_of_pos_right hc

theorem same_scale (hc : 0 < c) (w : RadialPath) (s t : ℝ≥0) :
    sameExcursion (scaleP c w) s t ↔ sameExcursion w (c * s) (c * t) := by
  constructor
  · intro h u hu
    have e : c * (c⁻¹ * u) = u := mul_inv_cancel_left₀ hc.ne' u
    have := h (c⁻¹ * u) ⟨?_, ?_⟩
    · rwa [scale_pos hc, e] at this
    · refine le_of_mul_le_mul_left ?_ hc
      rw [e, mul_min]; exact hu.1
    · refine le_of_mul_le_mul_left ?_ hc
      rw [e, mul_max]; exact hu.2
  · intro h u hu
    rw [scale_pos hc]
    refine h _ ⟨?_, ?_⟩
    · rw [← mul_min]; exact mul_le_mul_right hu.1 c
    · rw [← mul_max]; exact mul_le_mul_right hu.2 c

theorem index_scale (hc : 0 < c) {w : RadialPath} {t : ℝ≥0} (h : 0 < w (c * t)) :
    excursionIndex w (c * rationalTime (excursionIndex (scaleP c w) t)) = excursionIndex w (c * t) :=
  index_congr ((same_scale hc w _ _).1 (index_spec ((scale_pos hc w t).2 h)))

def indexEquiv (hc : 0 < c) (w : RadialPath) : {n // Ex (scaleP c w) n} ≃ {n // Ex w n} where
  toFun n := ⟨excursionIndex w (c * rationalTime n), index_mem ((scale_pos hc w _).1 n.2.1)⟩
  invFun m := ⟨excursionIndex (scaleP c w) (c⁻¹ * rationalTime m), index_mem (by
    rw [scale_pos hc, mul_inv_cancel_left₀ hc.ne']; exact m.2.1)⟩
  left_inv n := by
    refine Subtype.ext ?_
    have h := (scale_pos hc w _).1 n.2.1
    have h1 := index_spec h
    have h2 : sameExcursion (scaleP c w)
        (c⁻¹ * rationalTime (excursionIndex w (c * rationalTime n))) (rationalTime n) := by
      rw [same_scale hc, mul_inv_cancel_left₀ hc.ne']; exact h1
    exact (index_congr h2).trans n.2.2
  right_inv m := by
    refine Subtype.ext ?_
    have h : 0 < w (c * (c⁻¹ * rationalTime m)) := by
      rw [mul_inv_cancel_left₀ hc.ne']; exact m.2.1
    have := index_scale hc h
    rw [mul_inv_cancel_left₀ hc.ne'] at this
    exact this.trans m.2.2

theorem exists_perm (hc : 0 < c) {w : RadialPath} (h0 : w 0 = 0) : ∃ τ : Equiv.Perm ℕ,
    ∀ t, 0 < w (c * t) → τ (excursionIndex (scaleP c w) t) = excursionIndex w (c * t) := by
  have i1 := infinite_compl (w := scaleP c w) (by simp [scaleP_apply, h0])
  have i2 := infinite_compl h0
  obtain ⟨f⟩ : Nonempty ({n // ¬ Ex (scaleP c w) n} ≃ {n // ¬ Ex w n}) :=
    nonempty_equiv_of_countable
  refine ⟨Equiv.subtypeCongr (indexEquiv hc w) f, fun t ht => ?_⟩
  have hm : Ex (scaleP c w) (excursionIndex (scaleP c w) t) := index_mem ((scale_pos hc w t).2 ht)
  have : Equiv.subtypeCongr (indexEquiv hc w) f (excursionIndex (scaleP c w) t) =
      indexEquiv hc w ⟨_, hm⟩ := by
    simp only [Equiv.subtypeCongr, Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hm,
      Equiv.sumCongr_apply, Sum.map_inl, Equiv.sumCompl_apply_inl]
  rw [this]
  exact index_scale hc ht

/-- the permutation of the signs -/
def signPerm (c : ℝ≥0) (w : RadialPath) : Equiv.Perm ℕ :=
  if h : ∃ τ : Equiv.Perm ℕ, ∀ t, 0 < w (c * t) →
    τ (excursionIndex (scaleP c w) t) = excursionIndex w (c * t) then h.choose else Equiv.refl _

theorem signPerm_spec (hc : 0 < c) {w : RadialPath} (h0 : w 0 = 0) {t : ℝ≥0} (ht : 0 < w (c * t)) :
    signPerm c w (excursionIndex (scaleP c w) t) = excursionIndex w (c * t) := by
  have h := exists_perm hc h0
  unfold signPerm
  rw [dite_eq_left h]; exact h.choose_spec t ht

/-- **The scaled sample.** -/
def scaleB (c : ℝ≥0) (b : BranchSample) : BranchSample := (scaleP c b.1, b.2 ∘ signPerm c b.1)

theorem signedGap_scale (hc : 0 < c) {b : BranchSample} (h0 : b.1 0 = 0) (t : ℝ≥0) :
    signedGap (scaleB c b) t = signedGap b (c * t) / Real.sqrt c := by
  unfold signedGap scaleB
  simp only [scaleP_apply, Function.comp]
  rw [Real.sqrt_div' (b.1 (c * t)) (NNReal.coe_nonneg c)]
  by_cases ht : 0 < b.1 (c * t)
  · simp only [signPerm_spec hc h0 ht]; ring
  · rw [Real.sqrt_eq_zero_of_nonpos (not_lt.1 ht)]; ring

/-! ## The laws -/

instance fair_prob : IsProbabilityMeasure ((2 : ℝ≥0∞)⁻¹ • Measure.dirac false +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac true) := ⟨by simp [ENNReal.inv_two_add_inv_two]⟩

instance : IsProbabilityMeasure fairSigns := by unfold fairSigns; infer_instance

instance squared_sfinite (δ : ℝ) : SFinite (squaredBessel δ) := by
  unfold squaredBessel
  split_ifs with h
  · have := h.choose_spec.1; infer_instance
  · infer_instance

def permSigns (τ : Equiv.Perm ℕ) : (ℕ → Bool) ≃ᵐ (ℕ → Bool) :=
  MeasurableEquiv.piCongrLeft (fun _ : ℕ => Bool) τ.symm

theorem permSigns_apply (τ : Equiv.Perm ℕ) (ε : ℕ → Bool) : permSigns τ ε = ε ∘ τ := by
  funext n
  have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ => Bool) τ.symm ε (τ n)
  simpa [permSigns] using this

theorem mp_signs (τ : Equiv.Perm ℕ) : MeasurePreserving (permSigns τ) fairSigns fairSigns :=
  ⟨(permSigns τ).measurable, Measure.infinitePi_map_piCongrLeft
    (fun _ : ℕ => (2 : ℝ≥0∞)⁻¹ • Measure.dirac false + (2 : ℝ≥0∞)⁻¹ • Measure.dirac true) τ.symm⟩

/-- the iterated integral over a branch sample -/
def iter (κ : ℝ) (ψ : BranchSample → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ w, ∫⁻ ε, ψ (w, ε) ∂fairSigns ∂squaredBessel (3 - 8 / κ)

/-- the iterated almost sure statement -/
def iterAE (κ : ℝ) (p : BranchSample → Prop) : Prop :=
  ∀ᵐ w ∂squaredBessel (3 - 8 / κ), ∀ᵐ ε ∂fairSigns, p (w, ε)

theorem iter_eq (κ : ℝ) {ψ : BranchSample → ℝ≥0∞} (h : AEMeasurable ψ (branchSampleLaw κ)) :
    ∫⁻ b, ψ b ∂branchSampleLaw κ = iter κ ψ := lintegral_prod _ h

theorem iterAE_of (κ : ℝ) {p : BranchSample → Prop} (h : ∀ᵐ b ∂branchSampleLaw κ, p b) :
    iterAE κ p := Measure.ae_ae_of_ae_prod h

theorem iterAE.and {κ : ℝ} {p q : BranchSample → Prop} (h : iterAE κ p) (h' : iterAE κ q) :
    iterAE κ fun b => p b ∧ q b := by
  filter_upwards [h, h'] with w a b using a.and b

theorem iterAE.mono {κ : ℝ} {p q : BranchSample → Prop} (h : iterAE κ p) (h' : ∀ b, p b → q b) :
    iterAE κ q := by
  filter_upwards [h] with w a using a.mono fun ε => h' _

theorem iter_congr {κ : ℝ} {ψ ψ' : BranchSample → ℝ≥0∞} (h : iterAE κ fun b => ψ b = ψ' b) :
    iter κ ψ = iter κ ψ' :=
  lintegral_congr_ae (Eventually.mono (show ∀ᵐ w ∂squaredBessel (3 - 8 / κ), ∀ᵐ ε ∂fairSigns,
    ψ (w, ε) = ψ' (w, ε) from h) fun _ hw => lintegral_congr_ae hw)

theorem iterAE_scale {κ : ℝ} (hc : 0 < c) {p : BranchSample → Prop} (h : iterAE κ p) :
    iterAE κ fun b => p (scaleB c b) := by
  have h1 := (mp_scaleP (3 - 8 / κ) hc).quasiMeasurePreserving.ae h
  filter_upwards [h1] with w hw
  have := (mp_signs (signPerm c w)).quasiMeasurePreserving.ae hw
  simp only [permSigns_apply] at this
  exact this

/-- The iterated integral is invariant under the scaling. The integrand is measurable, but the
scaling of the samples need not be. -/
theorem iter_scale {κ : ℝ} (hc : 0 < c) {ψ : BranchSample → ℝ≥0∞}
    (h : AEMeasurable ψ (branchSampleLaw κ)) : iter κ (fun b => ψ (scaleB c b)) = iter κ ψ := by
  have h1 : ∀ w, ∫⁻ ε, ψ (scaleB c (w, ε)) ∂fairSigns = ∫⁻ ε, ψ (scaleP c w, ε) ∂fairSigns := by
    intro w
    have := (mp_signs (signPerm c w)).lintegral_comp_emb (permSigns _).measurableEmbedding
      fun ε => ψ (scaleP c w, ε)
    simp only [permSigns_apply] at this
    exact this
  unfold iter
  simp only [h1]
  have hm : AEMeasurable (fun w => ∫⁻ ε, ψ (w, ε) ∂fairSigns) (squaredBessel (3 - 8 / κ)) :=
    h.lintegral_prod_right'
  have mp := mp_scaleP (3 - 8 / κ) hc
  have hm' : AEMeasurable (fun w => ∫⁻ ε, ψ (w, ε) ∂fairSigns)
      ((squaredBessel (3 - 8 / κ)).map (scaleP c)) := by rw [mp.map_eq]; exact hm
  exact (lintegral_map' hm' mp.measurable.aemeasurable).symm.trans (by rw [mp.map_eq])

end CriticalFK.P100
#print axioms CriticalFK.P100.iter_scale
#print axioms CriticalFK.P100.signedGap_scale
