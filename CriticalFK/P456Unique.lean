import CriticalFK.S42Defs
import MoT.POIA

/-! # P456. Uniqueness for the chains with the one-bead formula

`Sys P ρ`: a measure `P` on point sets with points (label, (outer, trunk)), for which taking out one bead leaves two independent copies,
in the form of an equation of Volterra type. The law of the total trunk length and `ρ` determine `P`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace CriticalFK.P456
open MoT.POIA (nexp nexp_add nexp_le_one)

abbrev X3 := ℝ × (ℝ × ℝ)

/-- outer + trunk length. -/
def lin (x : ℝ × ℝ) : ℝ≥0∞ := ENNReal.ofReal (x.1 + x.2)
lemma meas_lin : Measurable lin := by unfold lin; fun_prop

def wt (N : Measure X3) : ℝ≥0∞ := nexp (∫⁻ z, lin z.2 ∂N)
lemma meas_wt : Measurable wt := MoT.POIA.measurable_nexp_int (meas_lin.comp measurable_snd)
/-- Total trunk length. -/
def Tr (N : Measure X3) : ℝ := (∫⁻ z, ENNReal.ofReal z.2.2 ∂N).toReal
lemma meas_Tr : Measurable Tr := (Measure.measurable_lintegral (by fun_prop)).ennreal_toReal

def shf (s : ℝ) (φ : X3 → ℝ≥0∞) : X3 → ℝ≥0∞ := fun z => φ (s + z.1, z.2)
lemma meas_shf (s : ℝ) {φ : X3 → ℝ≥0∞} (hφ : Measurable φ) : Measurable (shf s φ) := hφ.comp (by fun_prop)

/-- The functional which determines `P`. -/
def Wf (P : Measure (Measure X3)) (φ : X3 → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ N, wt N * nexp (∫⁻ z, φ z ∂N) ∂P

structure Sys (P : Measure (Measure X3)) (ρ : Measure (ℝ × ℝ)) : Prop where
  sf : SFinite P
  good : ∀ᵐ N ∂P, (∀ᵐ z ∂N, 0 ≤ z.1 ∧ 0 < z.2.2) ∧ ∀ δ > (0 : ℝ), N {z | δ < z.2.2} < ⊤
  finite : ∫⁻ N, wt N ∂P < ⊤
  eq : ∀ φ : X3 → ℝ≥0∞, Measurable φ → (∃ δ > (0 : ℝ), ∀ z : X3, z.2.2 ≤ δ → φ z = 0) →
    Wf P φ + ∫⁻ N, wt N * ∫⁻ x, nexp (lin x) * ((1 - nexp (φ (Tr N, x))) * Wf P (shf (Tr N + x.2) φ)) ∂ρ ∂P = ∫⁻ N, wt N ∂P

variable {P P' : Measure (Measure X3)} {ρ : Measure (ℝ × ℝ)}

/-- The normalized restriction to the long beads: a kernel. -/
def nk (δ : ℝ) : Kernel (Measure X3) X3 where
  toFun N := if N {z | δ < z.2.2} < ⊤ then (N {z | δ < z.2.2})⁻¹ • N.restrict {z | δ < z.2.2} else 0
  measurable' := by
    have hB : MeasurableSet {z : X3 | δ < z.2.2} := measurableSet_lt measurable_const (by fun_prop)
    refine Measurable.ite (measurableSet_lt (Measure.measurable_coe hB) measurable_const) ?_ measurable_const
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hA]
    exact (Measure.measurable_coe hB).inv.mul (Measure.measurable_coe (hA.inter hB))

instance (δ : ℝ) : IsFiniteKernel (nk δ) := ⟨⟨1, ENNReal.one_lt_top, fun N => by
  change (if N {z : X3 | δ < z.2.2} < ⊤ then (N {z : X3 | δ < z.2.2})⁻¹ • N.restrict {z | δ < z.2.2} else 0) univ ≤ 1
  split_ifs
  · rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]; exact ENNReal.inv_mul_le_one _
  · simp⟩⟩

lemma lint_nk {δ : ℝ} {N : Measure X3} (h : N {z | δ < z.2.2} < ⊤) {φ : X3 → ℝ≥0∞} (h0 : ∀ z : X3, z.2.2 ≤ δ → φ z = 0) :
    ∫⁻ z, φ z ∂N = N {z | δ < z.2.2} * ∫⁻ z, φ z ∂nk δ N := by
  have hB : MeasurableSet {z : X3 | δ < z.2.2} := measurableSet_lt measurable_const (by fun_prop)
  have e1 : nk δ N = (N {z | δ < z.2.2})⁻¹ • N.restrict {z | δ < z.2.2} := ite_eq_left h
  have e2 : ∫⁻ z in {z | δ < z.2.2}, φ z ∂N = ∫⁻ z, φ z ∂N :=
    setLIntegral_eq_of_support_subset (fun z hz => not_le.1 fun hle => hz (h0 z hle))
  rw [e1, lintegral_smul_measure, e2, smul_eq_mul, ← mul_assoc]
  by_cases hz : N {z | δ < z.2.2} = 0
  · rw [hz, zero_mul, zero_mul, ← e2, Measure.restrict_eq_zero.2 hz, lintegral_zero_measure]
  · rw [ENNReal.mul_inv_cancel hz h.ne, one_mul]

/-- The functional depends measurably on a shift of the labels. -/
lemma Sys.meas_W (h : Sys P ρ) {φ : X3 → ℝ≥0∞} (hφ : Measurable φ) {δ : ℝ} (hδ : 0 < δ) (h0 : ∀ z : X3, z.2.2 ≤ δ → φ z = 0) :
    Measurable fun s => Wf P (shf s φ) := by
  have := h.sf
  have hB : MeasurableSet {z : X3 | δ < z.2.2} := measurableSet_lt measurable_const (by fun_prop)
  have h1 : Measurable fun p : ℝ × Measure X3 => ∫⁻ z, shf p.1 φ z ∂nk δ p.2 := by
    have : Measurable (Function.uncurry fun (p : ℝ × Measure X3) (z : X3) => shf p.1 φ z) := hφ.comp (by fun_prop)
    exact this.lintegral_kernel_prod_right' (κ := (nk δ).comap Prod.snd measurable_snd)
  have h2 : ∀ s, Wf P (shf s φ) = ∫⁻ N, wt N * nexp (N {z | δ < z.2.2} * ∫⁻ z, shf s φ z ∂nk δ N) ∂P := fun s =>
    lintegral_congr_ae (h.good.mono fun N hN => by
      dsimp only
      rw [lint_nk (φ := shf s φ) (hN.2 δ hδ) fun z hz => h0 _ hz])
  simp only [h2]
  refine Measurable.lintegral_prod_right' (f := fun p : ℝ × Measure X3 => wt p.2 * nexp (p.2 {z | δ < z.2.2} * ∫⁻ z, shf p.1 φ z ∂nk δ p.2)) ?_
  exact (meas_wt.comp measurable_snd).mul (MoT.POIA.measurable_nexp.comp (((Measure.measurable_coe hB).comp measurable_snd).mul h1))

/-- Monotone limits of the test function. -/
lemma Wf_tendsto (hfin : ∫⁻ N, wt N ∂P < ⊤) {φ : ℕ → X3 → ℝ≥0∞} {ψ : X3 → ℝ≥0∞} (hm : ∀ n, Measurable (φ n)) (hmono : Monotone φ)
    (hl : ∀ᵐ N ∂P, ∀ᵐ z ∂N, Tendsto (fun n => φ n z) atTop (𝓝 (ψ z))) : Tendsto (fun n => Wf P (φ n)) atTop (𝓝 (Wf P ψ)) := by
  refine tendsto_lintegral_of_dominated_convergence wt (fun n => meas_wt.mul (MoT.POIA.measurable_nexp_int (hm n)))
    (fun n => .of_forall fun N => mul_le_of_le_one_right' (nexp_le_one _)) hfin.ne ?_
  filter_upwards [hl] with N hN
  have h1 : Tendsto (fun n => ∫⁻ z, φ n z ∂N) atTop (𝓝 (∫⁻ z, ψ z ∂N)) :=
    lintegral_tendsto_of_tendsto_of_monotone (fun n => (hm n).aemeasurable) (.of_forall fun z _ _ hab => hmono hab z) hN
  exact ENNReal.Tendsto.const_mul ((MoT.POIA.continuous_nexp.tendsto _).comp h1) (Or.inr (ne_top_of_le_ne_top ENNReal.one_ne_top (nexp_le_one _)))

/-- **Uniqueness.** -/
theorem sys_unique [SFinite ρ] (h : Sys P ρ) (h' : Sys P' ρ)
    (ht : ∀ u : ℝ → ℝ≥0∞, Measurable u → ∫⁻ N, wt N * u (Tr N) ∂P = ∫⁻ N, wt N * u (Tr N) ∂P') : P.withDensity wt = P'.withDensity wt := by
  have h0 : ∫⁻ N, wt N ∂P = ∫⁻ N, wt N ∂P' := by simpa using ht (fun _ => 1) measurable_const
  have hTr : ∀ N, 0 ≤ Tr N := fun N => ENNReal.toReal_nonneg
  -- bounded labels
  have key : ∀ δ > (0 : ℝ), ∀ n : ℕ, ∀ φ : X3 → ℝ≥0∞, Measurable φ → (∀ z : X3, z.2.2 ≤ δ → φ z = 0) → (∀ z : X3, n * δ ≤ z.1 → φ z = 0) →
      Wf P φ = Wf P' φ := by
    intro δ hδ n
    induction n with
    | zero =>
      intro φ _ _ h2
      have : ∀ {P : Measure (Measure X3)}, Sys P ρ → Wf P φ = ∫⁻ N, wt N ∂P := fun {P} h =>
        lintegral_congr_ae (h.good.mono fun N hN => by
          dsimp only
          have : ∫⁻ z, φ z ∂N = 0 := by
            rw [lintegral_congr_ae (hN.1.mono fun z hz => h2 z (by simpa using hz.1)), lintegral_zero]
          rw [this, MoT.POIA.nexp_zero, mul_one])
      rw [this h, this h', h0]
    | succ n ih =>
      intro φ hφ h1 h2
      have e1 := h.eq φ hφ ⟨δ, hδ, h1⟩
      have e2 := h'.eq φ hφ ⟨δ, hδ, h1⟩
      have hW : ∀ s ≥ 0, ∀ x : ℝ × ℝ, (1 - nexp (φ (s, x))) * Wf P (shf (s + x.2) φ) = (1 - nexp (φ (s, x))) * Wf P' (shf (s + x.2) φ) := by
        intro s hs x
        rcases le_or_gt x.2 δ with hx | hx
        · rw [h1 (s, x) hx, MoT.POIA.nexp_zero, tsub_self, zero_mul, zero_mul]
        · rw [ih (shf (s + x.2) φ) (meas_shf _ hφ) (fun z hz => h1 _ hz) fun z hz => h2 _ ?_]
          push_cast
          change (n + 1) * δ ≤ s + x.2 + z.1
          nlinarith
      have hm : ∀ {P : Measure (Measure X3)}, Sys P ρ → Measurable fun p : ℝ × (ℝ × ℝ) => Wf P (shf (p.1 + p.2.2) φ) := fun {P} h =>
        (h.meas_W hφ hδ h1).comp (by fun_prop)
      set J : Measure (Measure X3) → ℝ → ℝ≥0∞ := fun P s =>
        ∫⁻ x, nexp (lin x) * ((1 - nexp (φ (s, x))) * Wf P (shf (s + x.2) φ)) ∂ρ with hJ
      have hJm : Measurable (J P) := by
        refine Measurable.lintegral_prod_right' (f := fun p : ℝ × (ℝ × ℝ) => nexp (lin p.2) * ((1 - nexp (φ (p.1, p.2))) * Wf P (shf (p.1 + p.2.2) φ))) ?_
        exact (MoT.POIA.measurable_nexp.comp (meas_lin.comp measurable_snd)).mul
          ((measurable_const.sub (MoT.POIA.measurable_nexp.comp hφ)).mul (hm h))
      have hJe : ∀ s ≥ 0, J P s = J P' s := fun s hs => lintegral_congr fun x => by rw [hW s hs x]
      have e3 : ∫⁻ N, wt N * J P (Tr N) ∂P = ∫⁻ N, wt N * J P' (Tr N) ∂P' := by
        rw [ht _ hJm]
        exact lintegral_congr fun N => by rw [hJe _ (hTr N)]
      have hfin : ∫⁻ N, wt N * J P (Tr N) ∂P ≠ ⊤ := ne_top_of_le_ne_top h.finite.ne (le_of_le_of_eq le_add_self e1)
      have e4 : Wf P φ + ∫⁻ N, wt N * J P (Tr N) ∂P = Wf P' φ + ∫⁻ N, wt N * J P (Tr N) ∂P := by
        refine e1.trans (h0.trans (e2.symm.trans ?_))
        rw [e3]
      exact (ENNReal.add_left_inj hfin).1 e4
  have f1 : IsFiniteMeasure (P.withDensity wt) := isFiniteMeasure_withDensity h.finite.ne
  have f2 : IsFiniteMeasure (P'.withDensity wt) := isFiniteMeasure_withDensity h'.finite.ne
  refine MoT.POIA.ext_measure fun φ hφ => ?_
  have hn := MoT.POIA.measurable_nexp_int hφ
  rw [lintegral_withDensity_eq_lintegral_mul _ meas_wt hn, lintegral_withDensity_eq_lintegral_mul _ meas_wt hn]
  change Wf P φ = Wf P' φ
  set ψ : ℕ → X3 → ℝ≥0∞ := fun n z => if 1 / ((n : ℝ) + 1) < z.2.2 ∧ z.1 < n then φ z else 0 with hψ
  have hψm : ∀ n, Measurable (ψ n) := fun n => by
    have h1 : MeasurableSet {z : X3 | 1 / ((n : ℝ) + 1) < z.2.2} := measurableSet_lt measurable_const (by fun_prop)
    have h2 : MeasurableSet {z : X3 | z.1 < (n : ℝ)} := measurableSet_lt (by fun_prop) measurable_const
    exact .ite (h1.inter h2) hφ measurable_const
  have hmono : Monotone ψ := by
    intro a b hab z
    simp only [hψ]
    split_ifs with h1 h2
    · exact le_rfl
    · refine absurd ⟨lt_of_le_of_lt ?_ h1.1, h1.2.trans_le (by exact_mod_cast hab)⟩ h2
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      gcongr
    · exact zero_le
    · exact le_rfl
  have hlim : ∀ {P : Measure (Measure X3)}, Sys P ρ → Tendsto (fun n => Wf P (ψ n)) atTop (𝓝 (Wf P φ)) := fun {P} h =>
    Wf_tendsto h.finite hψm hmono (h.good.mono fun N hN => hN.1.mono fun z hz => by
      refine tendsto_const_nhds.congr' ?_
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hz.2)
      filter_upwards [h1, tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop z.1)] with n h2 h3
      simp only [hψ]
      rw [ite_eq_left ⟨h2, h3⟩])
  refine tendsto_nhds_unique (hlim h) ((hlim h').congr fun n => ?_)
  have hd : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  refine (key _ hd (n * (n + 1)) (ψ n) (hψm n) (fun z hz => ite_eq_right fun h => absurd h.1 (not_lt.2 hz)) fun z hz => ite_eq_right fun h => absurd h.2 (not_lt.2 ?_)).symm
  refine le_trans (le_of_eq ?_) hz
  push_cast
  field_simp

end CriticalFK.P456
