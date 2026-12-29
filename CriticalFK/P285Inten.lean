import CriticalFK.P285Chain
import CriticalFK.P285Limit

/-! P285, 11: the intensity of a chain: σ-finite, infinite, finite sums of lengths; the integral over `chainBy`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P285
open CriticalFK.S41

variable {γ : ℝ}

theorem mass_top (hL : Q3_lengths) (hγ : Near γ) (s : Side) : mass γ s ≠ ⊤ :=
  ((hL _ beadW γ hγ s).2.2.2.2.1 1 one_pos).2.1.measure_univ_lt_top.ne

theorem mass_pos (hL : Q3_lengths) (hγ : Near γ) (s : Side) : 0 < (mass γ s).toReal :=
  ENNReal.toReal_pos (Measure.measure_univ_ne_zero.2 ((hL _ beadW γ hγ s).2.2.2.2.1 1 one_pos).2.2.1) (mass_top hL hγ s)

theorem mass_coe (hL : Q3_lengths) (hγ : Near γ) (s : Side) : ENNReal.ofReal (mass γ s).toReal = mass γ s :=
  ENNReal.ofReal_toReal (mass_top hL hγ s)

/-- The mass of the lengths under Lebesgue measure. -/
theorem lintegral_len' (hL : Q3_lengths) (hγ : Near γ) (s : Side) {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ h, F (len γ s h).toReal ∂beadLaw γ (beadWeight γ) = ∫⁻ v in Ioi 0, F (size (mass γ s).toReal (ix γ) v) := by
  rw [lintegral_len hL hγ s hF, lintegral_size (mass_pos hL hγ s) (ix_mem hγ).1, mass_coe hL hγ s]

theorem beadLaw_univ (hL : Q3_lengths) (hγ : Near γ) : beadLaw γ (beadWeight γ) univ = ⊤ := by
  have h1 := lintegral_len' hL hγ .left (F := fun _ => 1) measurable_const
  simpa using h1

theorem sigmaFinite_beadLaw (hL : Q3_lengths) (hγ : Near γ) : SigmaFinite (beadLaw γ (beadWeight γ)) := by
  have hm := (measurable_len γ .left).ennreal_toReal
  refine SigmaFinite.of_map _ hm.aemeasurable ?_
  have e : (beadLaw γ (beadWeight γ)).map (fun h => (len γ .left h).toReal) =
      (volume.restrict (Ioi 0)).withDensity fun l => mass γ .left * ENNReal.ofReal (l ^ (-1 - ix γ)) := by
    ext A hA
    have mp : Measurable fun l : ℝ => ENNReal.ofReal (l ^ (-1 - ix γ)) := by fun_prop
    rw [Measure.map_apply hm hA, ← lintegral_indicator_one (hm hA), withDensity_apply _ hA, ← lintegral_indicator hA]
    have h1 := lintegral_len hL hγ .left (F := A.indicator 1) (measurable_one.indicator hA)
    rw [← lintegral_const_mul' _ _ (mass_top hL hγ _)] at h1
    refine Eq.trans ?_ (h1.trans ?_)
    · rfl
    · refine lintegral_congr fun l => ?_
      by_cases hl : l ∈ A <;> simp [hl]
  rw [e]
  exact SigmaFinite.withDensity_of_ne_top' fun l => ENNReal.mul_ne_top (mass_top hL hγ _) ENNReal.ofReal_ne_top

theorem cut_len (hL : Q3_lengths) (hγ : Near γ) (s : Side) :
    ∫⁻ h, ENNReal.ofReal (min (len γ s h).toReal 1) ∂beadLaw γ (beadWeight γ) =
      ENNReal.ofReal (mass γ s).toReal * (ENNReal.ofReal (1 / (1 - ix γ)) + ENNReal.ofReal (1 / ix γ)) := by
  rw [lintegral_len hL hγ s (F := fun l => ENNReal.ofReal (min l 1)) (by fun_prop), cut_mass (ix_mem hγ).1 (ix_mem hγ).2,
    mass_coe hL hγ s]

theorem weight_eq (γ : ℝ) : γ ^ 2 - chainWeight γ = beadWeight γ := by unfold chainWeight beadWeight; ring

theorem chainLaw_eq (γ : ℝ) :
    chainLaw γ (chainWeight γ) = poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (beadLaw γ (beadWeight γ))) := by
  unfold chainLaw; simp only [weight_eq]

/-- What holds for almost all beads holds for all beads of a chain. -/
theorem ae_beads (hL : Q3_lengths) (hγ : Near γ) {p : HField → Prop} (h : ∀ᵐ x ∂beadLaw γ (beadWeight γ), p x) :
    ∀ᵐ r ∂chainLaw γ (chainWeight γ), ∀ n q, r n = some q → p q.2 := by
  have := sigmaFinite_beadLaw hL hγ
  rw [chainLaw_eq]
  exact S04J0.ae_points _ ((Measure.quasiMeasurePreserving_snd (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := beadLaw γ (beadWeight γ))).ae h)

theorem ae_nic (hL : Q3_lengths) (hγ : Near γ) : ∀ᵐ r ∂chainLaw γ (chainWeight γ), Nic γ r := ae_beads hL hγ (ae_good hL hγ)

theorem dst_self (x : ℕ → ℝ) : dst x x = 0 := by simp [dst]

theorem ae_total (hL : Q3_lengths) (hγ : Near γ) (s : Side) :
    ∀ᵐ r ∂chainLaw γ (chainWeight γ), 0 < chainLen γ s (upTo 1 r) ∧ chainLen γ s (upTo 1 r) < ⊤ := by
  have := sigmaFinite_beadLaw hL hγ
  have mF : Measurable fun h : HField => ENNReal.ofReal (min (len γ s h).toReal 1) :=
    ((measurable_len γ s).ennreal_toReal.min measurable_const).ennreal_ofReal
  have h1 := campbell_gen (beadLaw γ (beadWeight γ)) mF
  rw [cut_len hL hγ s, ← chainLaw_eq] at h1
  have h2 := ae_lt_top (measurable_sum1 mF) (h1 ▸ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩))
  have h3 := active_gen (beadLaw γ (beadWeight γ)) (beadLaw_univ hL hγ)
  rw [← chainLaw_eq] at h3
  let g₀ : BeadTest := ⟨fun _ => 0, continuous_const, ⟨0, fun _ => le_rfl⟩, fun _ => le_rfl, 1, one_pos, fun _ _ _ => rfl⟩
  filter_upwards [h2, h3, ae_nic hL hγ] with r a1 ⟨m, q, hq, hq1⟩ H
  rw [chainLen_upTo g₀ H s]
  constructor
  · refine lt_of_lt_of_le ?_ (ENNReal.le_tsum (f := fun m => ENNReal.ofReal (ln s (cos γ g₀ r m))) m)
    simp only [ln_cos, hq, Option.elim_some, hq1, ite_true]
    exact ENNReal.ofReal_pos.2 (ENNReal.toReal_pos (H m q hq s).1.ne' (H m q hq s).2.ne)
  · refine lt_of_le_of_ne le_top (cut_dst (x := fun _ m => ln s (cos γ g₀ r m)) (fun m => tendsto_const_nhds)
      (by simp only [dst_self]; exact tendsto_const_nhds) (ne_of_eq_of_ne ?_ a1.ne)).2
    unfold tot
    refine tsum_congr fun m => ?_
    beta_reduce
    rw [ln_cos]
    cases r m with
    | none => simp
    | some p => by_cases h : p.1 ≤ 1 <;> simp [h]

/-- The density in `chainBy`. -/
def den (γ : ℝ) (s : Side) (r : RawChain HField) : ℝ≥0∞ := chainLen γ s (upTo 1 r) ^ (-ix γ)

theorem measurable_den (γ : ℝ) (s : Side) : Measurable (den γ s) :=
  ((measurable_chainLen γ s).comp measurable_upTo).pow_const _

theorem chainBy_eq (hγ : Near γ) (s : Side) (T : ℝ) : chainBy γ (chainWeight γ) s T =
    ENNReal.ofReal (ix γ * T ^ (ix γ - 1)) • ((chainLaw γ (chainWeight γ)).withDensity (den γ s)).map (fit γ s T) := by
  unfold chainBy den
  rw [weight_eq, rate_ix hγ]; rfl

theorem ae_den (hL : Q3_lengths) (hγ : Near γ) (s : Side) :
    ∀ᵐ r ∂chainLaw γ (chainWeight γ), den γ s r ≠ 0 ∧ den γ s r < ⊤ := by
  filter_upwards [ae_total hL hγ s] with r hr
  unfold den
  exact ⟨(ENNReal.rpow_pos hr.1 hr.2.ne).ne', (ENNReal.rpow_ne_top_of_ne_zero hr.1.ne' hr.2.ne).lt_top⟩

theorem Nic.fit {r : RawChain HField} (H : Nic γ r) (s : Side) (T : ℝ) : Nic γ (fit γ s T r) := by
  intro n p hp
  rw [fit_apply] at hp
  cases h : r n with
  | none => simp [h] at hp
  | some q =>
    by_cases h1 : q.1 ≤ 1
    · simp only [h, Option.elim_some, h1, ite_true, Option.some.injEq] at hp
      rw [← hp]; exact (H n q h).shift _
    · simp [h, h1] at hp

theorem measurableSet_beads {S : Set HField} (hS : MeasurableSet S) :
    MeasurableSet {r : RawChain HField | ∀ n q, r n = some q → q.2 ∈ S} := by
  have e : {r : RawChain HField | ∀ n q, r n = some q → q.2 ∈ S} =
      ⋂ n, ({r | (r n).isSome}ᶜ ∪ {r | fieldAt r n ∈ S}) := by
    ext r
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    refine forall_congr' fun n => ?_
    rw [fieldAt_eq]
    cases r n <;> simp
  rw [e]
  exact MeasurableSet.iInter fun n => (measurableSet_isSome n).compl.union (measurable_fieldAt n hS)

theorem measurableSet_good (γ : ℝ) : MeasurableSet {h : HField | Good γ h} := by
  have e : {h : HField | Good γ h} = ⋂ s, {h | 0 < len γ s h ∧ len γ s h < ⊤} := by ext h; simp [Good]
  rw [e]
  have : Countable Side := ⟨fun s => if s = .left then 0 else 1, fun a b h => by cases a <;> cases b <;> simp_all⟩
  exact MeasurableSet.iInter fun s =>
    (measurableSet_lt measurable_const (measurable_len γ s)).inter (measurableSet_lt (measurable_len γ s) measurable_const)

theorem ae_nic_by (hL : Q3_lengths) (hγ : Near γ) (s : Side) (T : ℝ) : ∀ᵐ r ∂chainBy γ (chainWeight γ) s T, Nic γ r := by
  rw [chainBy_eq hγ]
  refine Measure.ae_smul_measure ?_ _
  refine (ae_map_iff (measurable_fit γ s T).aemeasurable (measurableSet_beads (measurableSet_good γ))).2 ?_
  exact (withDensity_absolutelyContinuous _ _).ae_le ((ae_nic hL hγ).mono fun r H => H.fit s T)

/-- First clause of `Q3_chain_limit`. -/
theorem aesm_laplace (hL : Q3_lengths) (hγ : Near γ) (s t : Side) (g : BeadTest) (T : ℝ) :
    AEStronglyMeasurable (laplace γ t g) (chainBy γ (chainWeight γ) s T) :=
  (measurable_lapl γ t g).aestronglyMeasurable.congr ((ae_nic_by hL hγ s T).mono fun _ H => (laplace_eq H t g).symm)

/-- **The integral over `chainBy`.** -/
theorem integral_chainBy (hL : Q3_lengths) (hγ : Near γ) (s t : Side) (g : BeadTest) {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : Continuous f) : ∫ r, f (chainLen γ s.opp r).toReal * laplace γ t g r ∂chainBy γ (chainWeight γ) s T =
      ix γ * T ^ (ix γ - 1) * ∫ r, Ph f T (2 / γ) (ix γ) s t (cos γ g r) ∂chainLaw γ (chainWeight γ) := by
  have h1 : ∫ r, f (chainLen γ s.opp r).toReal * laplace γ t g r ∂chainBy γ (chainWeight γ) s T =
      ∫ r, f (chainLen γ s.opp r).toReal * lapl γ t g r ∂chainBy γ (chainWeight γ) s T :=
    integral_congr_ae ((ae_nic_by hL hγ s T).mono fun r H => by simp only [laplace_eq H t g])
  have mI : Measurable fun r : RawChain HField => f (chainLen γ s.opp r).toReal * lapl γ t g r :=
    (hf.measurable.comp (measurable_chainLen γ s.opp).ennreal_toReal).mul (measurable_lapl γ t g)
  have hc : 0 ≤ ix γ * T ^ (ix γ - 1) := by have := (ix_mem hγ).1; positivity
  rw [h1, chainBy_eq hγ, integral_smul_measure, ENNReal.toReal_ofReal hc, smul_eq_mul,
    integral_map (measurable_fit γ s T).aemeasurable mI.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (measurable_den γ s) ((ae_den hL hγ s).mono fun r h => h.2)]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [ae_nic hL hγ, ae_total hL hγ s] with r H h0
  exact integrand_fit (near_pos hγ) hT g f (ix γ) t H h0.1 h0.2

end CriticalFK.P285
