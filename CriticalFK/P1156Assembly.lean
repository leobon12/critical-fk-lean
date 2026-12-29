import CriticalFK.P1156Limit
import CriticalFK.P1019Rigidity
import CriticalFK.P38LayerEnergy

/-! P1156: the means of the limit record are the ones of the exact record. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1156
open S10 P801 P1072

variable {Ω : Type} {J 𝓛 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- A small second moment gives a small first moment. -/
theorem eLpNorm_one_le {f : Ω → ℝ} (hf : MemLp f 2 P) {e : ℝ} (he : 0 ≤ e)
    (h : ∫ ω, f ω ^ 2 ∂P ≤ e ^ 2) : eLpNorm f 1 P ≤ ENNReal.ofReal e := by
  have hi := hf.integrable one_le_two
  rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm hi]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 := P25.abs_integral_mul_le hf.norm (memLp_const (μ := P) (p := 2) (1 : ℝ))
  simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul, Real.sqrt_one,
    Real.norm_eq_abs, sq_abs] at h1 ⊢
  exact (le_abs_self _).trans (h1.trans ((Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq he)))

theorem measurable_parts {Ω : Type} [MeasurableSpace Ω] {N : ℕ} {C : Fin N → Set Ω}
    {Q : Fin N → Ω → ℝ} {E : Set Ω} {Y : Ω → ℝ} (hC : ∀ i, MeasurableSet (C i))
    (hQ : ∀ i, Measurable (Q i)) (hE : MeasurableSet E) (hY : Measurable Y) :
    Measurable fun ω => (∑ i, (C i).indicator (Q i) ω) + E.indicator Y ω :=
  (Finset.measurable_fun_sum _ fun i _ => (hQ i).indicator (hC i)).add (hY.indicator hE)

/-- **Means of the limit record.** Interior means which are recorded by `J`, and
the truncation, make the mean of every test recorded on the event. -/
theorem mean_eq_of_truncation (hJ : J ≤ 𝓛) (hL : 𝓛 ≤ mΩ) {E : Set Ω}
    (hE : MeasurableSet[J] E) {X : Ω → ℝ} (hX : MemLp X 2 P)
    (ht : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (Z : Fin N → Ω → ℝ) (C : Fin N → Set Ω)
      (Q : Fin N → Ω → ℝ) (Y : Ω → ℝ),
      (∀ i, MemLp (Z i) 2 P ∧ MeasurableSet[J] (C i) ∧ C i ⊆ E ∧ Measurable[J] (Q i) ∧
        ∀ᵐ ω ∂P, ω ∈ C i → (P[Z i | 𝓛]) ω = Q i ω) ∧
      Measurable[J] Y ∧ MemLp Y 2 P ∧
      ∫ ω in E, (X ω - ((∑ i, (C i).indicator (Z i) ω) + Y ω)) ^ 2 ∂P ≤ ε) :
    ∀ᵐ ω ∂P, ω ∈ E → (P[X | 𝓛]) ω = (P[X | J]) ω := by
  have hJm : J ≤ mΩ := hJ.trans hL
  have hEm := hJm _ hE
  have hXi := hX.integrable one_le_two
  have key : P[E.indicator X | 𝓛] =ᵐ[P] P[E.indicator X | J] := by
    refine condExp_eq_of_approx (hXi.indicator hEm) fun ε hε => ?_
    obtain ⟨e, he, hee⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal e ≤ ε := by
      by_cases ht : ε = ⊤
      · exact ⟨1, one_pos, ht ▸ le_top⟩
      · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' ht, (ENNReal.ofReal_toReal ht).le⟩
    obtain ⟨N, Z, C, Q, Y, hZ, hYm, hY2, hb⟩ := ht (e ^ 2) (pow_pos he 2)
    set a : Ω → ℝ := (∑ i, (C i).indicator (Z i)) + E.indicator Y with ha
    have hC2 : ∀ i, MemLp ((C i).indicator (Z i)) 2 P := fun i =>
      (hZ i).1.indicator (hJm _ (hZ i).2.1)
    have hs2 : MemLp (∑ i, (C i).indicator (Z i)) 2 P := memLp_finsetSum' _ fun i _ => hC2 i
    have ha2 : MemLp a 2 P := hs2.add (hY2.indicator hEm)
    refine ⟨a, ha2.integrable one_le_two, ?_, ?_⟩
    · refine (eLpNorm_one_le ((hX.indicator hEm).sub ha2) he.le ?_).trans hee
      refine le_trans (le_of_eq ?_) hb
      rw [← integral_indicator hEm]
      refine integral_congr_ae (ae_of_all _ fun ω => ?_)
      by_cases k : ω ∈ E
      · simp only [ha, Pi.sub_apply, Pi.add_apply, indicator_of_mem k, Finset.sum_apply]
      · have h0 : ∀ i, (C i).indicator (Z i) ω = 0 := fun i =>
          indicator_of_notMem (fun h => k ((hZ i).2.2.1 h)) _
        simp only [ha, Pi.sub_apply, Pi.add_apply, indicator_of_notMem k, Finset.sum_apply, h0]
        simp
    · set b : Ω → ℝ := fun ω => (∑ i, (C i).indicator (Q i) ω) + E.indicator Y ω with hbd
      have hbm : Measurable[J] b := @measurable_parts Ω J N C Q E Y (fun i => (hZ i).2.1)
        (fun i => (hZ i).2.2.2.1) hE hYm
      have h1 : P[a | 𝓛] =ᵐ[P] b := by
        have e1 := condExp_add (m := 𝓛) (hs2.integrable one_le_two)
          ((hY2.indicator hEm).integrable one_le_two)
        have e2 := condExp_finsetSum (m := 𝓛) (μ := P) (s := Finset.univ)
          (f := fun i => (C i).indicator (Z i)) fun i _ => (hC2 i).integrable one_le_two
        have e3 : P[E.indicator Y | 𝓛] = E.indicator Y :=
          condExp_of_stronglyMeasurable hL ((hYm.indicator hE).stronglyMeasurable.mono hJ)
            ((hY2.indicator hEm).integrable one_le_two)
        have e4 : ∀ i, P[(C i).indicator (Z i) | 𝓛] =ᵐ[P] (C i).indicator (P[Z i | 𝓛]) :=
          fun i => condExp_indicator ((hZ i).1.integrable one_le_two) (hJ _ (hZ i).2.1)
        filter_upwards [e1, e2, ae_all_iff.2 e4, ae_all_iff.2 fun i => (hZ i).2.2.2.2]
          with ω e1 e2 e4 e5
        rw [e1, Pi.add_apply, e2, e3, Finset.sum_apply]
        refine congrArg (· + E.indicator Y ω) (Finset.sum_congr rfl fun i _ => ?_)
        rw [e4 i]
        by_cases k : ω ∈ C i
        · rw [indicator_of_mem k, indicator_of_mem k, e5 i k]
        · rw [indicator_of_notMem k, indicator_of_notMem k]
      have h2 : P[b | J] = b := condExp_of_stronglyMeasurable hJm hbm.stronglyMeasurable
        (integrable_condExp.congr h1)
      have h3 : P[a | J] =ᵐ[P] b := by
        rw [← h2]
        exact (condExp_condExp_of_le hJ hL).symm.trans (condExp_congr_ae h1)
      exact h1.trans h3.symm
  filter_upwards [key, condExp_indicator hXi (hJ _ hE), condExp_indicator hXi hE] with ω h1 h2 h3 k
  rw [h1, indicator_of_mem k] at h2
  rw [h3, indicator_of_mem k] at h2
  exact h2.symm

/-- The descent for one record, one event and one window. -/
theorem descent_of_laws {U : Window} (hU : Bornology.IsBounded (points U)) {E : Set Ω}
    {h : Ω → Fld U} (hh : Measurable h) (h2 : ∀ φ : Test U, MemLp (fun ω => h ω φ) 2 P)
    (hE : MeasurableSet[J] E) {W : Ω → Window} {𝓢 𝓐 : ℕ → MeasurableSpace Ω}
    {W' : ℕ → Ω → Window} (ha : Antitone 𝓐) (hle : ∀ n, 𝓐 n ≤ mΩ) (hJS : ∀ n, J ≤ 𝓢 n)
    (hS : ∀ n, 𝓢 n ≤ 𝓐 n) (hW' : ∀ n, Measurable[J] (W' n))
    (hsub : ∀ᵐ ω ∂P, ω ∈ E → W ω ≤ U)
    (hex : ∀ᵐ ω ∂P, ω ∈ E → Monotone (fun n => W' n ω) ∧ ⋃ n, points (W' n ω) = points (W ω))
    (hl : ∀ n, InteriorLaw (𝓐 n) P U E h (W' n))
    (hin : ∀ 𝓛 : MeasurableSpace Ω, J ≤ 𝓛 → 𝓛 ≤ mΩ → @InteriorLaw Ω 𝓛 mΩ P U E h W →
      ∀ φ : Test U, ∃ Y : Ω → ℝ, Measurable[J] Y ∧
        ∀ᵐ ω ∂P, ω ∈ E → tsupport φ ⊆ points (W ω) → (P[fun ω => h ω φ | 𝓛]) ω = Y ω)
    (φ : Test U)
    (htr : ∀ ε : ℝ, 0 < ε → ∃ (N : ℕ) (ψ : Fin N → Test U) (C : Fin N → Set Ω) (Y : Ω → ℝ),
      (∀ i, MeasurableSet[J] (C i) ∧ ∀ ω ∈ C i, ω ∈ E ∧ tsupport (ψ i) ⊆ points (W ω)) ∧
      Measurable[J] Y ∧ MemLp Y 2 P ∧ ∫ ω in E,
        (h ω φ - ((∑ i, (C i).indicator (fun ω => h ω (ψ i)) ω) + Y ω)) ^ 2 ∂P ≤ ε) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ ω ∂P.restrict E,
      Tendsto (fun n => (P[fun ω => h ω φ | 𝓢 (ns n)]) ω) atTop
        (𝓝 ((P[fun ω => h ω φ | J]) ω)) := by
  have hlim := InteriorLaw.limit hU hh h2 hle ha (fun n => (hJS n).trans (hS n)) hW' hsub hex hl
  have hJL : J ≤ ⨅ n, 𝓐 n := le_iInf fun n => (hJS n).trans (hS n)
  have hLm : (⨅ n, 𝓐 n) ≤ mΩ := (iInf_le 𝓐 0).trans (hle 0)
  have hmean : ∀ᵐ ω ∂P, ω ∈ E →
      (P[fun ω => h ω φ | ⨅ n, 𝓐 n]) ω = (P[fun ω => h ω φ | J]) ω := by
    refine mean_eq_of_truncation hJL hLm hE (h2 φ) fun ε hε => ?_
    obtain ⟨N, ψ, C, Y, hC, hYm, hY2, hb⟩ := htr ε hε
    choose Q hQm hQ using fun i => hin _ hJL hLm hlim (ψ i)
    exact ⟨N, fun i ω => h ω (ψ i), C, Q, Y, fun i => ⟨h2 _, (hC i).1,
      fun ω hω => ((hC i).2 ω hω).1, hQm i, (hQ i).mono fun ω hω k =>
        hω ((hC i).2 ω k).1 ((hC i).2 ω k).2⟩, hYm, hY2, hb⟩
  obtain ⟨ns, hns, h3⟩ := descent hle ha hJS hS hE (h2 φ) hmean
  exact ⟨ns, hns, (ae_restrict_iff' ((hJL.trans hLm) _ hE)).2 h3⟩

/-- The three statements about admissible pairs give the descent. -/
theorem gap2_outline (hF : S43.U6_1a) (htr : Truncation) (hst : StageLaws)
    (hin : InteriorRecorded) : P1072.Gap2 := by
  intro _ _ Ω 𝒢 𝒦 flags mΩ P U V O hU hV c d h k T R G hp s t
  dsimp only
  intro φ
  have := hp.probability
  have h2 : ∀ φ : Test U, MemLp (fun ω => h ω φ) 2 P := fun φ => by
    have h1 := (P38.gff_second_moment hU.2 c φ).1
    rw [← P1019.fullGibbs_field_law hF hp.left] at h1
    exact h1.comp_measurePreserving ⟨hp.left.1, rfl⟩
  obtain ⟨𝓐, W', ha, hle, hS, hW', hex, hl⟩ := hst Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t
  exact descent_of_laws hU.2 hp.left.1 h2
    (cellEvent_measurable U V O h k T R hp.success s t) ha hle (fun n => le_sup_left) hS hW'
    (intersection_sub hp s t) hex hl (hin Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t) φ
    (htr Ω 𝒢 𝒦 flags P U V O hU hV c d h k T R G hp s t φ)

end CriticalFK.P1156
