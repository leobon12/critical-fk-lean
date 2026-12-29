import CriticalFK.P211Node
import IGBlueprint.Lib.CondKernelAe
import MoT.S05M2

/-! P211: revealing finitely many layers in disjoint free windows; past data are frozen under the
conditional kernel. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric Metric
open scoped ENNReal Classical
namespace CriticalFK.P211
open S10
open InteractingSLE.GFF (testIncl coe_testIncl)

variable {U : Window} {Ω : Type}

section frozen
variable {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

theorem window_ext {V W : Window} (h : ∀ (q : ℚ × ℚ) (r : ℚ), 0 < r →
    (closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points V ↔ closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points W)) :
    V = W := by
  have key : ∀ {A B : Window}, (∀ (q : ℚ × ℚ) (r : ℚ), 0 < r →
      (closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points A → closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points B)) →
      points A ⊆ points B := by
    intro A B hAB z hz
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 A.isOpen z hz
    obtain ⟨r, hr0, hr⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by positivity)
    have hr0' : (0 : ℚ) < r := by exact_mod_cast hr0
    obtain ⟨n, hn⟩ := Metric.denseRange_iff.1 P202.denseRange_rationalPoint z r hr0
    have hq : ∃ q : ℚ × ℚ, MoT.S05M2.rpt q = rationalPoint n := by
      refine ⟨(Encodable.decode (α := ℚ × ℚ) n).getD (0, 0), ?_⟩
      apply Complex.ext <;> simp [MoT.S05M2.rpt, rationalPoint]
    obtain ⟨q, hq⟩ := hq
    refine hAB q r hr0' (fun w hw => hb ?_) ?_
    · rw [hq] at hw
      have := dist_triangle w (rationalPoint n) z
      rw [mem_ball]
      have h1 := mem_closedBall.1 hw
      rw [dist_comm z] at hn
      linarith
    · rw [hq]; exact mem_closedBall.2 hn.le
  exact TopologicalSpace.Opens.ext (Subset.antisymm (key fun q r hr => (h q r hr).1) (key fun q r hr => (h q r hr).2))

/-- A window of the past is constant under the conditional kernel. -/
theorem frozen_window (h𝒢 : 𝒢 ≤ mΩ) {D : Ω → Window} (hD : Measurable[𝒢] D) :
    ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P 𝒢 ω₀, D ω = D ω₀ := by
  have h1 : ∀ᵐ ω₀ ∂P, ∀ q : ℚ × ℚ, ∀ r : ℚ, ∀ᵐ ω ∂condExpKernel P 𝒢 ω₀,
      (closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points (D ω) ↔
        closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points (D ω₀)) := by
    refine ae_all_iff.2 fun q => ae_all_iff.2 fun r => ?_
    have hm : MeasurableSet[𝒢] {ω | closedBall (MoT.S05M2.rpt q) (r : ℝ) ⊆ points (D ω)} :=
      hD (MoT.S05M2.meas_sub (isCompact_closedBall _ _))
    exact Lib.CondKernelAe.ae_ae_mem_iff hm (h𝒢 _ hm)
  filter_upwards [h1] with ω₀ h
  filter_upwards [ae_all_iff.2 fun q => ae_all_iff.2 (h q)] with ω hω
  exact window_ext fun q r _ => hω q r

theorem frozen_real (h𝒢 : 𝒢 ≤ mΩ) {f : Ω → ℝ} (hf : Measurable[𝒢] f) :
    ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P 𝒢 ω₀, f ω = f ω₀ := by
  have h1 : ∀ᵐ ω₀ ∂P, ∀ q : ℚ, ∀ᵐ ω ∂condExpKernel P 𝒢 ω₀, (f ω ≤ q ↔ f ω₀ ≤ q) := by
    refine ae_all_iff.2 fun q => ?_
    have hm : MeasurableSet[𝒢] {ω | f ω ≤ (q : ℝ)} := hf measurableSet_Iic
    exact Lib.CondKernelAe.ae_ae_mem_iff hm (h𝒢 _ hm)
  filter_upwards [h1] with ω₀ h
  filter_upwards [ae_all_iff.2 h] with ω hω
  refine le_antisymm (le_of_forall_rat_lt_imp_le ?_) (le_of_forall_rat_lt_imp_le ?_)
  · intro q hq
    by_contra hc
    exact absurd ((hω q).2 (not_le.1 hc).le) (not_le.2 hq)
  · intro q hq
    by_contra hc
    exact absurd ((hω q).1 (not_le.1 hc).le) (not_le.2 hq)

end frozen

variable [MeasurableSpace Ω] {K : Measure Ω} [IsProbabilityMeasure K] {X : Ω → Fld U}

/-- The tests of one window. -/
def loc (D : Window) (φ : Test U) : Test D := if h : tsupport φ ⊆ points D then sh φ h else 0

theorem loc_eval {D : Window} (hD : D ≤ U) (φ : Test U) (h : tsupport φ ⊆ points D) (T : Fld U) :
    restrictField D T (loc D φ) = T φ := by
  rw [loc, dite_eq_left h, Lib.N37_4Fin.part_apply hD T, incl_sh hD]

/-- **Finitely many layers in disjoint free windows.** -/
theorem core (hX : Measurable X) (hU : ZBAdmissible U) {r : ℕ} {D : Fin r → Window} {μ : Fin r → ℝ}
    {α β : ℝ} (hd : Disj D) (hle : un D ≤ U)
    (hK : (K.map X).map (restrictField (un D)) = gffLaw (un D) (pw D μ))
    (ht : ∀ i, TwoValuedMap (D i) (μ i) α β (twoValued (D i) (μ i) α β))
    {m : ℕ} (φ : Fin m → Test U) (j : Fin m → Fin r) (n : Fin m → ℕ)
    (hinj : Function.Injective fun k => (j k, n k)) {B : Fin r → Set Layer}
    (hB : ∀ i, MeasurableSet (B i)) :
    let L := fun i ω => twoValued (D i) (μ i) α β (restrictField (D i) (X ω))
    let S := {ω | (∀ i, L i ω ∈ B i) ∧ ∀ k, tsupport (φ k) ⊆ points (cell (D (j k)) (L (j k) ω) (n k))}
    ∫ ω in S, cis (∑ k, X ω (φ k)) ∂K =
      ∫ ω in S, charGaussian (∑ k, (L (j k) ω).label (n k) * mass (φ k))
        (∑ k, greenCov (points (cell (D (j k)) (L (j k) ω) (n k))) (φ k) (φ k)) ∂K := by
  intro L S
  by_cases hs : ∀ k, tsupport (φ k) ⊆ points (D (j k))
  swap
  · have : S = ∅ := by
      refine eq_empty_of_forall_notMem fun ω hω => hs fun k => (hω.2 k).trans (P202.cell_le' _ _ _)
    rw [this]; simp
  have hDU : ∀ i, D i ≤ U := fun i => (le_un D i).trans hle
  obtain ⟨h1, h2⟩ := parts hd hU hle μ hK
  have hr : ∀ i, Measurable fun T : Fld U => restrictField (D i) T := fun i => Lib.N2_3R.measurable_restrictField (hDU i)
  set s : Fin r → Finset (Fin m) := fun i => Finset.univ.filter fun k => j k = i
  set C : Fin r → Set Layer := fun i => B i ∩ {A | ∀ k ∈ s i, tsupport (φ k) ⊆ points (cell (D i) A (n k))}
  have hC : ∀ i, MeasurableSet (C i) := fun i => (hB i).inter (by
    have e : {A : Layer | ∀ k ∈ s i, tsupport (φ k) ⊆ points (cell (D i) A (n k))} =
        ⋂ k ∈ s i, {A | tsupport (φ k) ⊆ points (cell (D i) A (n k))} := by ext; simp
    rw [e]
    exact Finset.measurableSet_biInter _ fun k _ =>
      ((P202.measurable_cell (n k)).comp (measurable_const.prodMk measurable_id))
        (MoT.S05M2.meas_sub (φ k).hasCompactSupport.isCompact))
  let tv : (i : Fin r) → Fld (D i) → Layer := fun i => twoValued (D i) (μ i) α β
  let ψ : (i : Fin r) → Fin m → Test (D i) := fun i k => loc (D i) (φ k)
  have hψ : ∀ i, ∀ k ∈ s i, (ψ i k : ℂ → ℝ) = φ k := fun i k hk => by
    have : j k = i := (Finset.mem_filter.1 hk).2
    have h' : tsupport (φ k) ⊆ points (D i) := this ▸ hs k
    show ⇑(loc (D i) (φ k)) = _
    rw [loc, dite_eq_left h']; rfl
  let F : (i : Fin r) → Fld (D i) → ℂ := fun i => (tv i ⁻¹' C i).indicator fun T => cis (∑ k ∈ s i, T (ψ i k))
  let G : (i : Fin r) → Fld (D i) → ℂ := fun i => (tv i ⁻¹' C i).indicator fun T =>
    charGaussian (∑ k ∈ s i, (tv i T).label (n k) * mass (ψ i k))
      (∑ k ∈ s i, greenCov (points (cell (D i) (tv i T) (n k))) (ψ i k) (ψ i k))
  have hadm : ∀ i, ZBAdmissible (D i) := fun i => InteractingSLE.GFF.zbAdmissible_mono (hDU i) hU
  have hm : ∀ i, MeasurableSet (tv i ⁻¹' C i) := fun i => (ht i).1 (hC i)
  have hFG : ∀ i, ∫ T, F i T ∂gffLaw (D i) (fun _ => μ i) = ∫ T, G i T ∂gffLaw (D i) (fun _ => μ i) := fun i => by
    rw [integral_indicator (hm i), integral_indicator (hm i)]
    refine node_id' (hadm i) (ht i) (fun a ha b hb hab => hinj ?_) (ψ i) (hC i) fun A hA k hk => ?_
    · have h1 : j a = i := (Finset.mem_filter.1 ha).2
      have h2 : j b = i := (Finset.mem_filter.1 hb).2
      exact Prod.ext (h1.trans h2.symm) hab
    · rw [hψ i k hk]; exact hA.2 k hk
  have hSiff : ∀ ω, ω ∈ S ↔ ∀ i, L i ω ∈ C i := fun ω => by
    constructor
    · intro h i
      refine ⟨h.1 i, fun k hk => ?_⟩
      have : j k = i := (Finset.mem_filter.1 hk).2
      subst this; exact h.2 k
    · intro h
      exact ⟨fun i => (h i).1, fun k => (h (j k)).2 k (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)⟩
  have hfib : ∀ f : Fin m → ℝ, ∑ i, ∑ k ∈ s i, f k = ∑ k, f k := fun f =>
    Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) f
  have hSm : MeasurableSet S := by
    have e : S = ⋂ i, L i ⁻¹' C i := by ext ω; rw [hSiff, mem_iInter]; rfl
    rw [e]
    exact MeasurableSet.iInter fun i => ((ht i).1.comp ((hr i).comp hX)) (hC i)
  have hFp : ∀ ω, S.indicator (fun ω => cis (∑ k, X ω (φ k))) ω = ∏ i, F i (restrictField (D i) (X ω)) := fun ω => by
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω, ← hfib, cis_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      refine Eq.trans ?_ (indicator_of_mem (show restrictField (D i) (X ω) ∈ tv i ⁻¹' C i from (hSiff ω).1 hω i) _).symm
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      have : j k = i := (Finset.mem_filter.1 hk).2
      exact (loc_eval (hDU i) (φ k) (this ▸ hs k) _).symm
    · rw [indicator_of_notMem hω]
      have : ∃ i, L i ω ∉ C i := by by_contra hc; push Not at hc; exact hω ((hSiff ω).2 hc)
      obtain ⟨i, hi⟩ := this
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem (s := tv i ⁻¹' C i) hi _)).symm
  have hGp : ∀ ω, S.indicator (fun ω => charGaussian (∑ k, (L (j k) ω).label (n k) * mass (φ k))
        (∑ k, greenCov (points (cell (D (j k)) (L (j k) ω) (n k))) (φ k) (φ k))) ω =
      ∏ i, G i (restrictField (D i) (X ω)) := fun ω => by
    by_cases hω : ω ∈ S
    · rw [indicator_of_mem hω, ← hfib, ← hfib, ← charG_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      refine Eq.trans ?_ (indicator_of_mem (show restrictField (D i) (X ω) ∈ tv i ⁻¹' C i from (hSiff ω).1 hω i) _).symm
      congr 1
      · refine Finset.sum_congr rfl fun k hk => ?_
        have : j k = i := (Finset.mem_filter.1 hk).2
        subst this
        show _ = _ * (∫ z, (ψ (j k) k : ℂ → ℝ) z)
        rw [hψ _ k hk]; rfl
      · refine Finset.sum_congr rfl fun k hk => ?_
        have : j k = i := (Finset.mem_filter.1 hk).2
        rw [hψ i k hk]
        subst this; rfl
    · rw [indicator_of_notMem hω]
      have : ∃ i, L i ω ∉ C i := by by_contra hc; push Not at hc; exact hω ((hSiff ω).2 hc)
      obtain ⟨i, hi⟩ := this
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem (s := tv i ⁻¹' C i) hi _)).symm
  have hFm : ∀ i, Measurable (F i) := fun i => Measurable.indicator
    (meas_cis.comp (Finset.measurable_sum _ fun k _ => measurable_distOn_apply _)) (hm i)
  have hGm : ∀ i, AEStronglyMeasurable (G i) (gffLaw (D i) fun _ => μ i) := fun i => by
    refine AEStronglyMeasurable.indicator ?_ (hm i)
    have hc : Measurable fun p : ℝ × ℝ => charGaussian p.1 p.2 := by
      have : Continuous fun p : ℝ × ℝ => charGaussian p.1 p.2 := by unfold charGaussian; fun_prop
      exact this.measurable
    have ha : Measurable fun T => ∑ k ∈ s i, (tv i T).label (n k) * mass (ψ i k) :=
      Finset.measurable_sum _ fun k _ => ((P202.measurable_label_apply (n k)).comp (ht i).1).mul_const _
    have hb : AEMeasurable (fun T => ∑ k ∈ s i, greenCov (points (cell (D i) (tv i T) (n k))) (ψ i k) (ψ i k))
        (gffLaw (D i) fun _ => μ i) := by
      refine Finset.aemeasurable_fun_sum _ fun k _ => ?_
      have hcm : Measurable fun T => cell (D i) (tv i T) (n k) :=
        (P202.measurable_cell (n k)).comp (measurable_const.prodMk (ht i).1)
      exact (Lib.N25_1.aemeasurable_greenCov_window ((ae_map_iff hcm.aemeasurable
        (Lib.N25_1.measurableSet_le_window (D i))).2 (ae_of_all _ fun T => P202.cell_le' _ _ _)) (ψ i k)).comp_measurable hcm
    exact (hc.comp_aemeasurable (ha.aemeasurable.prodMk hb)).aestronglyMeasurable
  have hKp : IsProbabilityMeasure (K.map X) := ⟨by rw [Measure.map_apply hX MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hprod : ∀ H : (i : Fin r) → Fld (D i) → ℂ, (∀ i, AEStronglyMeasurable (H i) (gffLaw (D i) fun _ => μ i)) →
      ∫ ω, ∏ i, H i (restrictField (D i) (X ω)) ∂K = ∏ i, ∫ T, H i T ∂gffLaw (D i) (fun _ => μ i) := fun H hH => by
    have hH' : ∀ i, AEStronglyMeasurable (H i) ((K.map X).map (restrictField (D i))) := fun i => by rw [h1 i]; exact hH i
    have e1 := h2.integral_fun_prod_comp (fun i => (hr i).aemeasurable) hH'
    have e2 : ∀ i, ∫ T, H i (restrictField (D i) T) ∂(K.map X) = ∫ T, H i T ∂gffLaw (D i) (fun _ => μ i) := fun i => by
      rw [← h1 i, integral_map (hr i).aemeasurable (hH' i)]
    simp only [e2] at e1
    rw [← e1, integral_map hX.aemeasurable]
    exact Finset.aestronglyMeasurable_fun_prod _ fun i _ => (hH' i).comp_measurable (hr i)
  rw [← integral_indicator hSm, ← integral_indicator hSm]
  simp only [hFp, hGp]
  rw [hprod F fun i => (hFm i).aestronglyMeasurable, hprod G hGm]
  exact Finset.prod_congr rfl fun i _ => hFG i

end CriticalFK.P211
