import CriticalFK.P1142Cut
import CriticalFK.P1142Rec

/-! P1142: a pairing of the mean given the union is recorded as soon as the pairings with the
tests supported off one of the two sets are recorded. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric Complex MeasureTheory TopologicalSpace
open scoped ENNReal
open QuantumZipper (H zeroGFFTestCov)
open LQGMetric (DistOn TestOn measurable_distOn_apply)
open InteractingSLE InteractingSLE.GFF InteractingSLE.LocalSets
namespace CriticalFK.P1142
open P25

variable {Ω : Type} {𝒢 𝒥 ℋ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
  {h gD gC : Ω → DistOn upperHalfPlaneOpens} {D C : Ω → Set ℂ} {vD vC : Ω → ℂ → ℝ}

/-- One test given the record. -/
theorem condGauss_test (hD : LSet 𝒢 P h D gD vD) (ψ : HT) :
    CondGauss 𝒢 P (fun ω => h ω ψ) (fun ω => gD ω ψ) fun ω => zeroGFFTestCov (H \ D ω) ψ ψ := by
  have hcov : Measurable[𝒢] fun ω => zeroGFFTestCov (H \ D ω) ψ ψ :=
    @LocalExt.measurable_zeroGFFTestCov_compl_random Ω 𝒢 D hD.meas hD.rel (fun _ => ψ)
      (fun _ => ψ) (fun _ => measurable_const) fun _ => measurable_const
  exact ⟨hD.le, (measurable_distOn_apply _).comp hD.gm, hcov,
    fun ω => zeroGFFTestCov_self_nonneg (hD.rel ω).2 sdiff_subset _, fun t =>
    condCharFun_of_isCondZeroBoundaryGFF hD.cond
      (Eventually.of_forall fun ω => ⟨(hD.rel ω).2, sdiff_subset⟩) ψ
      (Eventually.of_forall fun ω => rfl) t⟩

theorem sum_fib {Ω ι M : Type} [Fintype ι] [AddCommMonoid M] (I : Ω → ι) (X : ι → Ω → M)
    (ω : Ω) : ∑ J, {ω | I ω = J}.indicator (X J) ω = X (I ω) ω := by
  classical
  refine (Finset.sum_eq_single_of_mem (I ω) (Finset.mem_univ _) fun J _ hJ => ?_).trans ?_
  · exact indicator_of_notMem (s := {ω | I ω = J}) (fun h => hJ (show I ω = J from h).symm) _
  · exact indicator_of_mem (s := {ω' | I ω' = I ω}) rfl _

theorem le_meas {Ω : Type} [MeasurableSpace Ω] {Z : Ω → ℝ} (h : Measurable Z) (c : ℝ) :
    MeasurableSet {ω | Z ω ≤ c} := measurableSet_le h measurable_const

theorem one_meas {Ω : Type} [MeasurableSpace Ω] {F : Set Ω} (h : MeasurableSet F) :
    Measurable (F.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator h

theorem meas_sum_cov {Ω : Type} [MeasurableSpace Ω] {A : Ω → Set ℂ}
    (hA : Measurable[_, hittingSigma] A) (hAc : ∀ ω, A ω ⊆ H ∧ IsOpen (H \ A ω)) {N : ℕ}
    (c : Fin N → ℂ) (r : ℝ) (ψ : Finset (Fin N) → HT) :
    Measurable fun ω => zeroGFFTestCov (H \ A ω) (ψ (hit c r (A ω))) (ψ (hit c r (A ω))) := by
  classical
  have e : (fun ω => zeroGFFTestCov (H \ A ω) (ψ (hit c r (A ω))) (ψ (hit c r (A ω)))) =
      fun ω => ∑ I, {ω | hit c r (A ω) = I}.indicator
        (fun ω => zeroGFFTestCov (H \ A ω) (ψ I) (ψ I)) ω := by
    funext ω
    exact (sum_fib (fun ω => hit c r (A ω))
      (fun I ω => zeroGFFTestCov (H \ A ω) (ψ I) (ψ I)) ω).symm
  rw [e]
  refine Finset.measurable_sum _ fun I _ => Measurable.indicator ?_ (measurable_hit hA c r I)
  exact LocalExt.measurable_zeroGFFTestCov_compl_random hA hAc (fun _ => measurable_const)
    fun _ => measurable_const

theorem reduce [IsProbabilityMeasure P] (hh : Measurable h) (hD : LSet 𝒢 P h D gD vD)
    (hC : LSet ℋ P h C gC vC) (h1 : 𝒢 ≤ 𝒥) (h2 : 𝒥 ≤ ℋ) {E : Set Ω} (hE : MeasurableSet[𝒥] E)
    (φ : HT)
    (key : ∀ (ψ : HT) (E' : Set Ω), MeasurableSet[𝒥] E' → E' ⊆ E → tsupport ψ ⊆ tsupport φ →
      (∀ ω ∈ E', tsupport ψ ⊆ H \ D ω) → Rec 𝒥 P (E'.indicator fun ω => gC ω ψ)) :
    Rec 𝒥 P (E.indicator fun ω => gC ω φ) := by
  classical
  have mD : Measurable[mΩ, hittingSigma] D := hD.meas.mono hD.le le_rfl
  -- the cut-offs at all scales
  have hr : ∀ n, 0 < dn n := dn_pos
  choose N c η hcut using fun n => exists_cut φ (hr n)
  let I : (n : ℕ) → Ω → Finset (Fin (N n)) := fun n ω => hit (c n) (dn n) (D ω)
  have mI : ∀ n J, MeasurableSet[𝒢] {ω | I n ω = J} := fun n J =>
    @measurable_hit _ Ω 𝒢 D hD.meas (c n) (dn n) J
  let V : ℕ → Ω → ℝ := fun n ω =>
    zeroGFFTestCov (H \ D ω) (φ - η n (I n ω) : HT) (φ - η n (I n ω) : HT)
  have mV : ∀ n, Measurable (V n) := fun n =>
    meas_sum_cov mD hD.rel (c n) (dn n) fun J => φ - η n J
  have V0 : ∀ n ω, 0 ≤ V n ω := fun n ω =>
    zeroGFFTestCov_self_nonneg (hD.rel ω).2 sdiff_subset _
  have limV : ∀ ω, Tendsto (fun n => V n ω) atTop (𝓝 0) := fun ω => by
    refine (tendsto_green (hD.rel ω).2 sdiff_subset φ (fun n => η n (I n ω))
      (fun n z => (hcut n).le _ z) ?_).1
    refine (ae_restrict_iff' (hD.rel ω).2.measurableSet).2 (Eventually.of_forall fun x hx => ?_)
    obtain ⟨s, hs, hsub⟩ := Metric.isOpen_iff.1 (hD.rel ω).2 x hx
    refine tendsto_const_nhds.congr' ?_
    have h0 : Tendsto (fun n => 4 * dn n) atTop (𝓝 0) := by
      simpa using (tendsto_nhdsWithin_iff.1 dn_lim).1.const_mul 4
    filter_upwards [h0.eventually (gt_mem_nhds hs)] with n hn
    exact ((hcut n).eq_of hsub hn.le).symm
  refine Rec.approx fun ε hε hεt => ?_
  have he2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  -- the bound of the variance
  obtain ⟨e, he0, hee⟩ : ∃ e : ℝ, 0 < e ∧ ENNReal.ofReal (4 * e) ≤ ε / 2 * ε := by
    have hp : 0 < ε / 2 * ε := ENNReal.mul_pos he2.ne' hε.ne'
    have hl : Tendsto (fun n => ENNReal.ofReal (4 * dn n)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((tendsto_nhdsWithin_iff.1 dn_lim).1.const_mul 4)
      simpa using this
    obtain ⟨n, hn⟩ := (hl.eventually (gt_mem_nhds hp)).exists
    exact ⟨dn n, dn_pos n, hn.le⟩
  have hme := tendstoInMeasure_of_tendsto_ae (μ := P) (f := V) (g := fun _ => 0)
    (fun n => (mV n).aestronglyMeasurable) (Eventually.of_forall limV)
  obtain ⟨n, hn⟩ := ((hme (ENNReal.ofReal (e ^ 2)) (ENNReal.ofReal_pos.2 (by positivity))).eventually
    (gt_mem_nhds he2)).exists
  let F : Finset (Fin (N n)) → Set Ω := fun J => {ω | I n ω = J}
  have FJ : ∀ J, MeasurableSet[𝒥] (F J) := fun J => h1 _ (mI n J)
  let Z : Ω → ℝ := fun ω => (∑ J, (E ∩ F J).indicator (fun ω => gD ω (φ - η n J : HT)) ω) +
    ∑ J, (E ∩ F J).indicator (fun ω => gC ω (η n J)) ω
  have hZ : Rec 𝒥 P Z := by
    refine Rec.add (Rec.sum _ fun J _ => ?_) (Rec.sum _ fun J _ => ?_)
    · refine Rec.indicator (Rec.of_meas ?_) (MeasurableSet.inter hE (FJ J))
      exact (measurable_distOn_apply _).comp (hD.gm.mono h1 le_rfl)
    · refine key _ _ (MeasurableSet.inter hE (FJ J)) inter_subset_left ((hcut n).supp J) ?_
      rintro ω ⟨-, hω⟩
      have hω' : hit (c n) (dn n) (D ω) = J := hω
      have := (hcut n).off (hr n) (D ω) (hD.rel ω).1
      rwa [hω'] at this
  refine ⟨Z, hZ, ?_⟩
  -- the error at one sample point
  let G : Ω → ℝ≥0∞ := fun ω => ∑ J, (F J).indicator (fun _ => (1 : ℝ≥0∞)) ω *
    {ω | zeroGFFTestCov (H \ D ω) (φ - η n J : HT) (φ - η n J : HT) ≤ e ^ 2}.indicator
      (fun ω => ENNReal.ofReal |gC ω (φ - η n J : HT) - gD ω (φ - η n J : HT)|) ω
  have hdiff : ∀ ω, V n ω ≤ e ^ 2 →
      ENNReal.ofReal |E.indicator (fun ω => gC ω φ) ω - Z ω| ≤ G ω := by
    intro ω hV
    have s1 : ∀ X : Finset (Fin (N n)) → Ω → ℝ,
        ∑ J, (E ∩ F J).indicator (X J) ω = E.indicator (X (I n ω)) ω := fun X => by
      by_cases hω : ω ∈ E
      · rw [indicator_of_mem hω, ← sum_fib (I n) X ω]
        refine Finset.sum_congr rfl fun J _ => ?_
        by_cases hJ : ω ∈ F J
        · rw [indicator_of_mem (show ω ∈ E ∩ F J from ⟨hω, hJ⟩)]; exact (indicator_of_mem hJ _).symm
        · rw [indicator_of_notMem fun h => hJ h.2]; exact (indicator_of_notMem hJ _).symm
      · rw [indicator_of_notMem hω]
        exact Finset.sum_eq_zero fun J _ => indicator_of_notMem (fun h => hω h.1) _
    have s2 : ENNReal.ofReal |gC ω (φ - η n (I n ω) : HT) - gD ω (φ - η n (I n ω) : HT)| ≤ G ω := by
      refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun _ _ => zero_le)
        (Finset.mem_univ (I n ω)))
      rw [indicator_of_mem (show ω ∈ F (I n ω) from rfl), one_mul,
        indicator_of_mem (show ω ∈ {ω' | zeroGFFTestCov (H \ D ω') (φ - η n (I n ω) : HT)
          (φ - η n (I n ω) : HT) ≤ e ^ 2} from hV)]
    simp only [Z]
    rw [s1 fun J ω => gD ω (φ - η n J : HT), s1 fun J ω => gC ω (η n J)]
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω, indicator_of_mem hω, indicator_of_mem hω]
      refine le_trans (le_of_eq ?_) s2
      rw [map_sub (gC ω)]
      congr 2; ring
    · rw [indicator_of_notMem hω, indicator_of_notMem hω, indicator_of_notMem hω]; simp
  have hEm : ∀ J, MeasurableSet[𝒢]
      {ω | zeroGFFTestCov (H \ D ω) (φ - η n J : HT) (φ - η n J : HT) ≤ e ^ 2} := fun J =>
    @le_meas Ω 𝒢 _ (condGauss_test hD _).varM _
  have hgm : ∀ {g : Ω → DistOn upperHalfPlaneOpens} (_ : Measurable g) (ψ : HT),
      Measurable fun ω => g ω ψ := fun hg ψ => (measurable_distOn_apply ψ).comp hg
  have mT : ∀ J, Measurable fun ω => (F J).indicator (fun _ => (1 : ℝ≥0∞)) ω *
    {ω | zeroGFFTestCov (H \ D ω) (φ - η n J : HT) (φ - η n J : HT) ≤ e ^ 2}.indicator
      (fun ω => ENNReal.ofReal |gC ω (φ - η n J : HT) - gD ω (φ - η n J : HT)|) ω := fun J =>
    (measurable_const.indicator (hD.le _ (mI n J))).mul
      ((ENNReal.measurable_ofReal.comp (measurable_norm.comp
        ((hgm (hC.gm.mono hC.le le_rfl) _).sub (hgm (hD.gm.mono hD.le le_rfl) _)))).indicator
        (hD.le _ (hEm J)))
  have mG : Measurable G := Finset.measurable_sum _ fun J _ => mT J
  have iG : ∫⁻ ω, G ω ∂P ≤ ENNReal.ofReal (4 * e) := by
    rw [lintegral_finsetSum _ fun J _ => mT J]
    calc _ ≤ ∑ J, ENNReal.ofReal (4 * e) * ∫⁻ ω, (F J).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
          refine Finset.sum_le_sum fun J _ => ?_
          refine w_abs (hgm hh _) (condGauss_test hD (φ - η n J)) (condGauss_test hC (φ - η n J))
            (h1.trans h2) (@one_meas Ω 𝒢 _ (mI n J)) (h1.trans h2 _ (hEm J)) he0 fun ω hω => ?_
          have h3 : zeroGFFTestCov (H \ D ω) (φ - η n J : HT) (φ - η n J : HT) ≤ e ^ 2 := hω
          have h4 := (condGauss_test hC (φ - η n J)).var0 ω
          linarith
      _ = ENNReal.ofReal (4 * e) * ∫⁻ ω, ∑ J, (F J).indicator (fun _ => (1 : ℝ≥0∞)) ω ∂P := by
          rw [← Finset.mul_sum, lintegral_finsetSum _ fun J _ =>
            measurable_const.indicator (hD.le _ (mI n J))]
      _ = ENNReal.ofReal (4 * e) := by
          have : ∀ ω, ∑ J, (F J).indicator (fun _ => (1 : ℝ≥0∞)) ω = 1 := fun ω =>
            sum_fib (I n) (fun _ _ => (1 : ℝ≥0∞)) ω
          simp [this]
  have hsub : {ω | ε ≤ ENNReal.ofReal |E.indicator (fun ω => gC ω φ) ω - Z ω|} ⊆
      {ω | ENNReal.ofReal (e ^ 2) ≤ edist (V n ω) 0} ∪ {ω | ε ≤ G ω} := by
    intro ω hω
    by_cases hV : V n ω ≤ e ^ 2
    · exact Or.inr (le_trans hω (hdiff ω hV))
    · refine Or.inl ?_
      show ENNReal.ofReal (e ^ 2) ≤ edist (V n ω) 0
      rw [edist_dist, dist_zero_right, Real.norm_of_nonneg (V0 n ω)]
      exact ENNReal.ofReal_le_ofReal (not_le.1 hV).le
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := by
        refine add_le_add hn.le ?_
        refine (meas_ge_le_lintegral_div mG.aemeasurable hε.ne' hεt).trans ?_
        exact ENNReal.div_le_of_le_mul (iG.trans hee)
    _ = ε := ENNReal.add_halves ε

end CriticalFK.P1142
