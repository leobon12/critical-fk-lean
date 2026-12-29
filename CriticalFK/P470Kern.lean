import CriticalFK.P470Law

/-! P470, part 4: from the continuous tests of the canonical field to all invariant tests, at `γ = 2` (`P104Cont`, `P104Main`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction
namespace CriticalFK.P470
open S04 P91
open MoT.Anc6 (toStrip ofStrip)
open P104 (canonD model GoodD area mk1 mk1_eq smp thet ctest jInt canon total_pos cn lint_weight ext_mul_one)
open S05 (Split MarkedD total positiveSplits J MarkInvariant)
open LQGMetric (pairJ pairJInv CoordJ)

variable {A : Set HField}

/-- The representation under the disk law. -/
theorem jInt_rep {z : Split} (hz : z ∈ positiveSplits) {F : MarkedD → ℝ≥0∞} (hF : Measurable F) (hi : MarkInvariant 2 F) :
    jInt 2 F z = ∫⁻ d, F (model 2 (cn 2 d, z)) ∂J 2 z := by
  obtain ⟨A, -, hAF, -, hA⟩ := exists_fine
  have m1 : Measurable fun d : MarkedD => F (model 2 (cn 2 d, z)) :=
    hF.comp (measurable_model.comp ((P104.measurable_canon1 2).prodMk measurable_const))
  unfold P104.jInt
  rw [lint_J hz hF, lint_J hz m1]
  refine lintegral_congr_ae ?_
  filter_upwards [lam_circle, lam_fst (goodW_ae hA)] with q hx H
  obtain ⟨b1, b2, b3, b4⟩ := P104.thet_facts hz (H.circ hAF (total_pos hz)) hx
  have := (rep (d := thet 2 z q) (f := S04.diskField 2 (total z) q.1) rfl (hAF _ (H.mem _ (total_pos hz))) hx b1 b2 b3 b4).2 F hi
  rw [this]
  unfold P104.cn
  rw [mk1_eq b1]; rfl

theorem parent_ae (hAm : MeasurableSet A) (hAF : ∀ k ∈ A, Fine k)
    (hA : ∀ᵐ ω ∂shapeLaw 2, ∀ s : ℝ, 0 < s → ofStrip 2 (S04.diskField 2 s ω) ∈ A)
    {z : Split} (hz : z ∈ positiveSplits) : ∀ᵐ d ∂J 2 z, P104.Parent 2 A d := by
  classical
  have : StandardBorelSpace (FiniteMeasure ℂ) := P189.finite_standard
  have hm : MeasurableSet {d : MarkedD | P104.Parent 2 A d} := by
    have e : {d : MarkedD | P104.Parent 2 A d} = {d | d.1.1.2 = (diskState 2 d.1.1.1).2} ∩ ((fun d : MarkedD => ofStrip 2 d.1.1.1) ⁻¹' A ∩
        ({d | ‖d.1.2‖ = 1} ∩ ({d | ‖d.2‖ = 1} ∩ {d | d.1.2 = d.2}ᶜ))) := by
      ext d
      exact ⟨fun k => ⟨congrArg Prod.snd k.state, k.mem, k.src, k.tgt, k.ne⟩, fun k => ⟨Prod.ext rfl k.1, k.2.1, k.2.2.1, k.2.2.2.1, k.2.2.2.2⟩⟩
    rw [e]
    have m1 : Measurable fun d : MarkedD => d.1.1.1 := measurable_fst.fst.fst
    refine (measurableSet_eq_fun measurable_fst.fst.snd ((P130.measurable_state 2).comp m1).snd).inter
      ((((measurable_ofStrip 2).comp m1) hAm).inter ((measurableSet_eq_fun measurable_fst.snd.norm measurable_const).inter
        ((measurableSet_eq_fun measurable_snd.norm measurable_const).inter (measurableSet_eq_fun measurable_fst.snd measurable_snd).compl)))
  have h1 := lint_J hz (measurable_const.indicator hm.compl (f := fun _ => (1 : ℝ≥0∞)))
  have h2 : ∫⁻ q, ({d : MarkedD | P104.Parent 2 A d}ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) (thet 2 z q) ∂P104.lam 2 = 0 := by
    refine (lintegral_congr_ae (g := fun _ => 0) ?_).trans lintegral_zero
    filter_upwards [lam_circle, lam_fst (goodW_ae hA)] with q hx H
    obtain ⟨b1, b2, -, -⟩ := P104.thet_facts hz (H.circ hAF (total_pos hz)) hx
    have hP : P104.Parent 2 A (thet 2 z q) := ⟨rfl, H.mem _ (total_pos hz), hx, b1, b2⟩
    exact indicator_of_notMem (fun k : thet 2 z q ∈ {d : MarkedD | P104.Parent 2 A d}ᶜ => k hP) _
  rw [h2, lintegral_indicator hm.compl, lintegral_const, one_mul, Measure.restrict_apply_univ] at h1
  exact h1

/-- The canonical field of a good disk is good. -/
theorem parent_canon (hAi : ∀ g : DiskAut, ∀ k ∈ A, P88.moved 2 g k ∈ A) {d : MarkedD} (H : P104.Parent 2 A d) : cn 2 d ∈ A := by
  obtain ⟨g, h1, -⟩ := P104.canon_moved H.state H.tgt
  unfold P104.cn
  rw [mk1_eq H.tgt]
  show canonD 2 d ∈ A
  rw [h1]; exact hAi g _ H.mem

theorem J_le (z : Split) : J 2 z univ ≤ 1 := by
  show (S04.sampledRootLaw 2 _).map _ univ ≤ 1
  rw [Measure.map_apply (P91.measurable_mark _) MeasurableSet.univ]; exact P101.K_le (Or.inr rfl) _

theorem J_prob {z : Split} (hz : z ∈ positiveSplits) : IsProbabilityMeasure (J 2 z) := by
  have h := lint_J hz (F := fun _ => 1) measurable_const
  have := lam_prob
  simp only [lintegral_const, one_mul, measure_univ] at h
  exact ⟨h⟩

/-- The disk law as a kernel. -/
def jKer : Kernel Split MarkedD := ⟨J 2, P101.measurable_J (Or.inr rfl)⟩
instance : IsFiniteKernel jKer := ⟨⟨1, ENNReal.one_lt_top, J_le⟩⟩

theorem parent_good (hAF : ∀ k ∈ A, Fine k) {d : MarkedD} (H : P104.Parent 2 A d) : GoodD d := by
  have K := hAF _ H.mem
  have e : area d = AM (ofStrip 2 d.1.1.1) := by
    show ((d.1.1.2.1 : FiniteMeasure ℂ) : Measure ℂ) = _
    rw [H.state]; exact state_area K
  exact ⟨H.tgt, by rw [e]; exact AM_ball _, by rw [e]; exact AM_ne K⟩

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- **The last step**: from the continuous tests of the canonical field to all invariant tests. -/
theorem all_tests [IsFiniteMeasure ν] (hAm : MeasurableSet A) (hAF : ∀ k ∈ A, Fine k)
    (hAi : ∀ g : S04.DiskAut, ∀ k ∈ A, P88.moved 2 g k ∈ A) (hA : ∀ᵐ ω ∂shapeLaw 2, ∀ s : ℝ, 0 < s → ofStrip 2 (S04.diskField 2 s ω) ∈ A)
    {R : Ω → CoordJ → ℝ} (hR : AEMeasurable R ν) {Z : Ω → Split} (hZ : AEMeasurable Z ν) (hZp : ∀ᵐ p ∂ν, Z p ∈ positiveSplits)
    {w1 w2 : Ω → ℝ≥0∞} (hw1 : AEMeasurable w1 ν) (hw2 : AEMeasurable w2 ν) (h1 : ∀ p, w1 p ≤ 1)
    (key : ∀ (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) (ψ : Split →ᵇ ℝ≥0), (∀ v, Φ v ≤ 1) →
      ∫⁻ p, Φ (R p) * w1 p * ψ (Z p) ∂ν = ∫⁻ p, jInt 2 (ctest 2 Φ) (Z p) * w2 p * ψ (Z p) ∂ν)
    {F : MarkedD → ℝ≥0∞} (hF : Measurable F) (hFi : MarkInvariant 2 F) :
    (∀ᵐ p ∂ν, w1 p ≠ 0 → pairJInv hWin (R p) ∈ A) ∧
      ∫⁻ p, F (model 2 (pairJInv hWin (R p), Z p)) * w1 p ∂ν = ∫⁻ p, jInt 2 F (Z p) * w2 p ∂ν := by
  have hc : Measurable (cn 2) := P104.measurable_canon1 2
  have hpj := (LQGMetric.measurableEmbedding_pairJ hWin).measurable
  have hg : Measurable fun q : Split × MarkedD => (pairJ hWin (cn 2 q.2), q.1) := (hpj.comp (hc.comp measurable_snd)).prodMk measurable_fst
  set ρ1 : Measure ((CoordJ → ℝ) × Split) := (ν.withDensity w1).map fun p => (R p, Z p) with hρ1
  set ρ2 : Measure ((CoordJ → ℝ) × Split) := (((ν.withDensity w2).map Z) ⊗ₘ jKer).map fun q => (pairJ hWin (cn 2 q.2), q.1) with hρ2
  have l1 : ∀ {H : (CoordJ → ℝ) × Split → ℝ≥0∞}, Measurable H → ∫⁻ y, H y ∂ρ1 = ∫⁻ p, w1 p * H (R p, Z p) ∂ν := fun hH =>
    lint_weight hw1 (hR.prodMk hZ) hH
  have hsf : SFinite ((ν.withDensity w2).map Z) := inferInstance
  have l2 : ∀ {H : (CoordJ → ℝ) × Split → ℝ≥0∞}, Measurable H → ∫⁻ y, H y ∂ρ2 = ∫⁻ p, w2 p * ∫⁻ d, H (pairJ hWin (cn 2 d), Z p) ∂J 2 (Z p) ∂ν := fun {H} hH => by
    have hG : Measurable fun q : Split × MarkedD => H (pairJ hWin (cn 2 q.2), q.1) := hH.comp hg
    rw [hρ2, lintegral_map hH hg]
    refine (Measure.lintegral_compProd hG).trans ?_
    exact lint_weight hw2 hZ (Measurable.lintegral_kernel_prod_right' (κ := jKer) hG)
  have hfin : IsFiniteMeasure ρ1 := by
    have : IsFiniteMeasure (ν.withDensity w1) := isFiniteMeasure_withDensity (ne_top_of_le_ne_top (measure_ne_top ν univ)
      ((lintegral_mono h1).trans (by rw [lintegral_one])))
    infer_instance
  have hgood : ∀ᵐ p ∂ν, ∀ᵐ d ∂J 2 (Z p), GoodD d ∧ mk1 d.2 = d.2 :=
    hZp.mono fun p hp => (parent_ae hAm hAF hA hp).mono fun d H => ⟨parent_good hAF H, mk1_eq H.tgt⟩
  have hρ : ρ1 = ρ2 := by
    refine ext_mul_one fun Φ ψ hΦ => ?_
    have mH : Measurable fun y : (CoordJ → ℝ) × Split => ((Φ y.1 : ℝ≥0) : ℝ≥0∞) * ψ y.2 :=
      (Φ.continuous.measurable.comp measurable_fst).coe_nnreal_ennreal.mul (ψ.continuous.measurable.comp measurable_snd).coe_nnreal_ennreal
    rw [l1 mH, l2 mH]
    calc ∫⁻ p, w1 p * (Φ (R p) * ψ (Z p)) ∂ν = ∫⁻ p, Φ (R p) * w1 p * ψ (Z p) ∂ν := lintegral_congr fun p => by ring
      _ = ∫⁻ p, jInt 2 (ctest 2 Φ) (Z p) * w2 p * ψ (Z p) ∂ν := key Φ ψ hΦ
      _ = _ := lintegral_congr_ae (hgood.mono fun p hp => by
        simp only
        rw [lintegral_mul_const' _ _ ENNReal.coe_ne_top]
        have : jInt 2 (ctest 2 Φ) (Z p) = ∫⁻ d, Φ (pairJ hWin (cn 2 d)) ∂J 2 (Z p) := lintegral_congr_ae (hp.mono fun d hd => by
          show ctest 2 Φ d = ((Φ (pairJ hWin (canon 2 (S05.unitField 2 d.1.1) (area d) (mk1 d.2))) : ℝ≥0) : ℝ≥0∞)
          rw [hd.2]; exact ite_eq_left hd.1)
        rw [this]; ring)
  constructor
  · have mS : MeasurableSet {y : (CoordJ → ℝ) × Split | pairJInv hWin y.1 ∈ Aᶜ} :=
      ((LQGMetric.measurable_pairJInv hWin).comp measurable_fst) hAm.compl
    have mH : Measurable ({y : (CoordJ → ℝ) × Split | pairJInv hWin y.1 ∈ Aᶜ}.indicator fun _ => (1 : ℝ≥0∞)) := measurable_const.indicator mS
    have h2 := l2 mH
    rw [← hρ, l1 mH] at h2
    have h3 : ∫⁻ p, w2 p * ∫⁻ d, {y : (CoordJ → ℝ) × Split | pairJInv hWin y.1 ∈ Aᶜ}.indicator (fun _ => (1 : ℝ≥0∞)) (pairJ hWin (cn 2 d), Z p) ∂J 2 (Z p) ∂ν = 0 := by
      refine (lintegral_congr_ae (g := fun _ => 0) (hZp.mono fun p hp => ?_)).trans lintegral_zero
      have : ∫⁻ d, {y : (CoordJ → ℝ) × Split | pairJInv hWin y.1 ∈ Aᶜ}.indicator (fun _ => (1 : ℝ≥0∞)) (pairJ hWin (cn 2 d), Z p) ∂J 2 (Z p) = 0 := by
        refine (lintegral_congr_ae (g := fun _ => 0) ((parent_ae hAm hAF hA hp).mono fun d hd => ?_)).trans lintegral_zero
        refine indicator_of_notMem (fun k => ?_) _
        change pairJInv hWin (pairJ hWin (cn 2 d)) ∈ Aᶜ at k
        rw [LQGMetric.pairJInv_pairJ] at k; exact k (parent_canon hAi hd)
      simp only [this, mul_zero]
    rw [h3] at h2
    have h4 := (lintegral_eq_zero_iff' (hw1.mul (mH.comp_aemeasurable (hR.prodMk hZ)))).1 h2
    filter_upwards [h4] with p hp hne
    by_contra hnA
    have h5 : w1 p * ({y : (CoordJ → ℝ) × Split | pairJInv hWin y.1 ∈ Aᶜ}.indicator (fun _ => (1 : ℝ≥0∞))) (R p, Z p) = 0 := hp
    rw [indicator_of_mem (show (R p, Z p) ∈ {y : (CoordJ → ℝ) × Split | pairJInv hWin y.1 ∈ Aᶜ} from hnA), mul_one] at h5
    exact hne h5
  · have mH : Measurable fun y : (CoordJ → ℝ) × Split => F (model 2 (pairJInv hWin y.1, y.2)) :=
      hF.comp (measurable_model.comp (((LQGMetric.measurable_pairJInv hWin).comp measurable_fst).prodMk measurable_snd))
    have h2 := l2 mH
    rw [← hρ, l1 mH] at h2
    calc ∫⁻ p, F (model 2 (pairJInv hWin (R p), Z p)) * w1 p ∂ν = ∫⁻ p, w1 p * F (model 2 (pairJInv hWin (R p), Z p)) ∂ν :=
          lintegral_congr fun p => mul_comm _ _
      _ = _ := h2
      _ = _ := lintegral_congr_ae (hZp.mono fun p hp => by
        simp only [LQGMetric.pairJInv_pairJ]
        rw [jInt_rep hp hF hFi, mul_comm])

end CriticalFK.P470
