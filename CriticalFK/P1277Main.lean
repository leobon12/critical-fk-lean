import CriticalFK.P1205Plan
import CriticalFK.P1165Weights
import CriticalFK.P1277Pi
import CriticalFK.P1277Meas
import CriticalFK.P1277Fibre

/-! P1277: the field in one cell of the tree of a disk is fresh, given the earlier generations and
the field without its part in the cell; and also given the first layer of the cell. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open IGBlueprint.Lib.N27_1Fin (norm_cis_one)
open scoped Classical ENNReal
namespace CriticalFK.P1277
open S10 P38 P201 P203 P1205

variable {χ : ℕ → Window → PlaneTest} {U : Window}

/-- Cutting off as an additive map. -/
def cutHom (U : Window) (f : PlaneTest) : Test U →+ Test U where
  toFun φ := cutT φ f
  map_zero' := TestFunction.ext fun z => zero_mul (f z)
  map_add' φ ψ := TestFunction.ext fun z => add_mul (φ z) (ψ z) (f z)

theorem cut_sum {J : Type} [Fintype J] (T : Fld U) (r : J → ℝ) (φ : J → Test U) (f : PlaneTest) :
    T (cutT (∑ j, r j • φ j) f) = ∑ j, r j * T (cutT (φ j) f) := by
  have h : cutT (∑ j, r j • φ j) f = ∑ j, r j • cutT (φ j) f := by
    refine (map_sum (cutHom U f) _ _).trans (Finset.sum_congr rfl fun j _ => ?_)
    exact cutT_smul (r j) (φ j) f
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]

section
variable (hF : S43.U6_1a) (hχ : IsCut χ) (hU : S43.BoundedDisk U) (c : ℝ) (i : ℕ) (t : List ℕ)
include hF

theorem meas_state (s : List ℕ) : Measurable fun h : Fld U => nodeState U c h s :=
  (measurable_nodeState hF.1 U s).comp (measurable_const.prodMk measurable_id)

theorem meas_nodeLayer (s : List ℕ) : Measurable fun h : Fld U => nodeLayer U c h s :=
  (measurable_nodeLayer hF.1 U s).comp (measurable_const.prodMk measurable_id)

theorem meas_active (s : List ℕ) : MeasurableSet {h : Fld U | ActiveNode U c h s} :=
  (measurableSet_activeNode hF.1 U s).preimage (measurable_const.prodMk measurable_id)

include hU

/-- The state and the layer of the node, read from the generation of the parent. -/
theorem ae_read : ∀ᵐ h ∂(gffLaw U fun _ => c).restrict {h | ActiveNode U c h (i :: t)},
    idx (off U (generationLayer U c t.length h)) i ∧
      nodeState U c h (i :: t) =
        (Vc U i (generationLayer U c t.length h), (generationLayer U c t.length h).label i) ∧
      nodeLayer U c h (i :: t) = LL U i (generationLayer U c t.length h, h) := by
  refine (ae_restrict_iff' (meas_active hF c (i :: t))).2 ?_
  filter_upwards [ae_generationCells hF hU c] with h hg ha
  obtain ⟨h1, h2⟩ := P1165.node_index (hg t.length) rfl ha
  exact ⟨h1, h2, nodeLayer_eq_generation_filler h1 h2⟩

/-- **From the fibres to the events of the past.** -/
theorem transfer {K : Kernel Layer (Fld U)} [IsMarkovKernel K]
    (hj : (gffLaw U fun _ => c).map (fun h => (generationLayer U c t.length h, h)) =
      ((gffLaw U fun _ => c).map (generationLayer U c t.length)) ⊗ₘ K)
    {Ψ₁ Ψ₂ : Layer × Fld U → ℂ} (h₁ : Measurable Ψ₁) (h₂ : Measurable Ψ₂)
    (b₁ : ∀ x, ‖Ψ₁ x‖ ≤ 1) (b₂ : ∀ x, ‖Ψ₂ x‖ ≤ 1)
    (he : ∀ᵐ a ∂(gffLaw U fun _ => c).map (generationLayer U c t.length), idx (off U a) i →
      ∫ T, Ψ₁ (a, T) ∂K a = ∫ T, Ψ₂ (a, T) ∂K a)
    {F : Set (Fld U)} (hFm : MeasurableSet[P1013.generationPast U c t.length] F) :
    ∫ h in F, Ψ₁ (generationLayer U c t.length h, h)
        ∂(gffLaw U fun _ => c).restrict {h | ActiveNode U c h (i :: t)} =
      ∫ h in F, Ψ₂ (generationLayer U c t.length h, h)
        ∂(gffLaw U fun _ => c).restrict {h | ActiveNode U c h (i :: t)} := by
  have := gff_prob hU.2 c
  let μ := gffLaw U fun _ => c
  let A := generationLayer U c t.length
  have hA : Measurable A := (generationLayer_reveals hF hU c t.length).meas
  have hPr : IsProbabilityMeasure (μ.map A) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
  have hF0 : MeasurableSet F := P1165.past_le hF hU c _ _ hFm
  let G : Set (Fld U) := {h | P1165.ActOf U c (fun m => generationLayer U c m h) (i :: t)}
  have hG : MeasurableSet[P1013.generationPast U c t.length] G :=
    @P1165.measurableSet_actOf (Fld U) (P1013.generationPast U c t.length) U
      (fun h m => generationLayer U c m h) c (i :: t) fun m hm =>
        P1165.measurable_layer_past U c (Nat.lt_succ_iff.1 (by simpa using hm))
  obtain ⟨C, hC, hCe⟩ := P1078.past_le_recordSpace (P1078.bounded_recovery hF hU c) t.length (F ∩ G)
    (MeasurableSet.inter hFm hG)
  let C' : Set Layer := C ∩ {a | idx (off U a) i}
  have hC' : MeasurableSet C' := hC.inter (meas_offU (meas_idx i))
  have hset : (F ∩ {h | ActiveNode U c h (i :: t)} : Set (Fld U)) =ᵐ[μ] A ⁻¹' C' := by
    filter_upwards [hCe, ae_generationCells hF hU c] with h h1 h2
    have h3 : (h ∈ F ∩ G) = (h ∈ A ⁻¹' C) := h1
    have h4 := (P1165.node_read h2 (i :: t)).1
    refine propext ⟨fun hh => ?_, fun hh => ?_⟩
    · exact ⟨h3.mp ⟨hh.1, h4.1 hh.2⟩, (P1165.node_index (h2 t.length) rfl hh.2).1⟩
    · have h5 := h3.mpr hh.1
      exact ⟨h5.1, h4.2 h5.2⟩
  have hpair : Measurable fun h : Fld U => (A h, h) := hA.prodMk measurable_id
  have key {Ψ : Layer × Fld U → ℂ} (hΨ : Measurable Ψ) (hb : ∀ x, ‖Ψ x‖ ≤ 1) :
      ∫ h in F, Ψ (A h, h) ∂μ.restrict {h | ActiveNode U c h (i :: t)} =
        ∫ a in C', ∫ T, Ψ (a, T) ∂K a ∂μ.map A := by
    have hS : MeasurableSet (C' ×ˢ (univ : Set (Fld U))) := hC'.prod MeasurableSet.univ
    have hi : IntegrableOn Ψ (C' ×ˢ (univ : Set (Fld U))) ((μ.map A) ⊗ₘ K) :=
      Integrable.of_bound hΨ.aestronglyMeasurable 1 (ae_of_all _ hb)
    have hcp : ∫ x in C' ×ˢ (univ : Set (Fld U)), Ψ x ∂(μ.map A) ⊗ₘ K =
        ∫ a in C', ∫ T, Ψ (a, T) ∂K a ∂μ.map A := by
      rw [Measure.setIntegral_compProd hC' MeasurableSet.univ hi]
      simp only [Measure.restrict_univ]
    rw [Measure.restrict_restrict hF0, setIntegral_congr_set hset,
      ← hcp, ← hj, setIntegral_map hS hΨ.aestronglyMeasurable hpair.aemeasurable]
    congr 2
    ext h; simp [A]
  refine (key h₁ b₁).trans (Eq.trans ?_ (key h₂ b₂).symm)
  refine setIntegral_congr_ae hC' ?_
  filter_upwards [he] with a ha hac
  exact ha hac.2

include hχ in
/-- **One cell of the tree of a disk.** -/
theorem node_fresh :
    let M := (gffLaw U fun _ => c).restrict {h | ActiveNode U c h (i :: t)}
    (∀ φ : Test U, ∀ᵐ h ∂M, Tendsto (fun k => h (cutT φ (χ k (nodeState U c h (i :: t)).1)))
      atTop (𝓝 (inn χ (nodeState U c h (i :: t)).1 φ h))) ∧
    (∀ E : Set (Fld U), MeasurableSet[nodeRecord χ U c i t] E → ∀ φ : Test U,
      (∫ h in E, cis (inn χ (nodeState U c h (i :: t)).1 φ h) ∂M) =
        ∫ h in E, charGaussian ((nodeState U c h (i :: t)).2 *
          ∫ z in points (nodeState U c h (i :: t)).1, φ z)
          (greenCov (points (nodeState U c h (i :: t)).1) φ φ) ∂M) ∧
    ∀ E : Set (Fld U), MeasurableSet[nodeRecord χ U c i t ⊔
        MeasurableSpace.comap (fun h => nodeLayer U c h (i :: t)) inferInstance] E →
      ∀ φ : Test U,
      (∫ h in E, cis (inn χ (nodeState U c h (i :: t)).1 φ h) ∂M) =
        ∫ h in E, charGaussian
          (∫ z, layerMean (nodeState U c h (i :: t)).1 (nodeLayer U c h (i :: t)) z * φ z)
          (greenCov (points (nodeState U c h (i :: t)).1 \ (nodeLayer U c h (i :: t)).trace) φ φ)
            ∂M := by
  intro M
  have := gff_prob hU.2 c
  let μ := gffLaw U fun _ => c
  let A := generationLayer U c t.length
  have hA : Measurable A := (generationLayer_reveals hF hU c t.length).meas
  obtain ⟨K, hK, hj, hfac⟩ := exists_fibres hF hχ hU c t.length i
  have hst := meas_state (U := U) hF c (i :: t)
  have hY := meas_nodeLayer (U := U) hF c (i :: t)
  have hread : ∀ᵐ h ∂M, _ := ae_read hF hU c i t
  have hle (h : Fld U) : (nodeState U c h (i :: t)).1 ≤ U := node_domain_subset_root U c h (i :: t)
  have hpair : Measurable fun h : Fld U => (A h, h) := hA.prodMk measurable_id
  have hVc : Measurable fun x : Layer × Fld U => Vc U i x.1 :=
    (meas_cel i).comp (meas_offU.comp measurable_fst)
  have hg : 0 < 2 * heightGap := mul_pos (by norm_num) gap_pos
  have hLL : Measurable (LL U i) :=
    meas_FF MeasurableSet.univ (filler ⟨hF.1, hF.2.1⟩ U hg hg (by linarith)) i
  -- the limits
  have hlim (φ : Test U) : ∀ᵐ h ∂M, Tendsto (fun k => h (cutT φ (χ k (nodeState U c h (i :: t)).1)))
      atTop (𝓝 (inn χ (nodeState U c h (i :: t)).1 φ h)) := by
    have hm := measSet_lim (U := U) hχ hVc measurable_snd φ
    have h1 : ∀ᵐ x ∂(μ.map A) ⊗ₘ K, idx (off U x.1) i → Tendsto
        (fun k => x.2 (cutT φ (χ k (Vc U i x.1)))) atTop (𝓝 (inn χ (Vc U i x.1) φ x.2)) := by
      have hPr : IsProbabilityMeasure (μ.map A) :=
        (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).2 inferInstance
      have hi : MeasurableSet {x : Layer × Fld U | idx (off U x.1) i} :=
        measurable_fst (meas_offU (meas_idx i))
      refine (Measure.ae_compProd_iff (hi.imp hm)).2 ?_
      filter_upwards [hfac] with a ha
      by_cases hidx : idx (off U a) i
      · filter_upwards [(ha hidx).lim φ] with T hT _ using hT
      · exact ae_of_all _ fun T h => absurd h hidx
    rw [← hj] at h1
    have h2 := ae_of_ae_map hpair.aemeasurable h1
    filter_upwards [hread, ae_restrict_of_ae h2] with h h3 h4
    rw [h3.2.1]
    exact h4 h3.1
  let Z (ψ : Test U) (h : Fld U) : ℝ := h ψ - inn χ (nodeState U c h (i :: t)).1 ψ h
  have hinn (ψ : Test U) : Measurable fun h : Fld U => inn χ (nodeState U c h (i :: t)).1 ψ h :=
    meas_inn hχ hst.fst measurable_id ψ
  have hZ (ψ : Test U) : Measurable (Z ψ) := (meas_ev ψ).sub (hinn ψ)
  have hcomb (J : Finset (Test U)) (r : J → ℝ) : ∃ ψ, ∀ᵐ h ∂M, Z ψ h = ∑ j, r j * Z j h := by
    refine ⟨∑ j, r j • (j : Test U), ?_⟩
    filter_upwards [hlim (∑ j, r j • (j : Test U)), ae_all_iff.2 fun j : J => hlim j] with h h1 h2
    have h3 := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) => (h2 j).const_mul (r j)
    have h4 := tendsto_nhds_unique h1 (h3.congr fun k => (cut_sum h r (fun j => (j : Test U)) _).symm)
    show h _ - inn χ _ _ h = ∑ j, r j * (h j - inn χ _ (j : Test U) h)
    rw [h4, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_sub]
  have hcm (φ : Test U) : Measurable fun h : Fld U => cis (inn χ (nodeState U c h (i :: t)).1 φ h) :=
    measurable_cis.comp (hinn φ)
  -- the functions on the pairs
  have hR (ψ : Test U) : Measurable fun x : Layer × Fld U => cis (Rm χ (Vc U i x.1) ψ x.2) :=
    measurable_cis.comp (((meas_ev ψ).comp measurable_snd).sub (meas_inn hχ hVc measurable_snd ψ))
  have hI (φ : Test U) : Measurable fun x : Layer × Fld U => cis (inn χ (Vc U i x.1) φ x.2) :=
    measurable_cis.comp (meas_inn hχ hVc measurable_snd φ)
  have hmul {x y : ℂ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 := by
    rw [norm_mul]
    exact (mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hnc (x : ℝ) : ‖cis x‖ ≤ 1 := (norm_cis_one x).le
  refine ⟨hlim, fun E hE φ => ?_, fun E hE φ => ?_⟩
  · refine all_events (Γ := Unit) (P1165.past_le hF hU c t.length) hZ hcomb
      (Y := fun _ => ()) measurable_const (hcm φ)
      (meas_charA hU.2 hst.fst hle hst.snd φ) (fun h => hnc _)
      (fun h => norm_charG (gv_nonneg hU.2 (hle h) φ)) (fun F hFm C _ ψ => ?_)
      ((le_sup_left : nodeRecord χ U c i t ≤ _) E hE)
    have hcA : Measurable fun x : Layer × Fld U => cA (U := U) i φ x.1 :=
      meas_charA hU.2 hVc (fun x => Vc_le i x.1) ((meas_lab i).comp measurable_fst) φ
    have hF' : MeasurableSet[P1013.generationPast U c t.length] (F ∩ (fun _ : Fld U => ()) ⁻¹' C) := by
      rcases Subsingleton.set_cases (p := fun C : Set Unit => C = ∅ ∨ C = univ) (Or.inl rfl)
        (Or.inr rfl) C with rfl | rfl
      · simp
      · simpa using hFm
    have h := transfer hF hU c i t hj ((hR ψ).mul (hI φ)) ((hR ψ).mul hcA)
      (fun x => hmul (hnc _) (hnc _))
      (fun x => hmul (hnc _) (norm_charG (gv_nonneg hU.2 (Vc_le i x.1) φ)))
      (hfac.mono fun a ha hi => (ha hi).first ψ φ) hF'
    refine Eq.trans ?_ (h.trans ?_)
    · refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hread] with h h3
      show cis (h ψ - inn χ (nodeState U c h (i :: t)).1 ψ h) * _ = _
      rw [h3.2.1]; rfl
    · refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hread] with h h3
      show _ = cis (h ψ - inn χ (nodeState U c h (i :: t)).1 ψ h) * _
      rw [h3.2.1]; rfl
  · refine all_events (P1165.past_le hF hU c t.length) hZ hcomb hY (hcm φ)
      (meas_charB hU.2 hst.fst hle hY φ) (fun h => hnc _)
      (fun h => norm_charG (gv_nonneg hU.2 ((off_le _ _).trans (hle h)) φ))
      (fun F hFm C hC ψ => ?_) hE
    let S : Set (Layer × Fld U) := {x | LL U i x ∈ C}
    have hS : MeasurableSet S := hLL hC
    have hcL : Measurable fun x : Layer × Fld U => cL φ (Vc U i x.1) (LL U i x) :=
      meas_charB hU.2 hVc (fun x => Vc_le i x.1) hLL φ
    have h := transfer hF hU c i t hj ((hR ψ).mul ((hI φ).indicator hS)) ((hR ψ).mul (hcL.indicator hS))
      (fun x => hmul (hnc _) ((norm_indicator_le_norm_self _ x).trans (hnc _)))
      (fun x => hmul (hnc _) ((norm_indicator_le_norm_self _ x).trans
        (norm_charG (gv_nonneg hU.2 ((off_le _ _).trans (Vc_le i x.1)) φ))))
      (hfac.mono fun a ha hi => (ha hi).layer C hC ψ φ) hFm
    rw [← setIntegral_indicator (hY hC), ← setIntegral_indicator (hY hC)]
    have hmem {h : Fld U} (h3 : nodeLayer U c h (i :: t) = LL U i (A h, h)) :
        h ∈ (fun h => nodeLayer U c h (i :: t)) ⁻¹' C ↔ (A h, h) ∈ S := by
      show nodeLayer U c h (i :: t) ∈ C ↔ LL U i (A h, h) ∈ C
      rw [h3]
    refine Eq.trans ?_ (h.trans ?_)
    · refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hread] with h h3
      show indicator _ _ h = cis (Rm χ (Vc U i (A h)) ψ h) * S.indicator _ (A h, h)
      by_cases hh : (A h, h) ∈ S
      · rw [indicator_of_mem hh, indicator_of_mem ((hmem h3.2.2).2 hh)]
        show cis (h ψ - inn χ (nodeState U c h (i :: t)).1 ψ h) * _ = _
        rw [h3.2.1]; rfl
      · rw [indicator_of_notMem hh, indicator_of_notMem fun h' => hh ((hmem h3.2.2).1 h'), mul_zero]
    · refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hread] with h h3
      show cis (Rm χ (Vc U i (A h)) ψ h) * S.indicator _ (A h, h) = indicator _ _ h
      by_cases hh : (A h, h) ∈ S
      · rw [indicator_of_mem hh, indicator_of_mem ((hmem h3.2.2).2 hh)]
        show _ = cis (h ψ - inn χ (nodeState U c h (i :: t)).1 ψ h) * _
        rw [h3.2.2, h3.2.1]; rfl
      · rw [indicator_of_notMem hh, indicator_of_notMem fun h' => hh ((hmem h3.2.2).1 h'), mul_zero]

end

/-- **The target.** -/
theorem Gap1_of : CriticalFK.P1205.Gap1 :=
  fun hF _ hχ _ hU c i t => node_fresh hF hχ hU c i t

#print axioms Gap1_of

end CriticalFK.P1277
