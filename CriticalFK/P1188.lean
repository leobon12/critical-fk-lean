import CriticalFK.P1188Noise
import CriticalFK.P1188Trace
import CriticalFK.P1019Plan

/-! P1188: `P1019.Gap3`, the open-arc trace of a bounded intersection mean. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric InnerProductSpace IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1188
open S10 P205 P801 MoT.S05M2

/-- The readings in the canonical charts give the trace in all charts. -/
theorem trace_of_reads {U E Q : Window} {v : ℂ → ℝ} {e K : ℝ} (hEU : E ≤ U) (hQU : Q ≤ U)
    (hE : S43.BoundedDisk E) {g : Fld U} (hv : Harmonic (points (Q ⊓ E)) v)
    (hK : ∀ z ∈ points (Q ⊓ E), |v z| ≤ K)
    (hg : ∀ φ : Test U, tsupport φ ⊆ points (Q ⊓ E) → g φ = ∫ z, v z * φ z)
    (hr : Reads E e g) : BoundaryTraceOn U g E Q e := by
  intro f hf _ θ ψ hψ hs
  have hO : IsOpen (points (Q ⊓ E)) := (Q ⊓ E).isOpen
  have hQo : IsOpen (onSphere Q) := OnePoint.isOpenEmbedding_coe.isOpenMap _ Q.isOpen
  have hfin : ∀ w ∈ ball (0:ℂ) 1, w ∈ finDisc f := fun w hw =>
    ⟨mem_ball_zero_iff.1 hw, fun h => by
      obtain ⟨y, -, hy⟩ := h ▸ disc_in hf (mem_ball_zero_iff.1 hw)
      exact OnePoint.coe_ne_infty y hy⟩
  have hfE : ∀ w ∈ ball (0:ℂ) 1, localCoord f w ∈ points E := fun w hw =>
    mem_onSphere.1 (local_mem hf (hfin w hw))
  have hld : DifferentiableOn ℂ (localCoord f) (ball 0 1) := (local_diff hf).mono hfin
  -- the canonical chart
  obtain ⟨m, hz⟩ := P202.denseRange_rationalPoint.exists_mem_open E.isOpen
    ⟨_, hfE 0 (mem_ball_self one_pos)⟩
  have hd := P38.boundedDisk_disky hE hz
  have hi := (rinv_props hd).1
  have hback := (rinv_props hd).2.2
  rw [P38.boundedDisk_component hE hz] at hi hback
  have hN : DifferentiableOn ℂ (fun w => rinv E (rationalPoint m) (localCoord f w)) (ball 0 1) :=
    hi.1.comp hld hfE
  have hNb : BijOn (fun w => rinv E (rationalPoint m) (localCoord f w)) (ball 0 1) (ball 0 1) := by
    refine ⟨fun w hw => hi.2.mapsTo (hfE w hw), fun w hw w' hw' h =>
      local_inj hf (hfin w hw) (hfin w' hw') (hi.2.injOn (hfE w hw) (hfE w' hw') h), ?_⟩
    intro w hw
    obtain ⟨y, hy, rfl⟩ := hi.2.surjOn hw
    have hy' : y ∈ flat (onSphere E) := mem_onSphere.2 hy
    exact ⟨coord f y, mem_ball_zero_iff.2 (coord_spec hf hy').1, by
      simp only [local_coord hf hy']⟩
  obtain ⟨A, B, hA, hB, hNA, hBN, hAB⟩ := auto_extend hN hNb
  have hBc : ∀ w ∈ ball (0:ℂ) 1, rmap E (rationalPoint m) w = localCoord f (B w) := fun w hw => by
    rw [← hback _ (hfE _ (hBN w hw).1)]
    exact congrArg _ (hBN w hw).2.symm
  -- the limit along a radius
  have hrad : ∀ t ∈ tsupport ψ, cis (θ + t) ≠ B (-1) →
      Tendsto (fun r : ℝ => disked (points (Q ⊓ E)) v e
        (fun w => localCoord f (cis θ * w)) ((r : ℂ) * cis t)) (𝓝[<] 1) (𝓝 0) := by
    intro t ht hne
    set ζ := cis (θ + t) with hζ
    have hζ1 : ‖ζ‖ = 1 := cis_norm _
    obtain ⟨hA1, hBA⟩ := hAB ζ hζ1
    have hAne : A ζ ≠ -1 := fun h => hne (by rw [← h, hBA])
    have harg : cis (A ζ).arg = A ζ := by
      have := Complex.norm_mul_exp_arg_mul_I (A ζ)
      rwa [hA1, Complex.ofReal_one, one_mul] at this
    have hθ0 : (A ζ).arg ∈ Ioo (-Real.pi) Real.pi := by
      refine ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) fun h => hAne ?_⟩
      rw [← harg, h, cis, Complex.exp_pi_mul_I]
    -- the canonical chart is in Q near this point
    have hev : ∀ᶠ w in 𝓝[ball 0 1] (A ζ), f (pt (B w)) ∈ onSphere Q := by
      have h1 : Tendsto B (𝓝[ball 0 1] (A ζ)) (𝓝[closedBall 0 1] ζ) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have := (hB (A ζ) hA1.le).tendsto
          rw [hBA] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with w hw
          exact ball_subset_closedBall (hBN w hw).1
      exact ((chart_cont hf ζ (mem_closedBall_zero_iff.2 hζ1.le)).tendsto.comp h1).eventually
        (hQo.mem_nhds (hs t ht))
    obtain ⟨R, hR, hRQ⟩ := Metric.mem_nhdsWithin_iff.1 hev
    have hpt := chart_point (e := e) hEU hE hv hK hg hr hz hθ0 hR fun w hw hw' => by
      rw [harg] at hw'
      have h1 : f (pt (B w)) ∈ onSphere Q := hRQ ⟨mem_ball_iff_norm.2 hw', hw⟩
      rw [hBc w hw]
      apply mem_onSphere.1
      rwa [pt_local (hfin _ (hBN w hw).1).2]
    rw [harg] at hpt
    have hcr : Tendsto (fun r : ℝ => (r : ℂ) * ζ) (𝓝[<] 1) (𝓝 ζ) := by
      have h1 : Tendsto (fun r : ℝ => (r : ℂ) * ζ) (𝓝 1) (𝓝 (((1 : ℝ) : ℂ) * ζ)) :=
        (Complex.continuous_ofReal.mul continuous_const).tendsto _
      rw [Complex.ofReal_one, one_mul] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hball : ∀ᶠ r : ℝ in 𝓝[<] 1, (r : ℂ) * ζ ∈ ball (0:ℂ) 1 := by
      filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ) < 1 from one_pos)] with r hr
      rw [mem_ball_zero_iff, norm_mul, hζ1, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le]
      exact hr.2
    have hAr : Tendsto (fun r : ℝ => A ((r : ℂ) * ζ)) (𝓝[<] 1) (𝓝[ball 0 1] (A ζ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(hA ζ hζ1.le).tendsto.comp hcr, ?_⟩
      filter_upwards [hball] with r hr
      rw [← hNA hr]
      exact hNb.mapsTo hr
    refine (hpt.comp hAr).congr' ?_
    filter_upwards [hball] with r hr
    have h1 : A ((r : ℂ) * ζ) = rinv E (rationalPoint m) (localCoord f ((r : ℂ) * ζ)) :=
      (hNA hr).symm
    have h2 : cis θ * ((r : ℂ) * cis t) = (r : ℂ) * ζ := by rw [hζ, cis_add]; ring
    have h3 : (r : ℂ) * cis t ∈ ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff, ← norm_cis_mul θ, h2]; exact mem_ball_zero_iff.1 hr
    have h4 : A ((r : ℂ) * ζ) ∈ ball (0:ℂ) 1 := h1 ▸ hNb.mapsTo hr
    simp only [Function.comp_apply, disked, indicator_of_mem h3, indicator_of_mem h4, h2]
    rw [h1, hback _ (hfE _ hr)]
  -- dominated convergence
  have hTc : ContinuousOn (fun w => localCoord f (cis θ * w)) (ball 0 1) :=
    hld.continuousOn.comp (by fun_prop) fun w hw => by
      rw [mem_ball_zero_iff, norm_cis_mul]; exact mem_ball_zero_iff.1 hw
  have hlim : Tendsto (fun n => ∫ w, sleeveDensity n ψ w * disked (points (Q ⊓ E)) v e
      (fun w => localCoord f (cis θ * w)) w) atTop (𝓝 0) := by
    refine sleeve_zero (disked_measurable hO hv hTc) (disked_bound hK) hψ ?_
    have hnull : volume {t : ℝ | t ∈ tsupport ψ ∧ cis (θ + t) = B (-1)} = 0 := by
      refine Set.Subsingleton.measure_zero (fun s hs' t ht' => ?_) _
      have h1 : cis s = cis t := by
        have h2 := hs'.2.trans ht'.2.symm
        rw [cis_add, cis_add] at h2
        exact mul_left_cancel₀ (norm_ne_zero_iff.1 (by rw [cis_norm]; exact one_ne_zero)) h2
      have ha : ∀ u ∈ tsupport ψ, (cis u).arg = u := fun u hu => by
        rw [cis, Complex.arg_exp_mul_I]
        exact (toIocMod_eq_self _).2 ⟨(hψ.2.2 hu).1, by linarith [(hψ.2.2 hu).2]⟩
      rw [← ha s hs'.1, ← ha t ht'.1, h1]
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with t ht hts
    exact hrad t hts fun h => ht ⟨hts, h⟩
  have h1 := hlim.add_const (e * ∫ t, ψ t)
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [P1152.density_test hf Q θ hψ hs, transported hf θ hψ] with n h2 h3
  have e1 : ⇑(transportedSleeve U f θ n ψ) = P1152.density f θ n ψ :=
    funext fun y => Lib.N4_7Inv.asTest_apply_of (V := U) _ h2.1 h2.2.1 (h2.2.2.trans hQU) y
  have e2 : ⇑(transportedSleeve ⊤ f θ n ψ) = P1152.density f θ n ψ :=
    funext fun y => Lib.N4_7Inv.asTest_apply_of (V := ⊤) _ h2.1 h2.2.1
      (fun x _ => mem_univ x) y
  have h4 : tsupport (transportedSleeve U f θ n ψ) ⊆ points (Q ⊓ E) := by
    intro y hy
    refine ⟨h2.2.2 (e1 ▸ hy), mem_onSphere.1 (h3.1 ?_)⟩
    rw [e2, ← e1]
    exact hy
  rw [disked_integral hO hv hTc hK n hψ, sub_add_cancel, hg _ h4, integral_indicator_test _ h4,
    e1, ← e2, h3.2]

theorem boundedTrace_of (hF : S43.U6_1a) : P1019.BoundedTrace := by
  intro Ω 𝒢 𝒦 flags mΩ P U V O hU hV c d h k T R G hp s t g v hrec hbd
  have := hp.probability
  have hreads := s43_ae_node_reads hF hV d
  have hdisks := P38.s43_ae_node_boundedDisk hF hV d
  rw [← P1019.fullGibbs_field_law hF hp.right] at hreads hdisks
  have hstate : ∀ {W : Window} (l : Ω → Fld W) (S : Ω → Hierarchy) (a : Address),
      Measurable[cellRecord W l S a] fun ω => nodeWindow (S ω) a := fun l S a =>
    ((measurable_fst.comp measurable_fst).comp (comap_measurable
      (fun ω => ((S ω).state a, (S ω).2.2 a)))).mono (le_sup_left.trans le_sup_left) le_rfl
  have hEm : Measurable[jointCellRecord flags U V h k T R s t] fun ω => nodeWindow (R ω) t :=
    (hstate k R t).mono le_sup_right le_rfl
  have hres := ae_residual_reads hU hrec.1 hEm (by
    filter_upwards [hp.aligned] with ω ha hω
    obtain ⟨a⟩ := ha hω.1
    exact ⟨inf_le_right, hω.2.2.2.2.trans a.left_le⟩)
  filter_upwards [hres, hrec.2, hbd, P1019.ae_fullGibbs_sample hF hp.right,
    ae_of_ae_map hp.right.1.aemeasurable hreads,
    ae_of_ae_map hp.right.1.aemeasurable hdisks] with ω h1 h2 h3 h4 h5 h6
  intro hω a
  have hact : P38.ActiveNode V d (k ω) t := by
    have := hω.2.2.1
    rw [h4] at this
    simpa only [diskHierarchy, Hierarchy.active, decide_eq_true_eq, P38.s43_activeNode] using this
  have hw : nodeWindow (R ω) t = (P38.nodeState V d (k ω) t).1 := by
    rw [h4, ← P38.s43_nodeState]; rfl
  have hht : nodeHeight (R ω) t = (P38.nodeState V d (k ω) t).2 := by
    rw [h4, ← P38.s43_nodeState]; rfl
  have hE := h6 t hact
  have hrk := h5 t hact
  rw [← hw] at hE hrk
  rw [← hht] at hrk
  have hEO : nodeWindow (R ω) t ≤ O := hω.2.2.2.2
  have hEU := hEO.trans a.left_le
  -- the field `h` in the cell has the aligned height
  have hrh : Reads (nodeWindow (R ω) t) (a.alignedHeight (nodeHeight (R ω) t)) (h ω) := by
    rw [P1019.aligned_restrict a hEO] at hrk
    have h7 := hrk.shift le_rfl (d := -((a.shift : ℝ) * commonPeriod))
    rw [← reads_restrict hEU]
    have h8 : P38.fieldHeightEquiv (nodeWindow (R ω) t) (-((a.shift : ℝ) * commonPeriod))
        (P38.fieldHeightEquiv (nodeWindow (R ω) t) ((a.shift : ℝ) * commonPeriod)
          (restrictField (nodeWindow (R ω) t) (h ω))) =
        restrictField (nodeWindow (R ω) t) (h ω) := by
      apply Lib.N25_2.fld_ext
      intro φ
      rw [P38.fieldHeightEquiv_apply, P38.fieldHeightEquiv_apply]
      ring
    rw [h8] at h7
    exact h7
  have hrg := hrh.sub hEU (h1 hω hE)
  rw [sub_zero, sub_sub_cancel] at hrg
  refine trace_of_reads hEU (hω.2.2.2.1.trans a.left_le) hE (h2 hω).1
    (K := max |nodeHeight (T ω) s| |a.alignedHeight (nodeHeight (R ω) t)|) (fun z hz => ?_)
    (h2 hω).2 hrg
  obtain ⟨h9, h10⟩ := h3 hω a z hz
  exact (abs_le_max_abs_abs h9 h10).trans (max_le abs_min_le_max_abs_abs abs_max_le_max_abs_abs)

theorem Gap3_of : CriticalFK.P1019.Gap3 := fun hF => boundedTrace_of hF

end CriticalFK.P1188
