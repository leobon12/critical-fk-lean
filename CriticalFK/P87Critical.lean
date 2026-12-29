import CriticalFK.P87Charge
import CriticalFK.P47LocalGood
import CriticalFK.P11PoleCharts

/-! The critical boundary and area measures under a chart which may depend on
the field: the parameter tends to two for a fixed field (paper, p. 39). -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P87
open S04
open MoT.S03A2 hiding AreaGood
open MoT.Sk03

variable {U V : Window}

/-- The exponent of the residual weight at charge two vanishes at `η = 2`. -/
theorem residual_tendsto {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 2)) :
    Tendsto (fun n => a n * (2 - Q (a n))) atTop (𝓝 0) := by
  have hQ : Tendsto (fun n => Q (a n)) atTop (𝓝 (Q 2)) := by
    unfold Q QuantumZipper.Qc
    exact (tendsto_const_nhds.div ha (by norm_num)).add (ha.div_const 2)
  have h2 : Q 2 = 2 := by unfold Q QuantumZipper.Qc; norm_num
  rw [h2] at hQ
  simpa using ha.mul ((tendsto_const_nhds (x := (2:ℝ))).sub hQ)

theorem field_eq {f : ℂ → ℂ} (hf : Conf f V U) {h : Fld U} {k : Fld V}
    (hk : PullAdd f (fun z => 2 * Real.log ‖deriv f z‖) h k) :
    k = chargedField (V := V) 2 f (fun _ => 0) h := by
  have hb : ContinuousOn (fun z => 2 * Real.log ‖deriv f z‖) (points V) :=
    continuousOn_const.mul (conf_log_cont hf)
  rw [P11.pullAdd_of_relation hf hb hk]
  simp only [chargedField, add_zero]

theorem gap_inv_lt {η : ℝ} (hη : η < 2) {r : ℝ} (hr : 0 < r) :
    (ENNReal.ofReal (r * gap η))⁻¹ < ⊤ :=
  ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (mul_pos hr (sub_pos.2 hη)))

/-- The bulk step at `η < 2`. -/
theorem bulk_step {η : ℝ} (hη : η ∈ Ioo (0:ℝ) 2) {h : Fld U} (H : AreaGood η h) {f G : ℂ → ℂ}
    (hf : Conf f V U) (hG : ∀ z ∈ points V, G (f z) = z) (a : ℝ≥0∞) :
    a • qArea η (chargedField (V := V) 2 f (fun _ => 0) h) =
      (pull (points V) f G (a • qArea η h)).withDensity (fun z => ENNReal.ofReal
        (Real.exp (η * (2 - Q η) * Real.log ‖deriv f z‖))) := by
  rw [area_charged hη H hf hG 2 continuousOn_const, (conf_inj hf hG).pull_smul,
    withDensity_smul_measure]
  simp only [add_zero, mul_assoc]

/-- The boundary step at `η < 2`. -/
theorem edge_step {I J : Set ℝ} {η : ℝ} (hη : η ∈ Ioo (0:ℝ) 2) (hJ : FlatEdge U J) {h : Fld U}
    (H : EdgeGood η J h) (c : Collar U V I J) :
    boundaryBelow η I (chargedField (V := V) 2 c.map (fun _ => 0) h) =
      (boundaryPull c (boundaryBelow η J h)).withDensity (fun x => ENNReal.ofReal
        (Real.exp (η * (2 - Q η) * (Real.log ‖deriv c.map (x:ℂ)‖ / 2)))) := by
  have hs := (collar_edge_inj hJ c).pull_smul (ENNReal.ofReal (gap η))⁻¹ (edgeLen η J h)
  unfold boundaryBelow
  rw [edge_charged hη hJ H c 2 continuousOn_const]
  change _ = Measure.withDensity (pull I c.edge (fun y : ℝ => (c.inv (y : ℂ)).re) _) _
  rw [hs, withDensity_smul_measure]
  congr 2
  funext x
  congr 2
  ring

theorem Vg.sub {X : Type} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]
    {W : Set X} {m : ℕ → Measure X} {μ : Measure X} (h : Vg W m μ) {ns : ℕ → ℕ}
    (hn : StrictMono ns) : Vg W (fun n => m (ns n)) μ :=
  ⟨h.1, h.2.1, fun f h1 h2 h3 => (h.2.2 f h1 h2 h3).comp hn.tendsto_atTop⟩

theorem near_mem (n : ℕ) : S01.nearParameter n ∈ Ioo (0:ℝ) 2 := P47.nearParameter_mem n

theorem near_tendsto : Tendsto S01.nearParameter atTop (𝓝[<] 2) :=
  tendsto_nhdsWithin_iff.2 ⟨P47.nearParameter_tendsto, Eventually.of_forall fun n => (near_mem n).2⟩

/-- **The passage to the limit, for two fields on one probability space.** `lim` is the
deterministic step for one sample. -/
theorem two_fields {X Ω A B : Type} [MetricSpace X] [ProperSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    {P : Measure Ω} [IsFiniteMeasure P] {H : Ω → A} {K : Ω → B} (hH : AEMeasurable H P)
    (hK : AEMeasurable K P) {D E : Set X} (hD : IsOpen D) (hE : IsOpen E)
    {M : ℝ → A → Measure X} {N : A → Measure X} {M' : ℝ → B → Measure X} {N' : B → Measure X}
    (hN : ∀ᵐ h ∂P.map H, LocalFiniteOn D (N h)) (hN' : ∀ᵐ h ∂P.map K, LocalFiniteOn E (N' h))
    (hM : LocalMeasureProbability (P.map H) D (𝓝[<] (2:ℝ)) M N)
    (hM' : LocalMeasureProbability (P.map K) E (𝓝[<] (2:ℝ)) M' N')
    (hf : ∀ η < 2, ∀ h C, IsCompact C → C ⊆ D → M η h C < ⊤)
    (hf' : ∀ η < 2, ∀ h C, IsCompact C → C ⊆ E → M' η h C < ⊤) :
    ∃ a : ℕ → ℝ, (∀ n, a n ∈ Ioo (0:ℝ) 2) ∧ Tendsto a atTop (𝓝 2) ∧ ∀ᵐ ω ∂P,
      Vg D (fun n => M (a n) (H ω)) (N (H ω)) ∧ Vg E (fun n => M' (a n) (K ω)) (N' (K ω)) := by
  obtain ⟨ns, h1, h2⟩ := exists_vague_subseq hH hD hN hM near_tendsto
    fun n h C hC hCD => hf _ (near_mem n).2 h C hC hCD
  obtain ⟨ks, h3, h4⟩ := exists_vague_subseq hK hE hN' hM' (near_tendsto.comp h1.tendsto_atTop)
    fun n h C hC hCE => hf' _ (near_mem (ns n)).2 h C hC hCE
  refine ⟨fun n => S01.nearParameter (ns (ks n)), fun n => near_mem _,
    P47.nearParameter_tendsto.comp (h1.comp h3).tendsto_atTop, ?_⟩
  filter_upwards [h2, h4] with ω h5 h6
  exact ⟨Vg.sub h5 h3, h6⟩

/-- U4.3-critical-covariance; only the boundary clause needs the existence of the
critical boundary measure. -/
theorem U4_3_critical_covariance_of (h1 : CriticalFK.S04.U4_2_local_chaos) :
    CriticalFK.S04.U4_3_critical_covariance := by
  intro Ω _ P hP U V I J H K c hJ hH hK _ hPH hPK hk
  have hpH : IsProbabilityMeasure (P.map H) := ⟨by rw [Measure.map_apply hH MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hpK : IsProbabilityMeasure (P.map K) := ⟨by rw [Measure.map_apply hK MeasurableSet.univ, preimage_univ, measure_univ]⟩
  constructor
  · obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure P
    have hI : FlatEdge V I := (c ω₀).edge_chart.2.1
    have s1 := (h1.1 U J hJ).1.2 _ hpH hPH
    have s2 := (h1.1 V I hI).1.2 _ hpK hPK
    have hfin : ∀ {W : Window} {T : Set ℝ}, ∀ η < 2, ∀ (h : Fld W) C, IsCompact C → C ⊆ T →
        boundaryBelow η T h C < ⊤ := fun {W T} η hη h C hC hCT =>
      ENNReal.mul_lt_top (by simpa using gap_inv_lt hη one_pos) ((edgeLen_local η h).2 C hC hCT)
    obtain ⟨a, ha, hat, hv⟩ := two_fields hH.aemeasurable hK.aemeasurable hJ.1 hI.1 s1.1 s2.1
      s1.2 s2.2 hfin hfin
    have hg : ∀ᵐ ω ∂P, ∀ n, EdgeGood (a n) J (H ω) :=
      ae_all_iff.2 fun n => ae_of_ae_map hH.aemeasurable (S03A9A.edge_good (ha n) hJ hPH)
    filter_upwards [hv, hg, hk] with ω hω hgω hkω
    have hL : ContinuousOn (fun x : ℝ => Real.log ‖deriv (c ω).map (x:ℂ)‖ / 2) I :=
      ((collar_log_cont (c ω)).comp Complex.continuous_ofReal.continuousOn
        fun x hx => Or.inr (mem_image_of_mem _ hx)).div_const 2
    refine (collar_edge_inj hJ (c ω)).limit (fun n C hC hCJ => hfin _ (ha n).2 _ C hC hCJ)
      hω.1 hω.2 (residual_tendsto hat) hL fun n => ?_
    rw [field_eq (c ω).edge_chart.1 hkω]
    exact edge_step (ha n) hJ (hgω n) (c ω)
  · intro A B hU hV hA hB
    have hfin : ∀ {W : Window}, ∀ η < 2, ∀ (h : Fld W) C, IsCompact C → C ⊆ points W →
        ((ENNReal.ofReal (2 * gap η))⁻¹ • qArea η h) C < ⊤ := fun {W} η hη h C hC hCT =>
      ENNReal.mul_lt_top (gap_inv_lt hη two_pos) ((qArea_local η h).2 C hC hCT)
    obtain ⟨a, ha, hat, hv⟩ := two_fields hH.aemeasurable hK.aemeasurable U.isOpen V.isOpen
      hA.2.1 hB.2.1 hA.2.2 hB.2.2 hfin hfin
    have hg : ∀ᵐ ω ∂P, ∀ n, AreaGood (a n) (H ω) :=
      ae_all_iff.2 fun n => ae_of_ae_map hH.aemeasurable (S03A9A.area_good (ha n) hU)
    filter_upwards [hv, hg, hk] with ω hω hgω hkω
    refine (collar_bulk_inj (c ω)).limit (fun n C hC hCJ => hfin _ (ha n).2 _ C hC hCJ)
      hω.1 hω.2 (residual_tendsto hat) (conf_log_cont (c ω).edge_chart.1) fun n => ?_
    rw [field_eq (c ω).edge_chart.1 hkω]
    exact bulk_step (ha n) (hgω n) (c ω).edge_chart.1 (collar_bulk_inj (c ω)).left _

/-- U4.3-critical-covariance, the concrete critical area measure. -/
theorem CriticalBulkCovariance_of (h1 : CriticalFK.S01.E2_1) :
    CriticalFK.S04.CriticalBulkCovariance := by
  intro Ω _ P hP U V H K f hH hK _ hf hPH hPK hk
  filter_upwards [ae_of_ae_map hH.aemeasurable (P47.criticalGood_locGFF h1 hPH),
    ae_of_ae_map hK.aemeasurable (P47.criticalGood_locGFF h1 hPK), hk] with ω h2 h3 h4
  intro E hE hEV
  have hi := source_inj (hf ω)
  have e : S01.criticalChaos (K ω) =
      pull (points V) (f ω) (sourceInverse V (f ω)) (S01.criticalChaos (H ω)) := by
    refine hi.limit (fun n => (P47.normalizedChaos_local (near_mem _).2 (H ω)).2)
      ((P47.chaosSequenceLimit_iff_vague _ _ _).1 h2.1)
      ((P47.chaosSequenceLimit_iff_vague _ _ _).1 h3.1)
      (residual_tendsto (P47.nearParameter_tendsto.comp
        P47.chaosSubsequence_strictMono.tendsto_atTop)) (conf_log_cont (hf ω)) fun n => ?_
    rw [field_eq (hf ω) h4]
    exact bulk_step (near_mem _) (h2.2.2 n) (hf ω) hi.left _
  rw [e, hi.pull_apply _ hE hEV]

end CriticalFK.P87
