import CriticalFK.P283Shape
import CriticalFK.P283Cov

/-! P283: the measures of two radial drifts differ by a continuous factor, below and at the critical value; all shapes are good. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk03
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P283
open CriticalFK.S04 (stripNoiseLaw StripNoise StripField)
open CriticalFK.P98
open CriticalFK.P99 (par tendsto_par)

section generic
variable {X : Type} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X] {V : Set X}

omit [ProperSpace X] in
theorem aem_exp (hV : IsOpen V) {μ : Measure X} (h0 : μ Vᶜ = 0) {v : X → ℝ} (hv : ContinuousOn v V) :
    AEMeasurable (fun z => ENNReal.ofReal (Real.exp (v z))) μ := by
  have e : μ.restrict V = μ := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact h0)
  rw [← e]
  exact ENNReal.measurable_ofReal.comp_aemeasurable (hv.rexp.aemeasurable hV.measurableSet)

omit [ProperSpace X] in
theorem int_exp (hV : IsOpen V) {μ : Measure X} (h0 : μ Vᶜ = 0) {v : X → ℝ} (hv : ContinuousOn v V) (f : X → ℝ) :
    ∫ z, f z ∂μ.withDensity (fun z => ENNReal.ofReal (Real.exp (v z))) = ∫ z, Real.exp (v z) * f z ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul₀ (aem_exp hV h0 hv) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun z => by
    show (ENNReal.ofReal (Real.exp (v z))).toReal • f z = _
    rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul])

omit [ProperSpace X] in
theorem fin_exp {μ : Measure X} (hf : ∀ K, IsCompact K → K ⊆ V → μ K < ⊤) {v : X → ℝ} (hv : ContinuousOn v V)
    {K : Set X} (hK : IsCompact K) (hKV : K ⊆ V) : μ.withDensity (fun z => ENNReal.ofReal (Real.exp (v z))) K < ⊤ := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hv.mono hKV)
  rw [withDensity_apply _ hK.measurableSet]
  refine (setLIntegral_mono' hK.measurableSet (g := fun _ => ENNReal.ofReal (Real.exp B)) fun x hx =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ((le_abs_self _).trans (hB x hx)))).trans_lt ?_
  rw [setLIntegral_const]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hf K hK hKV)

/-- Vague limits under weights which converge locally uniformly. -/
theorem vg_exp (hV : IsOpen V) {m : ℕ → Measure X} {μ : Measure X} (h0 : ∀ n, m n Vᶜ = 0)
    (hm : ∀ n K, IsCompact K → K ⊆ V → m n K < ⊤) (H : S03A2.Vg V m μ) {v : ℕ → X → ℝ} {v₀ : X → ℝ}
    (hv : ∀ n, ContinuousOn (v n) V) (hv₀ : ContinuousOn v₀ V)
    (hc : ∀ K, IsCompact K → K ⊆ V → ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ K, |v n z - v₀ z| < ε) :
    S03A2.Vg V (fun n => (m n).withDensity fun z => ENNReal.ofReal (Real.exp (v n z)))
      (μ.withDensity fun z => ENNReal.ofReal (Real.exp (v₀ z))) := by
  refine ⟨withDensity_absolutelyContinuous _ _ H.1, fun K hK hKV => fin_exp H.2.1 hv₀ hK hKV, fun f hf hfc hfV => ?_⟩
  simp only [int_exp hV (h0 _) (hv _), int_exp hV H.1 hv₀]
  exact QuantumZipper.GoodSample.tendsto_integral_exp_mul hV (Eventually.of_forall hm) H.2.2 hv₀
    (Eventually.of_forall hv) hc hf hfc hfV

omit [ProperSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem scale_unif {v : X → ℝ} (hv : ContinuousOn v V) {c : ℕ → ℝ} {d : ℝ} (hc : Tendsto c atTop (𝓝 d)) :
    ∀ K, IsCompact K → K ⊆ V → ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ K, |c n * v z - d * v z| < ε := by
  intro K hK hKV ε hε
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hv.mono hKV)
  have h1 : Tendsto (fun n => |c n - d| * |B|) atTop (𝓝 0) := by
    simpa using ((hc.sub_const d).abs).mul_const |B|
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with n hn z hz
  rw [← sub_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left ((hB z hz).trans (le_abs_self B)) (abs_nonneg _)).trans_lt hn

end generic

/-- The critical boundary measure when a continuous function is added. -/
theorem edge_limit_add {h : HField} {μ : Measure ℝ} (hg : ∀ n, EdgeGood (par n) {0}ᶜ h)
    (H : S04.BoundarySequenceLimit {0}ᶜ par h μ) {u : ℂ → ℝ} (hu : ContinuousOn u (points hWin ∪ onLine {0}ᶜ)) :
    S04.BoundarySequenceLimit {0}ᶜ par (h + regular hWin u) (μ.withDensity fun x => ENNReal.ofReal (Real.exp (u x))) := by
  have hO : IsOpen ({0}ᶜ : Set ℝ) := isOpen_compl_singleton
  have hu' : ContinuousOn (fun x : ℝ => u x) ({0}ᶜ : Set ℝ) :=
    hu.comp Complex.continuous_ofReal.continuousOn fun x hx => Or.inr (mem_image_of_mem _ hx)
  have hp : Tendsto (fun n => par n / 2) atTop (𝓝 1) := by simpa using tendsto_par.div_const 2
  have h1 := vg_exp hO (fun n => (by
      show (ENNReal.ofReal (S04.gap (par n)))⁻¹ * edgeLen (par n) {0}ᶜ h ({0}ᶜ)ᶜ = 0
      rw [edge_off, mul_zero] : S04.boundaryBelow (par n) {0}ᶜ h ({0}ᶜ)ᶜ = 0))
    (fun n K hK hKV => edge_fin (par_mem n).2 h hK hKV) ⟨H.1, H.2.1, H.2.2⟩
    (v := fun n x => par n / 2 * u x) (v₀ := fun x => 1 * u x) (fun n => continuousOn_const.mul hu') (continuousOn_const.mul hu')
    (scale_unif hu' hp)
  simp only [one_mul] at h1
  have e : ∀ n, S04.boundaryBelow (par n) {0}ᶜ (h + regular hWin u) =
      (S04.boundaryBelow (par n) {0}ᶜ h).withDensity fun x => ENNReal.ofReal (Real.exp (par n / 2 * u x)) := fun n => by
    unfold S04.boundaryBelow
    rw [(A2d_of (par_mem n) S03A6B.flat0 (hg n) hu).2, withDensity_smul_measure]
  refine ⟨h1.1, h1.2.1, fun f hf hc hs => ?_⟩
  simp only [e]
  exact h1.2.2 f hf hc hs

/-- Adding a continuous function, for all parameters at once. -/
theorem egood_add {γ : ℝ} {h : HField} (H : EGood γ h) {u : ℂ → ℝ} (hu : ContinuousOn u (points hWin ∪ onLine {0}ᶜ)) :
    EGood γ (h + regular hWin u) ∧ S04.boundaryInitial γ {0}ᶜ (h + regular hWin u) =
      (S04.boundaryInitial γ {0}ᶜ h).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 * u x)) := by
  rcases H with ⟨h1, h2⟩ | ⟨rfl, h1, h2⟩
  · obtain ⟨a, b⟩ := A2d_of h1 S03A6B.flat0 h2 hu
    refine ⟨Or.inl ⟨h1, a⟩, ?_⟩
    rw [initial_lt h1.2.ne, initial_lt h1.2.ne]
    unfold S04.boundaryBelow
    rw [b, withDensity_smul_measure]
  · have h3 := edge_limit_add h1 h2 hu
    have h4 := P99.critical_eq h3
    refine ⟨Or.inr ⟨rfl, fun n => (A2d_of (par_mem n) S03A6B.flat0 (h1 n) hu).1, by rwa [h4]⟩, ?_⟩
    rw [initial_two, initial_two, h4]
    norm_num

theorem agood_add {γ : ℝ} {g : StripField} (H : AGood γ g) {u : ℂ → ℝ} (hu : ContinuousOn u (points quantumStrip)) :
    AGood γ (g + regular quantumStrip u) ∧ S04.stripArea γ (g + regular quantumStrip u) =
      (S04.stripArea γ g).withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z)) := by
  rcases H with ⟨h1, h2⟩ | ⟨rfl, h2⟩
  · obtain ⟨a, b⟩ := S03A2M.area_add h1 h2 hu
    refine ⟨Or.inl ⟨h1, a⟩, ?_⟩
    rw [S04.stripArea, S04.stripArea, ite_eq_right h1.2.ne, ite_eq_right h1.2.ne]
    show _ • qArea γ _ = Measure.withDensity (_ • qArea γ g) _
    rw [b, withDensity_smul_measure]
  · refine ⟨Or.inr ⟨rfl, P47.criticalGood_add h2 hu⟩, ?_⟩
    rw [S04.stripArea, S04.stripArea, ite_eq_left rfl, ite_eq_left rfl]
    exact P47.criticalChaos_eq (P47.sequenceLimit_add h2.1 h2.2.2 hu)

/-! ## The shapes are good -/

theorem st_good {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2 ∨ γ = 2) : ∀ᵐ ω ∂stripNoiseLaw, ∀ c, AGood γ (st c ω) := by
  have h : ∀ᵐ ω ∂stripNoiseLaw, AGood γ (lat ω) := by
    rcases hγ with h1 | rfl
    · exact (ae_of_ae_map measurable_lat.aemeasurable (A2a_of h1 loc_lat)).mono fun ω h => Or.inl ⟨h1, h.1⟩
    · exact lat_good_ae.mono fun ω h => Or.inr ⟨rfl, h⟩
  filter_upwards [h, hat_continuous] with ω h1 h2 c
  exact (agood_add h1 ((h2 c).comp Complex.continuous_re).continuousOn).1

theorem limit_of_pos {h : HField} (hp : 0 < S04.boundaryCritical hWin {0}ᶜ h {0}ᶜ) :
    S04.BoundarySequenceLimit {0}ᶜ par h (S04.boundaryCritical hWin {0}ᶜ h) := by
  by_cases H : ∃ μ, S04.BoundarySequenceLimit {0}ᶜ (fun n => S01.nearParameter (S04.boundarySubsequence n)) h μ
  · unfold S04.boundaryCritical
    rw [dite_eq_left H]
    exact H.choose_spec
  · unfold S04.boundaryCritical at hp
    rw [dite_eq_right H] at hp
    simp at hp

theorem hl_good (hC : S04.U4_2_local_chaos) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2 ∨ γ = 2) :
    ∀ᵐ ω ∂stripNoiseLaw, ∀ c, EGood γ (hl c γ ω) := by
  have key : ∃ d, ∀ᵐ ω ∂stripNoiseLaw, EGood γ (hl d γ ω) := by
    rcases hγ with h1 | rfl
    · refine ⟨0, ?_⟩
      filter_upwards [hl_lat, hat_continuous, noise_snd (lat_edge_good_ae h1)] with ω h2 hω hY
      rw [h2]
      exact Or.inl ⟨h1, (A2d_of h1 S03A6B.flat0 (lat_edge_good h1 hY) (hat_log_cont hω 0)).1⟩
    · refine ⟨S04.drift 2, ?_⟩
      have hY : ∀ᵐ ω ∂stripNoiseLaw, ∀ n, EdgeGood (par n) {0}ᶜ ω.2 :=
        ae_all_iff.2 fun n => noise_snd (lat_edge_good_ae (par_mem n))
      filter_upwards [hat_continuous, st_chart, edge_critical hC, hY, hlf_eq] with ω hω h2 h3 h4 h5
      have e : hl (S04.drift 2) 2 ω = hlf 2 ω := by rw [← h2]; rfl
      rw [e]
      have hne : ({0}ᶜ : Set ℝ).Nonempty := ⟨1, one_ne_zero⟩
      refine Or.inr ⟨rfl, fun n => ?_, limit_of_pos (h3.2.2 _ isOpen_compl_singleton hne Subset.rfl)⟩
      rw [h5 2]
      exact (A2d_of (par_mem n) S03A6B.flat0 (h4 n) (radial_cont hω 2)).1
  obtain ⟨d, hd⟩ := key
  filter_upwards [hd, hl_diff, hat_continuous] with ω h1 h2 hω c
  rw [h2 c d γ]
  exact (egood_add h1 ((hat_log_cont hω c).sub (hat_log_cont hω d))).1

/-- The two areas. -/
theorem ar_ratio {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2 ∨ γ = 2) : ∀ᵐ ω ∂stripNoiseLaw, ∀ c d, arM γ c ω =
    (arM γ d ω).withDensity fun z => ENNReal.ofReal (Real.exp (γ * (hat 2 c ω.1 z.re - hat 2 d ω.1 z.re))) := by
  filter_upwards [st_good hγ, st_diff, hat_continuous] with ω h1 h2 hω c d
  rw [arM, h2 c d]
  exact (agood_add (h1 d) (((hω c).comp Complex.continuous_re).sub ((hω d).comp Complex.continuous_re)).continuousOn).2

/-- The two lengths. -/
theorem le_ratio (hC : S04.U4_2_local_chaos) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2 ∨ γ = 2) : ∀ᵐ ω ∂stripNoiseLaw, ∀ c d, leM γ c ω =
    (leM γ d ω).withDensity fun x => ENNReal.ofReal (Real.exp (γ / 2 *
      (hat 2 c ω.1 (Real.log ‖x‖) - hat 2 d ω.1 (Real.log ‖x‖)))) := by
  filter_upwards [hl_good hC hγ, hl_diff, hat_continuous] with ω h1 h2 hω c d
  rw [leM, h2 c d γ, (egood_add (h1 d)
    (u := fun z => hat 2 c ω.1 (Real.log ‖z‖) - hat 2 d ω.1 (Real.log ‖z‖)) ((hat_log_cont hω c).sub (hat_log_cont hω d))).2]
  simp only [Complex.norm_real]
  rfl

end CriticalFK.P283
