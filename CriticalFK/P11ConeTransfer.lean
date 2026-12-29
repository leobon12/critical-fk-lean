import CriticalFK.P11RootTransfer

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sfc
open scoped ENNReal NNReal Classical
open LQGMetric (measurable_distOn_iff measurable_distOn_apply)
namespace CriticalFK.P11
open MoT.Pf.S23_I1r MoT.Pf.S17_N4 MoT.S17 MoT.Pf.S17_N17_3b MoT.Pf.S17_N17_3
attribute [local irreducible] MoT.chg IGBlueprint.pullAdd IGBlueprint.regular nrm

theorem lastZero_property {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (Rprop : PlaneField → Prop)
    (hadd : ∀ {h}, Rprop h → ∀ {u : ℂ → ℝ}, Continuous u → Rprop (h + regular ⊤ u))
    (hmodel : ∃ S : Set PlaneField, MeasurableSet S ∧ (gaussField ⊤ K : Measure PlaneField) Sᶜ = 0 ∧
      ∀ G ∈ S, Rprop (G + regular ⊤ (fun z => -γ * Real.log ‖z‖))) :
    ∀ᵐ k ∂(fieldSample ⊤ latC).map (fun p => radField γ (lastZero 1 (Q γ - γ) p.1) p.2),
      Rprop k := by
  have hQ : γ < Q γ := by
    have h1 : γ / 2 < 2 / γ := by
      rw [div_lt_div_iff₀ two_pos hγ.1]; nlinarith [hγ.1, hγ.2]
    unfold Q QuantumZipper.Qc; linarith
  obtain ⟨Ω, _, P, H, F, hH, hF, hX⟩ := MoT.Sk04.ambient γ (U := ⊤) (G := latC) (v := 1)
    Lat.cylinder (K := S03F1.kerC) (σ := S03F1.circ) (Or.inl ⟨rfl, rfl, rfl⟩) hQ
  set μ : Measure (Fld (⊤ : Window)) := gaussField ⊤ K with hμ
  have := isGauss_K.1
  rw [← hμ] at this
  have hHμ : P.map H = μ := hH.2
  have : IsProbabilityMeasure (P.map H) := by rw [hHμ]; infer_instance
  have : IsProbabilityMeasure P := Measure.isProbabilityMeasure_of_map hH.1
  set X : Ω → Fld (⊤ : Window) := fun ω => H ω + regular ⊤ (fun z => -γ * Real.log ‖z‖ + F ω z) with hXd
  have hXm : AEMeasurable X P := hX.1
  set ℓ : ℂ → ℝ := fun z => -γ * Real.log ‖z‖ with hℓ
  have hℓL : LocallyIntegrable ℓ volume := by
    have h := (locInt_log_sub 0).smul (-γ)
    simp only [sub_zero] at h
    exact h
  set H' := hH.1.mk H with hH'
  set X' := hXm.mk X with hX'
  set D : Ω → Fld (⊤ : Window) := fun ω => X' ω + -(H' ω + regular ⊤ ℓ) with hD
  have hDm : Measurable D := by
    refine measurable_distOn_iff.2 fun φ => ?_
    show Measurable fun ω => X' ω φ + -(H' ω φ + regular ⊤ ℓ φ)
    exact ((measurable_distOn_apply φ).comp hXm.measurable_mk).add
      (((measurable_distOn_apply φ).comp hH.1.measurable_mk).add measurable_const).neg
  have hXsplit : ∀ ω, X ω = H ω + regular ⊤ ℓ + regular ⊤ (F ω) := by
    intro ω
    have := regular_add (f := ℓ) (g := F ω) hℓL (hF ω).1.locallyIntegrable
    rw [add_assoc, ← this]
  have hgood : ∀ᵐ ω ∂P, H ω = H' ω ∧ X ω = X' ω := hH.1.ae_eq_mk.and hXm.ae_eq_mk
  set N := toMeasurable P {ω | ¬(H ω = H' ω ∧ X ω = X' ω)} with hN
  have hN0 : P N = 0 := by rw [hN, measure_toMeasurable]; exact ae_iff.1 hgood
  set E : Set Ω := Nᶜ with hE
  have hEm : MeasurableSet E := (measurableSet_toMeasurable _ _).compl
  have hEae : ∀ᵐ ω ∂P, ω ∈ E := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω using hω
  have hDE : ∀ ω ∈ E, D ω = regular ⊤ (F ω) := by
    intro ω hω
    have h1 : H ω = H' ω ∧ X ω = X' ω := by
      by_contra h
      exact hω (subset_toMeasurable _ _ h)
    refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
    show X' ω φ + -(H' ω φ + regular ⊤ ℓ φ) = _
    rw [← h1.1, ← h1.2, hXsplit ω]
    show H ω φ + regular ⊤ ℓ φ + regular ⊤ (F ω) φ + -(H ω φ + regular ⊤ ℓ φ) = _
    ring
  classical
  set Fm : Ω → C(ℂ, ℝ) := fun ω => if ω ∈ E then ⟨F ω, (hF ω).1⟩ else 0 with hFm
  have hFmm : Measurable Fm := by
    refine ContinuousMap.measurable_iff_eval.2 fun z => ?_
    refine measurable_of_tendsto_metrizable (f := fun n => E.indicator fun ω => D ω (bumpT z n))
      (fun n => ((measurable_distOn_apply (bumpT z n)).comp hDm).indicator hEm)
      (tendsto_pi_nhds.2 fun ω => ?_)
    by_cases hω : ω ∈ E
    · simp only [indicator_of_mem hω, Fm, ite_eq_left hω, ContinuousMap.coe_mk]
      refine (tendsto_bumpT (hF ω).1 z).congr fun n => ?_
      rw [hDE ω hω, regular_apply (hF ω).1.locallyIntegrable]
    · simp only [indicator_of_notMem hω, Fm, ite_eq_right hω, ContinuousMap.zero_apply]
      exact tendsto_const_nhds
  obtain ⟨S, hSm, hS0, hS⟩ := hmodel
  set π : Fld (⊤ : Window) × C(ℂ, ℝ) → Fld (⊤ : Window) := fun p =>
    p.1 + regular ⊤ ℓ + regular ⊤ p.2 with hπ
  have hπm : Measurable π := by
    refine measurable_distOn_iff.2 fun φ => ?_
    show Measurable fun p : Fld (⊤ : Window) × C(ℂ, ℝ) => p.1 φ + regular ⊤ ℓ φ + regular ⊤ p.2 φ
    exact (((measurable_distOn_apply φ).comp measurable_fst).add measurable_const).add
      ((measurable_distOn_apply φ).comp (meas_regC.comp measurable_snd))
  set Z : Ω → Fld (⊤ : Window) × C(ℂ, ℝ) := fun ω => (H' ω, Fm ω) with hZ
  have hZm : Measurable Z := hH.1.measurable_mk.prodMk hFmm
  have hlaw : (P.map Z).map π =
      (fieldSample ⊤ latC).map (fun p => radField γ (lastZero 1 (Q γ - γ) p.1) p.2) := by
    rw [← hX.2, Measure.map_map hπm hZm]
    refine Measure.map_congr ?_
    filter_upwards [hEae, hgood] with ω hω h1
    show H' ω + regular ⊤ ℓ + regular ⊤ (Fm ω) = X ω
    rw [hXsplit ω, ← h1.1]
    simp only [Fm, ite_eq_left hω, ContinuousMap.coe_mk]
  have hZ0 : (P.map Z) (S ×ˢ univ)ᶜ = 0 := by
    rw [Measure.map_apply hZm (hSm.prod MeasurableSet.univ).compl]
    have h1 : P (H' ⁻¹' Sᶜ) = 0 := by
      rw [← Measure.map_apply hH.1.measurable_mk hSm.compl, ← Measure.map_congr hH.1.ae_eq_mk, hHμ]
      exact hS0
    refine measure_mono_null (t := H' ⁻¹' Sᶜ) (fun ω hω => ?_) h1
    exact fun h2 => hω ⟨h2, mem_univ _⟩
  rw [← hlaw]
  refine IGBlueprint.Lib.AeFactor.ae_map_of_image hπm (hSm.prod MeasurableSet.univ) hZ0 fun p hp => ?_
  exact hadd (hS p.1 hp.1) p.2.continuous

theorem cone_property {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (Rprop : PlaneField → Prop)
    (hchart : ∀ {h}, Rprop h → ∀ {τ σ : ℂ → ℂ}, Conf τ ⊤ ⊤ → Continuous σ →
      (∀ z, σ (τ z) = z) → (∀ z, τ (σ z) = z) → Rprop (chg γ ⊤ τ h))
    (hlast : ∀ᵐ k ∂(fieldSample ⊤ latC).map
      (fun p => radField γ (lastZero 1 (Q γ - γ) p.1) p.2), Rprop k) :
    ∀ᵐ h ∂coneField γ (4 - γ ^ 2), Rprop h := by
  have hd : coneDrift γ (4 - γ ^ 2) = Q γ - γ := (drift_disk hγ.1.ne').2
  have hQ : 0 < Q γ - γ := by
    have h1 : γ / 2 < 2 / γ := by
      rw [div_lt_div_iff₀ two_pos hγ.1]; nlinarith [hγ.1, hγ.2]
    unfold Q QuantumZipper.Qc; linarith
  obtain ⟨-, hlaw⟩ := MoT.Sk04.lastZero (U := ⊤) (G := latC) (v := 1) Lat.cylinder hQ
  set m := fieldSample ⊤ latC with hm
  have : IsProbabilityMeasure m := by rw [hm]; infer_instance
  set A1 : TwoSided × PlaneField → C(ℝ, ℝ) × PlaneField := fun p =>
    seenFrom (firstHit 1 (Q γ - γ) p.1) p.2 (MoT.Anc.lastTime (firstHit 1 (Q γ - γ) p.1) 0) 0 with hA1
  set A2 : TwoSided × PlaneField → C(ℝ, ℝ) × PlaneField := fun p =>
    (toR (lastZero 1 (Q γ - γ) p.1), p.2) with hA2
  have hA1m : AEMeasurable A1 m := hlaw.1
  have hA12 : m.map A1 = m.map A2 := hlaw.2
  have hstart : ∀ᵐ p ∂m, Start p.1 := by
    have h : MeasurePreserving (fun p : TwoSided × PlaneField => p.1) m twoSided := by
      rw [hm]
      unfold fieldSample
      exact measurePreserving_fst
    exact h.quasiMeasurePreserving.ae ae_start
  -- the law of the last-zero chart, in path and lateral field
  have hcont : ∀ b : TwoSided, Start b → Continuous (lastZero 1 (Q γ - γ) b) := fun b hb => cont_lz _ hb
  have htoR : ∀ f : ℝ → ℝ, Continuous f → (⇑(toR f)) = f := fun f hf => by
    unfold toR
    rw [dite_eq_left hf]
    rfl
  have hA2m : AEMeasurable A2 m := by
    classical
    set g : TwoSided → ℝ → ℝ := fun b => if Start b then lastZero 1 (Q γ - γ) b else fun _ => 0 with hg
    have hgc : ∀ b, Continuous (g b) := by
      intro b
      by_cases h : Start b
      · simp only [g, ite_eq_left h]; exact hcont b h
      · simp only [g, ite_eq_right h]; exact continuous_const
    refine ⟨fun p => (toR (g p.1), p.2), ?_, ?_⟩
    · refine Measurable.prodMk ?_ measurable_snd
      refine Measurable.comp (g := fun b => toR (g b)) ?_ measurable_fst
      refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
      have e : (fun b => toR (g b) x) = fun b => if Start b then lastZero 1 (Q γ - γ) b x else 0 := by
        funext b
        rw [htoR _ (hgc b)]
        by_cases h : Start b <;> simp [g, h]
      rw [e]
      exact Measurable.ite meas_start ((meas_lz _).comp measurable_prodMk_right) measurable_const
    · filter_upwards [hstart] with p hp
      simp only [A2, g, ite_eq_left hp]
  have hR : ∀ᵐ p ∂m, Rprop (radField γ (A2 p).1 (A2 p).2) := by
    have h0 := hlast
    have hgm : AEMeasurable (fun p => radField γ (lastZero 1 (Q γ - γ) p.1) p.2) m := by
      rw [hm]; exact aemeas_lz γ _
    filter_upwards [ae_of_ae_map hgm h0, hstart] with p hp hs
    simp only [A2, htoR _ (hcont p.1 hs)]
    exact hp
  have hR1 : ∀ᵐ p ∂m, Rprop (radField γ (A1 p).1 (A1 p).2) := by
    have h1 : ∀ᵐ y ∂m.map A2, Rprop (radField γ y.1 y.2) := by
      rw [Measure.map_congr hA2m.ae_eq_mk]
      refine IGBlueprint.Lib.AeFactor.ae_map_of_ae hA2m.measurable_mk ?_
      filter_upwards [hR, hA2m.ae_eq_mk] with p hp he
      rwa [← he]
    rw [← hA12] at h1
    exact ae_of_ae_map (p := fun y : C(ℝ, ℝ) × PlaneField => Rprop (radField γ y.1 y.2)) hA1m h1
  have hcone : ∀ᵐ p ∂m, Rprop (coneF γ p) := by
    have hint : ∀ᵐ p ∂m, IntegrableOn (gR γ (R γ p.1)) (Metric.closedBall 0 1) := by
      have h : MeasurePreserving (fun p : TwoSided × PlaneField => p.1) m twoSided := by
        rw [hm]
        unfold fieldSample
        exact measurePreserving_fst
      exact h.quasiMeasurePreserving.ae (ae_int γ)
    filter_upwards [hR1, hstart, hint] with p hp hs hi
    set f := R γ p.1 with hf
    have hfe : firstHit 1 (Q γ - γ) p.1 = f := by
      rw [hf]; unfold R dr; rw [hd]
    have hfc : Continuous f := cont_R γ hs
    set T := MoT.Anc.lastTime f 0 with hT
    have hg : LocallyIntegrable (gR γ f) volume := locInt (contOn_gR γ hfc) hi
    have hTc : Continuous fun x => f (T + x) := hfc.comp (continuous_const.add continuous_id)
    have hg' : LocallyIntegrable (gR γ fun x => f (T + x)) volume := by
      have h1 : LocallyIntegrable (fun z => gR γ f (Real.exp T • z)) volume :=
        locInt_dil hg (Real.exp_pos T).ne'
      have h2 := h1.add (locallyIntegrable_const (μ := volume) (Q γ * T))
      have h3 : (fun z => gR γ f (Real.exp T • z) + Q γ * T) =ᵐ[volume] gR γ (fun x => f (T + x)) := by
        filter_upwards [Measure.ae_ne volume (0 : ℂ)] with z hz
        have hl : Real.log ‖Real.exp T • z‖ = T + Real.log ‖z‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos T).le,
            Real.log_mul (Real.exp_pos T).ne' (norm_ne_zero_iff.2 hz), Real.log_exp]
        simp only [gR, hl]
        ring
      refine locallyIntegrable_iff.2 fun k hk => ?_
      exact (h2.integrableOn_isCompact hk).congr_fun_ae (ae_restrict_of_ae h3)
    have hA : radField γ (A1 p).1 (A1 p).2 = chg γ ⊤ (mulChart (Real.exp T)) (coneF γ p) := by
      have e1 : (⇑(A1 p).1) = fun x => f (T + x) := by
        show ⇑(toR fun x => firstHit 1 (Q γ - γ) p.1
          (MoT.Anc.lastTime (firstHit 1 (Q γ - γ) p.1) 0 + x) - 0) = _
        rw [hfe, ← hT]
        simp only [sub_zero]
        unfold toR
        rw [dite_eq_left hTc]
        rfl
      have e2 : (A1 p).2 = S03F1.comp ⊤ (mulChart (Real.exp T)) p.2 := by
        show S03F1.comp ⊤ (mulChart (Real.exp (MoT.Anc.lastTime (firstHit 1 (Q γ - γ) p.1) 0))) p.2 = _
        rw [hfe]
      rw [e1, e2]
      exact (chg_dil (Real.exp_pos T) rfl p.2 hg hg').symm
    rw [hA] at hp
    set c : ℝ := Real.exp T with hc
    have hc0 : (c : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos T).ne'
    have hci : ((c⁻¹ : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_inv]; exact inv_ne_zero hc0
    have h1 := hchart hp (conf_mul_plane hci) (σ := mulChart (c : ℂ))
      (continuous_const.mul continuous_id)
      (fun z => by simp [mulChart, hc0]) (fun z => by simp [mulChart, hc0])
    rw [chg_comp γ (conf_mul_plane hc0) (conf_mul_plane hci)] at h1
    have e : mulChart (c : ℂ) ∘ mulChart ((c⁻¹ : ℝ) : ℂ) = id := by
      funext z; simp [mulChart, hc0]
    rwa [e, chg_id] at h1
  obtain ⟨F, hFm, hFae⟩ := aemeas_coneF γ
  rw [coneField_eq, ← hm, Measure.map_congr hFae]
  refine IGBlueprint.Lib.AeFactor.ae_map_of_ae hFm ?_
  filter_upwards [hcone, hFae] with p hp he
  rwa [← he]

end CriticalFK.P11
