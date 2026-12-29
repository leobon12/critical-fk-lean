import CriticalFK.P1744Disk
import CriticalFK.P546Plan

/-! P1744: `P546.Gap2`: the covers of Proposition 8.1 for success events dominated by local functions of the fields. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1744
open MoT.S03S2 S10 S15 P348 P348.Fix

theorem fit_ev {Rl : ℝ} {x₁ : ℂ} {ρ₁ ρ₂ : ℝ} (h0 : 0 ≤ ρ₁) (h1 : ρ₁ < ρ₂) (h2 : ρ₂ ≤ 1) (h3 : ‖x₁‖ + ρ₁ ≤ Rl) :
    ∀ᶠ N : ℕ in atTop, Fit (Rl := Rl) x₁ ρ₁ ρ₂ N := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Tendsto (fun N : ℕ => 61 * rad N) atTop (𝓝 0) := by
    simpa [rad] using (tend_exp (a := Real.log 2 / 9) (by positivity)).const_mul 61
  filter_upwards [h4.eventually (gt_mem_nhds (sub_pos.2 h1)), eventually_ge_atTop 1] with N h5 h6
  exact ⟨h0, h2, h1, h3, h5, h6⟩

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Ω → PlaneField × AuxiliaryField}
  {Φ : ℤ → LocalPair Uw → ℝ≥0∞} {T : Set (LocalPair Uw)} {bad : GridCode → Set Ω} {O : Set ℂ}

/-- **The cover of one small disk.** -/
theorem one_disk {Rl : ℝ} (F : FT Rl) {x₁ : ℂ} {ρ₁ ρ₂ : ℝ} (h0 : 0 ≤ ρ₁) (h1 : ρ₁ < ρ₂) (h2 : ρ₂ ≤ 1) (h3 : ‖x₁‖ + ρ₁ ≤ Rl)
    (hO : Metric.closedBall x₁ ρ₂ ⊆ O) (hE : Measurable E) (hP : Prods μ E Φ bad O) (hΦ : ∀ i, Measurable (Φ i)) (hΦ1 : ∀ i f, Φ i f ≤ 1)
    (hT : MeasurableSet T) (hTq : prototypePairLaw Uw 6 Tᶜ ≤ ENNReal.ofReal (F.q₀ / 2)) {R : ℝ} (hR : Metric.closedBall x₁ ρ₂ ⊆ Metric.ball 0 R)
    (hac : μ.map (fun ω => loc (Bw x₁ ρ₂) (E ω)) ≪ prototypePairLaw (Bw x₁ ρ₂) R) {I : Set ℕ} {G : ℕ → Finset ℤ}
    (hG : ∀ N ∈ I, GoodLabels (1/10) N (G N) ∧ ∀ i ∈ G N, ∫⁻ f, Φ i f ∂prototypePairLaw Uw 6 ≤ ENNReal.ofReal (F.q₀ / 2)) :
    Tendsto (fun N : ℕ => μ {ω | ¬ P546.TrialCover O (Metric.closedBall x₁ ρ₁) (G N) (rad N)
      (fun c => P546.trialPair c (E ω) ∈ T ∧ ω ∉ bad c)}) (atTop ⊓ 𝓟 I) (𝓝 0) := by
  have mp : Measurable fun ω => loc (Bw x₁ ρ₂) (E ω) := (meas_loc _).comp hE
  have hpm : IsFiniteMeasure (μ.map fun ω => loc (Bw x₁ ρ₂) (E ω)) := inferInstance
  have hpd := P53.disk_probability 0 F.hRb0
  obtain ⟨N₁, hN₁⟩ := rates F (by norm_num)
  have hfit := fit_ev (Rl := Rl) h0 h1 h2 h3
  -- the two laws of the window
  have hcl : closure (points (Bw x₁ ρ₂)) ⊆ Metric.closedBall x₁ ρ₂ := closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
  have hac2 : μ.map (fun ω => loc (Bw x₁ ρ₂) (E ω)) ≪
      ((S01.diskLaw 0 F.Rb).prod (S01.diskLaw 0 F.Rb)).map (readPair (Bw x₁ ρ₂)) := by
    obtain ⟨N, H⟩ := hfit.exists
    exact hac.trans (pair_class F.hRb0 ((isCompact_closedBall x₁ ρ₂).of_isClosed_subset isClosed_closure hcl)
      (fun y hy => mem_Dk.2 (win F H (hcl hy))) (hcl.trans hR) ⟨x₁, Metric.mem_ball_self (by linarith)⟩).1
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  set η : ℝ≥0∞ := min (ε / 2) 1 with hη
  have hη0 : η ≠ 0 := (lt_min (ENNReal.half_pos hε.ne') one_pos).ne'
  have hηt : η ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  have hfin : IsFiniteMeasure (((S01.diskLaw 0 F.Rb).prod (S01.diskLaw 0 F.Rb)).map (readPair (Bw x₁ ρ₂))) := inferInstance
  obtain ⟨δ, hδ, Hδ⟩ := ac_eps hac2 hη0
  have hrate : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.exp (-(yy N / 4))) * F.Cf + ENNReal.ofReal (Real.exp (-(yy N / 4))) * F.Cf +
      ENNReal.ofReal (Real.exp (-(yy N / 4))) * F.Cf / η) atTop (𝓝 0) := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have a1 : Tendsto (fun N : ℕ => Real.exp (-(yy N / 4))) atTop (𝓝 0) := by
      refine (tend_exp (a := Real.log 2 / 4) (by positivity)).congr fun N => ?_
      congr 1; unfold yy; ring
    have a2 : Tendsto (fun N : ℕ => ENNReal.ofReal (Real.exp (-(yy N / 4))) * F.Cf) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal a1) (b := F.Cf) (Or.inr F.Cf_fin)
    have a3 := ENNReal.Tendsto.div_const a2 (b := η) (Or.inr hη0)
    simpa using (a2.add a2).add a3
  refine eventually_inf_principal.2 ?_
  filter_upwards [hfit, hrate.eventually (gt_mem_nhds hδ), eventually_ge_atTop N₁] with N H h4 h5 hNI
  obtain ⟨hG1, hG2⟩ := hG N hNI
  obtain ⟨r, b0, b1, b2, b3, b4, b5, b6, b7⟩ := hN₁ N h5 (G N) hG1
  have hfail : ∀ i ∈ G N, (ShellTests.mk cat1 draw1 (EV Φ T)).prototypeFailure 6 i ≤ ENNReal.ofReal F.q₀ := fun i hi =>
    proto_le hΦ1 hT F.hq₀.1.le hTq (hG2 i hi)
  have h6 := ref_disk F H hΦ hΦ1 hT hη0 hηt hfail b3 (by positivity) b1 b2 (by positivity) b4 b5 b6 (b7 _ (EV_meas hΦ hT) hfail)
  have h7 := Hδ _ (meas_Rare F H hΦ hT r (G N) (3 * yy N) η) (h6.trans_lt h4)
  refine (mu_disk F hE hP H hO hΦ hT r (G N) (3 * yy N) η).trans ((add_le_add h7.le le_rfl).trans ?_)
  exact (add_le_add (min_le_left _ _) (min_le_left _ _)).trans (ENNReal.add_halves ε).le

/-- Covers of finitely many sets give a cover of the union. -/
theorem cover_union {ι : Type*} (t : Finset ι) (K : ι → Set ℂ) {K' : Set ℂ} (hK : K' ⊆ ⋃ i ∈ t, K i) {G : Finset ℤ} {ρ : ℝ} {p : GridCode → Prop}
    (h : ∀ i ∈ t, P546.TrialCover O (K i) G ρ p) : P546.TrialCover O K' G ρ p := by
  choose! S h1 h2 using h
  refine ⟨t.biUnion S, fun c hc => ?_, fun z hz => ?_⟩
  · obtain ⟨i, hi, hc⟩ := Finset.mem_biUnion.1 hc
    exact h1 i hi c hc
  · obtain ⟨i, hi, hz⟩ := mem_iUnion₂.1 (hK hz)
    obtain ⟨c, hc, hd⟩ := h2 i hi z hz
    exact ⟨c, Finset.mem_biUnion.2 ⟨i, hi, hc⟩, hd⟩

/-- **The covers of Proposition 8.1** for dominated success events, with constants before everything. -/
theorem Gap2_of : CriticalFK.P546.Gap2 := by
  obtain ⟨q, hq, HF⟩ := exists_FT
  refine ⟨q / 2, Real.log 2 / 9, by positivity, div_pos (Real.log_pos (by norm_num)) (by norm_num), ?_⟩
  intro Ω _ μ _ E hE O hO hac Φ T bad hΦ hΦ1 hT hTq _ hP I G _ hG K hK hKO
  have hloc : ∀ x ∈ K, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ Metric.closedBall x ρ ⊆ O := fun x hx => by
    obtain ⟨ρ, h1, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds (hKO hx))
    exact ⟨min ρ 1, lt_min h1 one_pos, min_le_right _ _, (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans h2⟩
  choose! ρ h1 h2 h3 using hloc
  obtain ⟨t, ht, hcov⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x (ρ x / 2)) fun x hx => Metric.ball_mem_nhds x (half_pos (h1 x hx))
  have hone : ∀ x ∈ t, Tendsto (fun N : ℕ => μ {ω | ¬ P546.TrialCover O (Metric.closedBall x (ρ x / 2)) (G N) (rad N)
      (fun c => P546.trialPair c (E ω) ∈ T ∧ ω ∉ bad c)}) (atTop ⊓ 𝓟 I) (𝓝 0) := fun x hx => by
    have hp := h1 x (ht x hx)
    obtain ⟨F, hF⟩ := HF (‖x‖ + ρ x / 2) (by positivity)
    subst hF
    obtain ⟨R, hR, ha⟩ := hac x (ρ x) (h3 x (ht x hx))
    exact one_disk F (by positivity) (by linarith) (h2 x (ht x hx)) le_rfl (h3 x (ht x hx)) hE hP hΦ hΦ1 hT hTq hR ha hG
  have hsum := tendsto_finsetSum t hone
  rw [Finset.sum_const_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun N => ?_
  refine (measure_mono fun ω hω => ?_).trans (measure_biUnion_finset_le t _)
  by_contra hno
  simp only [mem_iUnion, not_exists] at hno
  exact hω (cover_union t (fun x => Metric.closedBall x (ρ x / 2)) (hcov.trans (iUnion₂_mono fun x _ => Metric.ball_subset_closedBall))
    fun x hx => not_not.1 (hno x hx))

end CriticalFK.P1744
