import CriticalFK.P91Marking
import CriticalFK.P91NetSpaces
import CriticalFK.S04Statements4

/-! P91: **`L4_4_labels`** from `L4_4_joint` and `U4_2_local_chaos`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal Classical BoundedContinuousFunction

namespace CriticalFK.P91
open CriticalFK.S04

variable {s : ℝ}

theorem sub_near : ∀ᶠ γ : ℝ in 𝓝[<] 2, Subcritical γ := by
  have h : √(8 / 3 : ℝ) < 2 := by rw [Real.sqrt_lt' two_pos]; norm_num
  filter_upwards [Ioo_mem_nhdsLT h] with γ hγ using hγ

/-! ## The critical disk -/

/-- The mass of the boundary, as a bounded test function. -/
def massTest (s : ℝ) : DiskState →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun d => min 1 |(d.2.2.mass : ℝ) - s|)
    (continuous_const.min (((NNReal.continuous_coe.comp (FiniteMeasure.continuous_mass.comp continuous_snd.snd)).sub continuous_const).abs)) 1
    fun d => by rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (abs_nonneg _))]; exact min_le_left _ _

theorem mass_eq {d : DiskState} (hs : 0 < s) (H : CircleLength d.2.2 s) : (d.2.2.mass : ℝ) = s := by
  have h : ((d.2.2.mass : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal s := by rw [FiniteMeasure.ennreal_mass]; exact H.2.1
  have := congrArg ENNReal.toReal h
  rwa [ENNReal.coe_toReal, ENNReal.toReal_ofReal hs.le] at this

/-- The critical disk has boundary length `s`. -/
theorem critical_mass (hj : L4_4_joint) (hs : 0 < s) : ∀ᵐ d ∂diskLaw 2 s, (d.2.2 : Measure ℂ) univ = ENNReal.ofReal s := by
  obtain ⟨h1, h2⟩ := hj s hs
  have hP := (h1 2 (Or.inr rfl)).2
  have hO : OpensMeasurableSpace DiskState := net_diskState.opens
  have h3 := h2 (massTest s)
  have h4 : (fun γ => ∫ d, massTest s d ∂diskLaw γ s) =ᶠ[𝓝[<] 2] fun _ => 0 := by
    filter_upwards [sub_near] with γ hγ
    refine integral_eq_zero_of_ae ((diskLaw_good hγ hs).mono fun d hd => ?_)
    show min 1 |(d.2.2.mass : ℝ) - s| = 0
    rw [mass_eq hs hd]; simp
  have h5 : ∫ d, massTest s d ∂diskLaw 2 s = 0 := tendsto_nhds_unique (h3.congr' h4) tendsto_const_nhds
  have h6 := (integral_eq_zero_iff_of_nonneg (fun d => le_min zero_le_one (abs_nonneg _)) ((massTest s).integrable _)).1 h5
  filter_upwards [h6] with d hd
  have hd : min 1 |(d.2.2.mass : ℝ) - s| = 0 := hd
  have h7 : |(d.2.2.mass : ℝ) - s| = 0 := by
    rcases min_choice 1 |(d.2.2.mass : ℝ) - s| with h | h
    · rw [h] at hd; exact absurd hd one_ne_zero
    · rwa [h] at hd
  rw [← FiniteMeasure.ennreal_mass, ← sub_eq_zero.1 (abs_eq_zero.1 h7), ENNReal.ofReal_coe_nnreal]

/-- The boundary measure of the critical disk has no atoms and full support. -/
theorem critical_good (hc : U4_2_local_chaos) (hj : L4_4_joint) (hs : 0 < s) : ∀ᵐ d ∂diskLaw 2 s, CircleLength d.2.2 s := by
  obtain ⟨h1, -⟩ := hj s hs
  have hm := (h1 2 (Or.inr rfl)).1
  have hlaw : diskLaw 2 s = stripNoiseLaw.map fun ω => diskState 2 (S04.diskField 2 s ω) := by
    unfold diskLaw shapeLaw; rw [ite_eq_left rfl]
  have hmass := critical_mass hj hs
  rw [hlaw] at hmass ⊢
  refine (ae_map_iff hm.aemeasurable ((measurableSet_circleLength s).preimage measurable_snd.snd)).2 ?_
  have h2 := ae_of_ae_map hm.aemeasurable hmass
  -- the field itself is a measurable function of the sample
  have hf : Measurable (S04.diskField 2 s) := measurable_fst.comp hm
  have mb : Measurable (boundaryCritical hWin {0}ᶜ) := (hc.1 hWin {0}ᶜ S08L.flat_zero).1.1
  have ep : shapePerimeter 2 = fun ω => boundaryCritical hWin {0}ᶜ (ofStrip 2 (stripShape 2 ω)) univ := by
    funext ω
    unfold shapePerimeter stripLengthInitial
    rw [ite_eq_left rfl]
    unfold stripBoundaryCritical
    rw [Measure.map_apply P90.measurable_stripBoundary MeasurableSet.univ, preimage_univ]; rfl
  have mp : Measurable (shapePerimeter 2) := by
    rw [ep]
    exact (Measure.measurable_coe MeasurableSet.univ).comp
      (mb.comp ((measurable_ofStrip 2).comp (P90.measurable_stripShape 2)))
  set c : StripNoise → ℝ := fun ω => perimeterShift 2 (s / boundaryScale 2) (shapePerimeter 2 ω) with hcd
  have mc : Measurable c := ((measurable_const.div mp.ennreal_toReal).log).const_mul (2 / 2)
  have hP : IsProbabilityMeasure (stripNoiseLaw.map fun ω => ofStrip 2 (IGBlueprint.shift (stripShape 2 ω) (c ω))) :=
    (Measure.isProbabilityMeasure_map_iff ((measurable_ofStrip 2).comp
      (S04C3.meas_shift (P90.measurable_stripShape 2) mc)).aemeasurable).2 inferInstance
  have h3 := ((hc.1 hWin {0}ᶜ S08L.flat_zero).2 _ hP (edge_law 2 mc))
  have h4 := ae_of_ae_map ((measurable_ofStrip 2).comp (S04C3.meas_shift (P90.measurable_stripShape 2) mc)).aemeasurable h3
  filter_upwards [h2, h4] with ω h5 h6
  set K : HField := ofStrip 2 (S04.diskField 2 s ω) with hK
  have h6 : (∀ x, boundaryCritical hWin {0}ᶜ K {x} = 0) ∧
      ∀ O : Set ℝ, IsOpen O → O.Nonempty → O ⊆ {0}ᶜ → 0 < boundaryCritical hWin {0}ᶜ K O := h6
  have e : halfLength 2 K = ENNReal.ofReal (boundaryScale 2) • boundaryCritical hWin {0}ᶜ K := by
    unfold halfLength boundaryInitial; rw [ite_eq_left rfl]
  have h7 : (finiteVersion ((halfLength 2 K).map bd) : Measure ℂ) univ = ENNReal.ofReal s := by
    have h := h5
    rw [lengthState_eq 2 (S04.diskField 2 s ω)] at h; exact h
  have h8 : halfLength 2 K univ = ENNReal.ofReal s := by
    by_cases hF : IsFiniteMeasure ((halfLength 2 K).map bd)
    · rw [finiteVersion_coe, Measure.map_apply measurable_bd MeasurableSet.univ, preimage_univ] at h7
      exact h7
    · have : finiteVersion ((halfLength 2 K).map bd) = 0 := by unfold finiteVersion; exact dite_eq_right hF
      rw [this] at h7
      exact absurd h7.symm (ENNReal.ofReal_pos.2 hs).ne'
  have hb : ENNReal.ofReal (boundaryScale 2) ≠ 0 := fun h => by
    rw [e, h, zero_smul] at h8
    exact (ENNReal.ofReal_pos.2 hs).ne' h8.symm
  refine state_circle (circleLength_of (fun x => ?_) (fun O hO hne hO0 => ?_) h8)
  · show halfLength 2 K {x} = 0
    rw [e, Measure.smul_apply, smul_eq_mul]
    exact mul_eq_zero_of_right _ (h6.1 x)
  · show 0 < halfLength 2 K O
    rw [e, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos hb (h6.2 O hO hne hO0).ne'

/-! ## The labels -/

theorem measurable_labelState (t : ℕ → ℝ) : Measurable (labelState t) :=
  measurable_id.prodMk (measurable_pi_iff.2 fun _ =>
    measurable_label.comp (measurable_snd.snd.prodMk (measurable_const.prodMk measurable_const)))

theorem neg_one_mem : (-1 : ℂ) ∈ boundaryCircle := by simp [boundaryCircle]

/-- Joint continuity of the labels in the state and in the parameters. -/
theorem labelState_tendsto (hs : 0 < s) {ι : Type*} {l : Filter ι} {t : ι → ℕ → ℝ} {t₂ : ℕ → ℝ}
    (ht : ∀ j, Tendsto (fun i => t i j) l (𝓝 (t₂ j))) {d : DiskState} (hd : CircleLength d.2.2 s) :
    Tendsto (fun p : DiskState × ι => labelState (t p.2) p.1) (𝓝[{d | CircleLength d.2.2 s}] d ×ˢ l) (𝓝 (labelState t₂ d)) := by
  set S : Set DiskState := {d | CircleLength d.2.2 s} with hS
  have h1 : Tendsto (fun d : DiskState => d) (𝓝[S] d) (𝓝 d) := tendsto_id.mono_left nhdsWithin_le_nhds
  refine (h1.comp tendsto_fst).prodMk_nhds (tendsto_pi_nhds.2 fun j => ?_)
  have hv : Tendsto (fun e : S => (e : DiskState).2.2) (comap (↑) (𝓝 d)) (𝓝 d.2.2) :=
    (continuous_snd.snd.tendsto d).comp tendsto_comap
  have h2 := label_unif hs (fun e : S => e.2) hd neg_one_mem hv
  have h3 : TendstoUniformly (fun (e : DiskState) r => if CircleLength e.2.2 s then boundaryLabel e.2.2 (-1) r else boundaryLabel d.2.2 (-1) r)
      (boundaryLabel d.2.2 (-1)) (𝓝[S] d) := by
    rw [Metric.tendstoUniformly_iff] at h2 ⊢
    intro ε hε
    have h4 := h2 ε hε
    rw [eventually_comap] at h4
    filter_upwards [nhdsWithin_le_nhds h4] with e he r
    split_ifs with h5
    · exact he ⟨e, h5⟩ rfl r
    · rw [dist_self]; exact hε
  have h6 : Tendsto (fun p : DiskState × ι => boundaryLabel p.1.2.2 (-1) (t p.2 j)) (𝓝[S] d ×ˢ l) (𝓝 (boundaryLabel d.2.2 (-1) (t₂ j))) := by
    have hc := (label_cont hs hd neg_one_mem).tendsto (t₂ j)
    rw [Metric.tendsto_nhds]
    intro ε hε
    rw [Metric.tendstoUniformly_iff] at h3
    have h7 := (h3 (ε / 2) (half_pos hε)).and self_mem_nhdsWithin
    have h8 := (Metric.tendsto_nhds.1 (hc.comp (ht j))) (ε / 2) (half_pos hε)
    filter_upwards [h7.prod_mk h8] with p hp
    have h9 := hp.1.1 (t p.2 j)
    rw [ite_eq_left (show CircleLength p.1.2.2 s from hp.1.2), dist_comm] at h9
    have h10 : dist (boundaryLabel d.2.2 (-1) (t p.2 j)) (boundaryLabel d.2.2 (-1) (t₂ j)) < ε / 2 := hp.2
    linarith [dist_triangle (boundaryLabel p.1.2.2 (-1) (t p.2 j)) (boundaryLabel d.2.2 (-1) (t p.2 j)) (boundaryLabel d.2.2 (-1) (t₂ j))]
  exact h6

theorem completelyRegular_dist : CompletelyRegularSpace StripField := by
  have : Topology.IsInducing (fun (h : StripField) (φ : LQGMetric.TestOn IGBlueprint.quantumStrip) => h φ) := ⟨rfl⟩
  exact this.completelyRegularSpace

theorem completelyRegular_finiteMeasure : CompletelyRegularSpace (FiniteMeasure ℂ) := by
  have h : Topology.IsInducing (fun (φ : WeakDual ℝ≥0 (ℂ →ᵇ ℝ≥0)) (f : ℂ →ᵇ ℝ≥0) => φ f) := ⟨rfl⟩
  exact (h.comp (FiniteMeasure.isEmbedding_toWeakDualBCNN ℂ).isInducing).completelyRegularSpace

/-- **L4.4, labels.** -/
theorem L4_4_labels_of (hc : CriticalFK.S04.U4_2_local_chaos) (hj : CriticalFK.S04.L4_4_joint) : CriticalFK.S04.L4_4_labels := by
  refine ⟨LengthCoordinates_of, fun s hs t t₂ ht f => ?_⟩
  obtain ⟨h1, h2⟩ := hj s hs
  have hO : OpensMeasurableSpace (DiskState × (ℕ → ℂ)) := (net_diskState.prod Net.of_secondCountable).opens
  have r1 := completelyRegular_dist
  have r2 := completelyRegular_finiteMeasure
  have mf : Measurable f := f.continuous.measurable
  have e : ∀ γ (u : ℕ → ℝ), ∫ x, f x ∂labelledDiskLaw γ s u = ∫ d, f (labelState u d) ∂diskLaw γ s := fun γ u =>
    integral_map (measurable_labelState u).aemeasurable mf.aestronglyMeasurable
  simp only [e]
  have hP₂ := (h1 2 (Or.inr rfl)).2
  -- probability laws for all parameters
  let P : ℝ → Measure DiskState := fun γ => if Subcritical γ then diskLaw γ s else diskLaw 2 s
  have hP : ∀ γ, IsProbabilityMeasure (P γ) := fun γ => by
    by_cases h : Subcritical γ
    · simp only [P, h, ite_true]; exact (h1 γ (Or.inl h)).2
    · simp only [P, h, ite_false]; exact hP₂
  have eP : ∀ᶠ γ in 𝓝[<] (2 : ℝ), P γ = diskLaw γ s := sub_near.mono fun γ h => ite_eq_left h
  have key := weak_ext (l := 𝓝[<] (2 : ℝ)) (P := P) (R := diskLaw 2 s) (S := {d | CircleLength d.2.2 s})
    (F := fun γ d => f (labelState (t γ) d)) (F₀ := fun d => f (labelState t₂ d)) (M := ‖f‖) net_diskState
    (by filter_upwards [sub_near, eP] with γ h h'; rw [h']; exact diskLaw_good h hs) (critical_good hc hj hs)
    (fun g => (h2 g).congr' (eP.mono fun γ h => by show _ = ∫ x, g x ∂P γ; rw [h]))
    (fun γ => mf.comp (measurable_labelState _)) (mf.comp (measurable_labelState _))
    (fun γ d => f.norm_coe_le_norm _) (fun d => f.norm_coe_le_norm _)
    (fun d hd => (f.continuous.tendsto _).comp (labelState_tendsto hs ht hd))
  exact key.congr' (eP.mono fun γ h => by show ∫ d, f (labelState (t γ) d) ∂P γ = _; rw [h])

end CriticalFK.P91
