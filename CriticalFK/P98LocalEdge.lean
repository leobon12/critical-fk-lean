import CriticalFK.P98Radial
import CriticalFK.S04Statements2
import MoT.S03S2F
import MoT.S08LA
import MoT.S03A6BA

/-! P98: the boundary measure of the disk, read on the real line, converges locally in probability away from the origin. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
set_option autoImplicit false
namespace CriticalFK.P98
open CriticalFK.S04 (drift stripNoiseLaw StripNoise StripField stripShape)

/-- The half-plane field of the disk. -/
def hlf (γ : ℝ) (ω : StripNoise) : HField := chg γ hWin Complex.log (stripShape γ ω)

/-- Its radial part. -/
def rad (γ : ℝ) (ω : StripNoise) (z : ℂ) : ℝ := hat 2 (drift γ) ω.1 (Real.log ‖z‖) - Q γ * Real.log ‖z‖

theorem hlf_eq : ∀ᵐ ω ∂stripNoiseLaw, ∀ γ, hlf γ ω = ω.2 + regular hWin (rad γ ω) := by
  filter_upwards [hat_continuous] with ω hω γ
  have h := S06P9.ofStrip_toStrip γ (radField γ (hat 2 (drift γ) ω.1) ω.2)
  unfold Anc6.toStrip at h
  rw [S06O2.chg_radField (hω (drift γ)) γ ω.2] at h
  exact h

theorem measurable_hlf (γ : ℝ) : Measurable (hlf γ) :=
  (measurable_chg γ S06P9.conf_log).comp (P90.measurable_stripShape γ)

theorem radial_cont {ω : StripNoise} (hω : ∀ a, Continuous (hat 2 a ω.1)) (γ : ℝ) :
    ContinuousOn (rad γ ω) (points hWin ∪ onLine {0}ᶜ) := by
  have hl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin ∪ onLine {0}ᶜ) :=
    ContinuousOn.log continuous_norm.continuousOn fun z hz h0 => S03A6B.half_ne0 (norm_eq_zero.1 h0 ▸ hz)
  exact ((hω _).comp_continuousOn hl).sub (continuousOn_const.mul hl)

theorem measurable_rad : Measurable fun p : ℝ × StripNoise × ℂ => rad p.1 p.2.1 p.2.2 := by
  have hl : Measurable fun p : ℝ × StripNoise × ℂ => Real.log ‖p.2.2‖ := Real.measurable_log.comp measurable_snd.snd.norm
  exact (measurable_hat_joint.comp ((measurable_drift.comp measurable_fst).prodMk (measurable_snd.fst.fst.prodMk hl))).sub
    ((measurable_Q.comp measurable_fst).mul hl)

theorem edge_law : LocGFFEdge hWin {0}ᶜ (stripNoiseLaw.map (Prod.snd : StripNoise → HField)) := by
  have h : stripNoiseLaw.map (Prod.snd : StripNoise → HField) = gaussField hWin latH := by
    unfold stripNoiseLaw fieldSample
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  rw [h]; exact S03S2.edge_latH

theorem hlf_law (γ : ℝ) : LocGFFEdge hWin {0}ᶜ (stripNoiseLaw.map (hlf γ)) := by
  have h := S03S2.locGFFEdge_add (J := {0}ᶜ) isOpen_compl_singleton measurable_snd.aemeasurable
    (fun z => measurable_rad.comp ((measurable_const (a := γ)).prodMk (measurable_id.prodMk (measurable_const (a := z)))))
    (hat_continuous.mono fun ω hω => radial_cont hω γ) edge_law
  rwa [Measure.map_congr (hlf_eq.mono fun ω hω => hω γ)]

/-- Convergence in probability under the law of a random field gives it for the field. -/
theorem inProb_comp {Ω F : Type} [MeasurableSpace Ω] [MeasurableSpace F] {P : Measure Ω} {K : Ω → F} (hK : AEMeasurable K P)
    {l : Filter ℝ} {X : ℝ → F → ℝ} {Y : F → ℝ} (h : S04.InProbability (P.map K) l X Y) :
    S04.InProbability P l (fun t ω => X t (K ω)) (fun ω => Y (K ω)) := fun ε hε =>
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h ε hε) (fun _ => bot_le)
    fun t => Measure.le_map_apply hK {x | ε < |X t x - Y x|}

theorem edge_local (hC : S04.U4_2_local_chaos) : S04.LocalMeasureProbability stripNoiseLaw {0}ᶜ (𝓝[<] (2 : ℝ))
    (fun γ ω => S04.boundaryBelow γ {0}ᶜ (hlf γ ω)) (fun ω => S04.boundaryCritical hWin {0}ᶜ (hlf 2 ω)) := by
  have hm2 : Measurable fun p : StripNoise × ℂ => rad 2 p.1 p.2 := measurable_rad.comp (measurable_const.prodMk measurable_id)
  have hsup : ∀ K : Set ℂ, IsCompact K → K ⊆ points hWin ∪ onLine {0}ᶜ → S04.InProbability stripNoiseLaw (𝓝[<] (2 : ℝ))
      (fun γ ω => S04.compactSup K fun z => rad γ ω z - rad 2 ω z) fun _ => 0 := fun K hK hKU => by
    have hl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) K :=
      ContinuousOn.log continuous_norm.continuousOn fun z hz h0 => S03A6B.half_ne0 (norm_eq_zero.1 h0 ▸ hKU hz)
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn hl
    refine sup_small (c := fun γ => |drift γ| * |R| + |Q γ - Q 2| * |R|) ?_ (fun _ => by positivity) fun γ ω z hz => ?_
    · have h1 := (drift_tendsto.abs).mul_const |R|
      have h2 := ((Q_tendsto.sub_const (Q 2)).abs).mul_const |R|
      rw [abs_zero, zero_mul] at h1
      rw [sub_self, abs_zero, zero_mul] at h2
      simpa using h1.add h2
    · have hz' : |Real.log ‖z‖| ≤ |R| := (hR z hz).trans (le_abs_self R)
      have e : rad γ ω z - rad 2 ω z = (hat 2 (drift γ) ω.1 (Real.log ‖z‖) - hat 2 0 ω.1 (Real.log ‖z‖)) +
          -((Q γ - Q 2) * Real.log ‖z‖) := by unfold rad; rw [drift_two]; ring
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ((hat_lip _ _ _).trans (mul_le_mul_of_nonneg_left hz' (abs_nonneg _))) ?_)
      rw [abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_left hz' (abs_nonneg _)
  have h1 := hC.2.2.2 StripNoise inferInstance stripNoiseLaw inferInstance hWin {0}ᶜ Prod.snd rad (rad 2) S08L.flat_zero
    measurable_snd edge_law measurable_rad hm2 (hat_continuous.mono fun ω hω => ⟨radial_cont hω 2, fun γ _ => radial_cont hω γ⟩) hsup
  have h2 := hC.2.2.2 StripNoise inferInstance stripNoiseLaw inferInstance hWin {0}ᶜ Prod.snd (fun _ => rad 2) (rad 2) S08L.flat_zero
    measurable_snd edge_law (hm2.comp measurable_snd) hm2
    (hat_continuous.mono fun ω hω => ⟨radial_cont hω 2, fun γ _ => radial_cont hω 2⟩) fun K _ _ =>
      sup_small (c := fun _ => 0) tendsto_const_nhds (fun _ => le_rfl) fun γ ω z _ => by simp
  have hP : IsProbabilityMeasure (stripNoiseLaw.map (hlf 2)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_hlf 2).aemeasurable).2 inferInstance
  have h3 := ((hC.1 hWin {0}ᶜ S08L.flat_zero).1.2 _ hP (hlf_law 2)).2
  intro f hf hfc hfs
  have h4 := inProb_congr (inProb_comp (measurable_hlf 2).aemeasurable (h3 f hf hfc hfs))
    (X' := fun γ ω => ∫ x, f x ∂S04.boundaryBelow γ {0}ᶜ (ω.2 + regular hWin (rad 2 ω)))
    (Eventually.of_forall fun γ => hlf_eq.mono fun ω hω => by simp only [hω 2]) (EventuallyEq.refl _ _)
  have h5 := tendstoInMeasure_ae_unique (inProb_iff.1 (h2 f hf hfc hfs)) (inProb_iff.1 h4)
  exact inProb_congr (h1 f hf hfc hfs) (Eventually.of_forall fun γ => hlf_eq.mono fun ω hω => by simp only [hω γ]) h5

/-- Local finiteness, no atoms and positivity for the critical boundary measure. -/
theorem edge_critical (hC : S04.U4_2_local_chaos) : ∀ᵐ ω ∂stripNoiseLaw,
    S04.LocalFiniteOn {0}ᶜ (S04.boundaryCritical hWin {0}ᶜ (hlf 2 ω)) ∧
    (∀ x, S04.boundaryCritical hWin {0}ᶜ (hlf 2 ω) {x} = 0) ∧
    ∀ O : Set ℝ, IsOpen O → O.Nonempty → O ⊆ {0}ᶜ → 0 < S04.boundaryCritical hWin {0}ᶜ (hlf 2 ω) O := by
  have hP : IsProbabilityMeasure (stripNoiseLaw.map (hlf 2)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_hlf 2).aemeasurable).2 inferInstance
  obtain ⟨h1, h2⟩ := hC.1 hWin {0}ᶜ S08L.flat_zero
  exact (ae_of_ae_map (measurable_hlf 2).aemeasurable (h1.2 _ hP (hlf_law 2)).1).and
    (ae_of_ae_map (measurable_hlf 2).aemeasurable (h2 _ hP (hlf_law 2)))

theorem edge_fin {γ : ℝ} (hγ : γ < 2) (h : HField) {k : Set ℝ} (hk : IsCompact k) (hkI : k ⊆ {0}ᶜ) :
    S04.boundaryBelow γ {0}ᶜ h k < ⊤ := by
  have h1 : (ENNReal.ofReal (S04.gap γ))⁻¹ < ⊤ := ENNReal.inv_lt_top.2 (ENNReal.ofReal_pos.2 (sub_pos.2 hγ))
  refine ENNReal.mul_lt_top h1 ?_
  unfold edgeLen
  split_ifs with H
  · exact H.choose_spec.2.1 k hk hkI
  · simp

end CriticalFK.P98
