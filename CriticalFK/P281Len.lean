import CriticalFK.P281Sym
import CriticalFK.P91Field
import MoT.S04C1F
import MoT.S04C3B
import MoT.S13XA

/-! P281, part B: `Q3_reflect`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal

namespace CriticalFK.P281
open S41

variable {γ : ℝ}

/-! ### The rule for constants -/

theorem lenM_shift (γ : ℝ) (h : HField) (a : ℝ) :
    lenM γ (IGBlueprint.shift h a) = ENNReal.ofReal (Real.exp (γ / 2 * a)) • lenM γ h := by
  unfold lenM S04.halfLength S04.boundaryInitial
  rw [smul_comm]
  congr 1
  split_ifs with h2
  · subst h2; rw [P99.critical_shift]; norm_num
  · exact P99.below_shift γ h a

theorem len_shift (γ : ℝ) (s : Side) (h : HField) (a : ℝ) :
    len γ s (IGBlueprint.shift h a) = ENNReal.ofReal (Real.exp (γ / 2 * a)) * len γ s h := by
  unfold len; rw [lenM_shift]; rfl

/-! ### The mirror: a rule for every field -/

theorem below_mirror (γ : ℝ) (h : HField) :
    S04.boundaryBelow γ {0}ᶜ (mirrorField h) = (S04.boundaryBelow γ {0}ᶜ h).map (MeasurableEquiv.neg ℝ) := by
  have e : ∀ g : HField, edgeLen γ {0}ᶜ g = qLen γ g := fun g => Anc.edgeLen_half _ _ _
  unfold S04.boundaryBelow mirrorField
  rw [e, e, S04C1.len_flip, Measure.map_smul _ (MeasurableEquiv.neg ℝ).measurable.aemeasurable]

theorem limit_mirror {h : HField} {μ : Measure ℝ} (H : S04.BoundarySequenceLimit {0}ᶜ P99.par h μ) :
    S04.BoundarySequenceLimit {0}ᶜ P99.par (mirrorField h) (μ.map (MeasurableEquiv.neg ℝ)) := by
  unfold S04.BoundarySequenceLimit
  simp only [below_mirror]
  exact S04C1.vague_neg H

theorem mirror_mirror (h : HField) : mirrorField (mirrorField h) = h := S13X.flip_flip h

theorem critical_mirror (h : HField) :
    S04.boundaryCritical hWin {0}ᶜ (mirrorField h) = (S04.boundaryCritical hWin {0}ᶜ h).map (MeasurableEquiv.neg ℝ) := by
  by_cases H : ∃ μ, S04.BoundarySequenceLimit {0}ᶜ (fun n => S01.nearParameter (S04.boundarySubsequence n)) h μ
  · obtain ⟨μ, hμ⟩ := H
    rw [P99.critical_eq hμ, P99.critical_eq (limit_mirror hμ)]
  · have H' : ¬∃ μ, S04.BoundarySequenceLimit {0}ᶜ (fun n => S01.nearParameter (S04.boundarySubsequence n)) (mirrorField h) μ := by
      rintro ⟨μ, hμ⟩
      have := limit_mirror hμ
      rw [mirror_mirror] at this
      exact H ⟨_, this⟩
    unfold S04.boundaryCritical
    rw [dite_eq_right H, dite_eq_right H', Measure.map_zero]

theorem lenM_mirror (γ : ℝ) (h : HField) : lenM γ (mirrorField h) = (lenM γ h).map (MeasurableEquiv.neg ℝ) := by
  unfold lenM S04.halfLength S04.boundaryInitial
  rw [Measure.map_smul _ (MeasurableEquiv.neg ℝ).measurable.aemeasurable]
  congr 1
  split_ifs with h2
  · exact critical_mirror h
  · exact below_mirror γ h

theorem ray_neg (s : Side) : (MeasurableEquiv.neg ℝ) ⁻¹' s.ray = s.opp.ray := by
  ext x
  cases s <;> simp [Side.ray, Side.opp, Side.sign]

theorem len_mirror (γ : ℝ) (s : Side) (h : HField) : len γ s (mirrorField h) = len γ s.opp h := by
  unfold len; rw [lenM_mirror, MeasurableEquiv.map_apply, ray_neg]

/-! ### The turn: almost every shape -/

/-- The law of the shape is in the class of Section 3 up to both rays. -/
theorem shape_edge (γ W : ℝ) : LocGFFEdge hWin {0}ᶜ (noise.map (beadShape γ W)) := by
  set c := wedgeDrift γ W
  have hae : ∀ᵐ ω ∂noise, Continuous (hat 2 c ω.1) :=
    noise_good.mono fun ω hω => (SRO3.hat_good zero_le_two c hω).1
  have e : beadShape γ W =ᵐ[noise] fun ω => ω.2 + regular hWin fun z => hat 2 c ω.1 (Real.log ‖z‖) - Q γ * Real.log ‖z‖ := by
    refine Eventually.of_forall fun ω => ?_
    show radField γ (fun x => 0 + hat 2 c ω.1 x) ω.2 = _
    simp only [zero_add]; rfl
  rw [Measure.map_congr e]
  refine S03S2.locGFFEdge_add (P := noise) (h := Prod.snd) isOpen_compl_singleton measurable_snd.aemeasurable (fun z => ?_) ?_ ?_
  · exact ((measurable_hat 2 c).comp (measurable_fst.prodMk measurable_const)).sub_const _
  · filter_upwards [hae] with ω hω
    have hl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin ∪ onLine ({0}ᶜ : Set ℝ)) :=
      ContinuousOn.log continuous_norm.continuousOn fun z hz => norm_ne_zero_iff.2 (S03S2.half_edge hz)
    exact (hω.comp_continuousOn hl).sub (continuousOn_const.mul hl)
  · have : noise.map Prod.snd = gaussField hWin latH := P91.stripNoise_lat
    rw [this]; exact S03S2.edge_latH

instance shape_prob (γ W : ℝ) : IsProbabilityMeasure (noise.map (beadShape γ W)) :=
  (Measure.isProbabilityMeasure_map_iff (aem_shape γ W)).2 (show IsProbabilityMeasure S04.stripNoiseLaw from inferInstance)

theorem mem_ray {s : Side} {x : ℝ} : x ∈ s.ray ↔ 0 < s.sign * x := Iff.rfl

theorem inv_ray (s : Side) {x : ℝ} (hx : x ∈ s.ray) : -1 / x ∈ s.opp.ray := by
  cases s
  · have h : 0 < -1 * x := hx
    show 0 < 1 * (-1 / x)
    rw [one_mul]; exact div_pos_of_neg_of_neg (by norm_num) (by linarith)
  · have h : 0 < 1 * x := hx
    show 0 < -1 * (-1 / x)
    rw [show -1 * (-1 / x) = 1 / x by ring]; exact div_pos one_pos (by linarith)

theorem opp_opp (s : Side) : s.opp.opp = s := by cases s <;> rfl

theorem turn_image (s : Side) : (fun x : ℝ => (0 * x + (-1)) / (1 * x + 0)) '' s.ray = s.opp.ray := by
  ext y
  simp only [mem_image, zero_mul, zero_add, one_mul, add_zero]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact inv_ray s hx
  · intro hy
    refine ⟨-1 / y, by have := inv_ray s.opp hy; rwa [opp_opp] at this, ?_⟩
    have h0 : y ≠ 0 := by rintro rfl; simp [mem_ray] at hy
    field_simp

theorem len_turn (hu : S04.U4_2_local_chaos) (hγ : Near γ) (W : ℝ) :
    ∀ᵐ h ∂noise.map (beadShape γ W), ∀ s, len γ s (turnField γ h) = len γ s.opp h := by
  have hL := shape_edge γ W
  have h := P88.mob_packet (near_sub hγ) (P87.U4_3_critical_covariance_of hu) (P := noise.map (beadShape γ W)) inferInstance
    (a := 0) (b := -1) (c := 1) (d := 0) (by norm_num) (I := {0}ᶜ) isOpen_compl_singleton
    (fun x hx => ⟨hx, by simpa using hx, by norm_num⟩) hL (by
      have e : (chg γ hWin (P88.mob 0 (-1) 1 0) : HField → HField) = turnField γ := by
        funext k; unfold turnField; rw [turn_mob]
      rw [e, shapeLaw_refl (refl_turn γ) W]; exact hL)
  filter_upwards [h] with k hk s
  have h2 := hk s.ray (by intro x hx h0; subst h0; simp [Side.ray] at hx) (measurableSet_lt measurable_const (measurable_const.mul measurable_id))
  rw [turn_image] at h2
  unfold turnField
  rw [turn_mob]
  exact h2

/-! ### The statement -/

theorem measurable_lenM (γ : ℝ) : Measurable (lenM γ) := by
  by_cases h : γ = 2
  · subst h; exact P99.measurable_halfLength_two
  · exact P91.measurable_halfLength h

theorem measurableSet_ray (s : Side) : MeasurableSet s.ray := measurableSet_lt measurable_const (measurable_const.mul measurable_id)

theorem measurable_len (γ : ℝ) (s : Side) : Measurable (len γ s) :=
  (Measure.measurable_coe (measurableSet_ray s)).comp (measurable_lenM γ)

theorem bead_eq_shift (γ W : ℝ) {ω : Noise} (hω : S06O2.GoodTwo ω.1) (m : ℝ) :
    beadOf γ (wedgeDrift γ W) 2 (ω, m) = IGBlueprint.shift (beadShape γ W ω) m := by
  have := S04C3.bead_shift (γ := γ) zero_le_two (c := wedgeDrift γ W) (p := ω) hω 0 m
  rw [zero_add] at this; exact this.symm

/-- A property which does not see constants passes from the shape to the bead. -/
theorem beadLaw_shape (γ W : ℝ) {p : HField → Prop} (mp : MeasurableSet {h | p h}) (hp : ∀ h a, p h → p (IGBlueprint.shift h a))
    (h : ∀ᵐ h ∂noise.map (beadShape γ W), p h) : ∀ᵐ h ∂beadLaw γ W, p h := by
  unfold beadLaw
  rw [ae_map_iff (aemeasurable_beadOf γ W) mp]
  have h1 := ae_of_ae_map (aem_shape γ W) h
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h1.and noise_good)] with q hq
  have e := bead_eq_shift γ W hq.2 q.2
  rw [show q = (q.1, q.2) from rfl, e]
  exact hp _ _ hq.1

theorem Q3_reflect_of (hu : CriticalFK.S04.U4_2_local_chaos) : CriticalFK.S41.Q3_reflect := by
  intro W _ γ hγ R hR
  have H := refl_of hR
  refine ⟨H.meas.aemeasurable, ?_, fun F hF => ?_⟩
  · rcases hR with rfl | rfl
    · refine beadLaw_shape γ _ ?_ (fun h a hh s => ?_) (len_turn hu hγ _)
      · rw [Set.ofPred_forall]
        exact MeasurableSet.iInter fun s => measurableSet_eq_fun ((measurable_len γ s).comp (meas_turn γ)) (measurable_len γ s.opp)
      rw [turn_shift, len_shift, len_shift, hh]
    · exact Eventually.of_forall fun h s => len_mirror γ s h
  · have mF : Measurable fun h => F (Bead.of γ h) := hF.comp (Bead.measurable_of γ)
    conv_rhs => rw [← beadLaw_refl H (W γ)]
    rw [lintegral_map mF H.meas]

end CriticalFK.P281
