import CriticalFK.P475Laws

/-! P475: **a branch with the law of a critical cut of random size**: the kernel of the remaining disk at fixed times and at stopping jumps, and the
law of the length path. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S07 (freshMarked branchPath cutReadout CriticalBranch MatchedJumps CornerRegular CornerPath IsJump sideJump FullMarkedLaw MarkedPastLaw
  branchJumpPayload branchJumpKernel uniformSplitLaw)
open S44 (levelLaw critLaw signedSample cutLaw)

theorem Pst.vis {τ : E → ℝ≥0} {past : MeasurableSpace E} (H : Pst τ past) {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y] {f : E → Y}
    (hf : Measurable[past] f) : Vis f :=
  @Vis.mk _ _ f (fun _ hB => H.le _ (hf hB)) fun _ _ _ h => H.choice hf h

theorem meas_survive {τ : E → ℝ≥0} (hτ : Measurable τ) : MeasurableSet {e : E | Survives e (τ e)} :=
  measurableSet_lt hτ.coe_nnreal_ennreal P114.measurable_lifetime

theorem meas_ne {τ : E → ℝ≥0 × Bool} (hτ : Measurable τ) : MeasurableSet {e : E | sideValue (jump e.lengths (τ e).1) (τ e).2 ≠ 0} :=
  (P104.measurable_sideJump P114.measurable_lengths hτ) (measurableSet_singleton (0 : ℝ)).compl

/-- The condition on the selection. -/
def selSet (τ : E → ℝ≥0) {n : ℕ} (pick : E → Fin n → ℝ≥0 × Bool) (A : Set E) : Set E :=
  {e | e ∈ A → Survives e (τ e) ∧ ∀ i, 0 < (pick e i).1 ∧ (pick e i).1 ≤ τ e ∧ sideValue (jump e.lengths (pick e i).1) (pick e i).2 ≠ 0}

theorem visS_sel {τ : E → ℝ≥0} (hτ : Vis τ) {n : ℕ} {pick : E → Fin n → ℝ≥0 × Bool} (hp : Vis pick) {A : Set E} (hA : VisS A) :
    VisS (selSet τ pick A) := by
  refine ⟨?_, fun e e' h1 h2 => ?_⟩
  · have e : selSet τ pick A = Aᶜ ∪ ({e : E | Survives e (τ e)} ∩ ⋂ i, ({e : E | 0 < (pick e i).1} ∩ ({e : E | (pick e i).1 ≤ τ e} ∩
        {e : E | sideValue (jump e.lengths (pick e i).1) (pick e i).2 ≠ 0}))) := by
      ext e
      simp only [selSet, mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, mem_iInter]
      tauto
    rw [e]
    refine hA.meas.compl.union ((meas_survive hτ.meas).inter (.iInter fun i => ?_))
    have m := (measurable_pi_apply i).comp hp.meas
    exact (measurableSet_lt measurable_const m.fst).inter ((measurableSet_le m.fst hτ.meas).inter (meas_ne m))
  · unfold selSet Survives
    rw [mem_ofPred_eq, mem_ofPred_eq, hA.iff e e' h1 h2, hτ.eq e e' h1 h2, hp.eq e e' h1 h2, h1, h2]

/-- The time is a jump time. -/
def jmpSet (τ : E → ℝ≥0) : Set E := {e | Survives e (τ e) → ∃ a, IsJump (ePath e) (τ e, a)}

theorem visS_jmp {τ : E → ℝ≥0} (hτ : Vis τ) : VisS (jmpSet τ) := by
  refine ⟨?_, fun e e' h1 h2 => ?_⟩
  · have e : jmpSet τ = {e : E | Survives e (τ e)}ᶜ ∪ ({e : E | 0 < τ e} ∩ ({e : E | Survives e (τ e)} ∩
        ({e : E | sideValue (jump e.lengths (τ e)) (S07.toBool S07.Side.left) ≠ 0} ∪ {e : E | sideValue (jump e.lengths (τ e)) (S07.toBool S07.Side.right) ≠ 0}))) := by
      ext e
      have h : (∃ a, IsJump (ePath e) (τ e, a)) ↔ 0 < τ e ∧ Survives e (τ e) ∧
          (sideValue (jump e.lengths (τ e)) (S07.toBool S07.Side.left) ≠ 0 ∨ sideValue (jump e.lengths (τ e)) (S07.toBool S07.Side.right) ≠ 0) := by
        constructor
        · rintro ⟨a, a1, a2, a3⟩
          rw [side_jump] at a3
          refine ⟨a1, a2, ?_⟩
          cases a
          · exact .inl a3
          · exact .inr a3
        · rintro ⟨a1, a2, a3 | a3⟩
          · exact ⟨S07.Side.left, a1, a2, by rw [side_jump]; exact a3⟩
          · exact ⟨S07.Side.right, a1, a2, by rw [side_jump]; exact a3⟩
      simp only [jmpSet, mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, h]
      tauto
    rw [e]
    exact (meas_survive hτ.meas).compl.union ((measurableSet_lt measurable_const hτ.meas).inter ((meas_survive hτ.meas).inter
      ((meas_ne (hτ.meas.prodMk measurable_const)).union (meas_ne (hτ.meas.prodMk measurable_const)))))
  · unfold jmpSet Survives ePath
    rw [mem_ofPred_eq, mem_ofPred_eq, hτ.eq e e' h1 h2, h1, h2]

/-- For matched cuts a selected jump is a jump of the path. -/
theorem jmp_iff {b : CriticalBranch} (hM : MatchedJumps b) (τ : E → ℝ≥0) :
    b.exploration ∈ jmpSet τ ↔ (Survives b.exploration (τ b.exploration) → SelectedJump b.exploration (τ b.exploration)) := by
  refine imp_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨a, ha⟩
    obtain ⟨n, ⟨c, h1, h2, -⟩, -⟩ := hM.2 _ ha
    exact ⟨n, c, h1, h2⟩
  · rintro ⟨n, c, h1, h2⟩
    obtain ⟨a, -, h3, -⟩ := hM.1 n c h1
    exact ⟨a, by rw [← h2]; exact h3⟩

variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {X : Ω → CriticalBranch}

/-- **From critical cuts to random size**, for one time. -/
theorem Nd.factor (I : Inp) (hc : S44.Q17_clock) (hL : LengthReadoutTwo) (hρ : ∀ᵐ l ∂ρ, 0 < l) (h : Nd ρ ν X) {τ : E → ℝ≥0}
    {past : MeasurableSpace E} (H : Pst τ past)
    (hf : ∀ᵐ q ∂ρ.prod un, MarkedFactorizationOn 2 (cutLaw (sp q)) (fun p => (cutReadout 2 p).exploration) τ past) :
    MarkedFactorizationOn 2 ν (fun ω => (X ω).exploration) τ past := by
  intro n pick mp hi F mF hF F1 G mG hG G1 A mA hA
  have vA := H.visS mA
  have vp : Vis pick := H.vis mp
  have vτ : Vis τ := @Vis.mk _ _ τ H.meas fun e e' _ h => H.time e e' h
  have N1 := nice_post hL H vA vp mG hG G1 mF hF F1
  have N2 : Nice (Gp 0) (A.indicator fun e => (∫⁻ d, F d ∂J 2 (e.lengths.val (τ e))) * ∏ i, jumpKernel 2 e (pick e i) (G i)) := by
    refine nice_vis hL (vA.ind ?_) (ind_le fun e => (mul_le_mul' (J_le F1 _) (ker_le e G1)).trans (by rw [one_mul]))
    have v1 := vis_J vτ mF
    have v2 := vis_ker vp mG
    exact @Vis.mk _ _ _ (v1.meas.mul v2.meas) fun e e' h1 h2 => by rw [v1.eq e e' h1 h2, v2.eq e e' h1 h2]
  have a1 : ∫⁻ ω in (fun ω => (X ω).exploration) ⁻¹' A, postValue (X ω).exploration (τ (X ω).exploration) F *
      ∏ i, jumpPayload (X ω).exploration (pick (X ω).exploration i) (G i) ∂ν = _ := vA.int (h.path I hρ)
        fun e => postValue e (τ e) F * ∏ i, jumpPayload e (pick e i) (G i)
  have a2 : ∫⁻ ω in (fun ω => (X ω).exploration) ⁻¹' A, (∫⁻ d, F d ∂J 2 ((X ω).exploration.lengths.val (τ (X ω).exploration))) *
      ∏ i, jumpKernel 2 (X ω).exploration (pick (X ω).exploration i) (G i) ∂ν = _ := vA.int (h.path I hρ)
        fun e => (∫⁻ d, F d ∂J 2 (e.lengths.val (τ e))) * ∏ i, jumpKernel 2 e (pick e i) (G i)
  rw [a1, a2, h.int I hρ N1 fun κ _ hκ => near_gp I hc hL hρ hκ 0 H hf, h.int I hρ N2 fun κ _ hκ => near_gp0 I hc hL hρ hκ 0]
  refine lintegral_congr_ae ?_
  filter_upwards [mix_ae hρ, hf, h.down I hc hL hρ (visS_sel vτ vp vA) hA] with q hq h1 h2
  have b1 : ∫⁻ p in (fun p => (cutReadout 2 p).exploration) ⁻¹' A, postValue (cutReadout 2 p).exploration (τ (cutReadout 2 p).exploration) F *
      ∏ i, jumpPayload (cutReadout 2 p).exploration (pick (cutReadout 2 p).exploration i) (G i) ∂cutLaw (sp q) = _ := vA.int (cut_path I hq)
        fun e => postValue e (τ e) F * ∏ i, jumpPayload e (pick e i) (G i)
  have b2 : ∫⁻ p in (fun p => (cutReadout 2 p).exploration) ⁻¹' A,
      (∫⁻ d, F d ∂J 2 ((cutReadout 2 p).exploration.lengths.val (τ (cutReadout 2 p).exploration))) *
      ∏ i, jumpKernel 2 (cutReadout 2 p).exploration (pick (cutReadout 2 p).exploration i) (G i) ∂cutLaw (sp q) = _ := vA.int (cut_path I hq)
        fun e => (∫⁻ d, F d ∂J 2 (e.lengths.val (τ e))) * ∏ i, jumpKernel 2 e (pick e i) (G i)
  rw [← b1, ← b2]
  exact h1 n pick mp hi F mF hF F1 G mG hG G1 A mA h2

/-- **The kernels of the remaining disk.** -/
theorem Nd.past (I : Inp) (hc : S44.Q17_clock) (hL : LengthReadoutTwo) (hρ : ∀ᵐ l ∂ρ, 0 < l) (h : Nd ρ ν X) : MarkedPastLaw ν X := by
  refine ⟨fun t => h.factor I hc hL hρ (pst_const t) ((mix_ae hρ).mono fun q hq => (I.cut q.1 q.2 hq.1 hq.2.1 hq.2.2).2.1.2.2.2.2.1 t),
    fun τ hτ hj => ?_⟩
  have H := pst_stop hτ
  have vτ : Vis τ := ⟨H.meas, fun e e' _ h => H.time e e' h⟩
  have h1 : ∀ᵐ ω ∂ν, (X ω).exploration ∈ jmpSet τ := by filter_upwards [hj, h.reg] with ω a b using (jmp_iff b.1 τ).2 a
  refine h.factor I hc hL hρ H ?_
  filter_upwards [mix_ae hρ, h.down I hc hL hρ (visS_jmp vτ) h1] with q hq h2
  refine (I.cut q.1 q.2 hq.1 hq.2.1 hq.2.2).2.1.2.2.2.2.2 τ hτ ?_
  filter_upwards [h2, clock_at hc (quad_sp hq)] with p a b using (jmp_iff b.2 τ).1 a

theorem meas_corner : Measurable S07.cornerLaw := P165.measurable_cornerLaw P149.L5_1_of

/-- **The law of the length path.** -/
theorem Nd.path_law (I : Inp) (hc : S44.Q17_clock) (hL : LengthReadoutTwo) (hρ : ∀ᵐ l ∂ρ, 0 < l) (h : Nd ρ ν X) :
    ν.map (fun ω => branchPath (X ω)) = ρ.bind uniformSplitLaw := by
  ext B mB
  have hB := visS_path mB
  have N : Nice (Gp 0) ((ePath ⁻¹' B).indicator fun _ => (1 : ℝ≥0∞)) :=
    nice_vis hL (hB.ind ⟨measurable_const, fun _ _ _ _ => rfl⟩) fun e => ind_le (fun _ => le_rfl) e
  have e := h.int I hρ N fun κ _ hκ => near_gp0 I hc hL hρ hκ 0
  have v : ∀ {Ω' : Type} [MeasurableSpace Ω'] {ν' : Measure Ω'} {X' : Ω' → CriticalBranch}, AEMeasurable (fun ω => branchPath (X' ω)) ν' →
      ∫⁻ ω, (ePath ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) (X' ω).exploration ∂ν' = ν'.map (fun ω => branchPath (X' ω)) B := by
    intro Ω' _ ν' X' m
    rw [← hB.int m, setLIntegral_one, Measure.map_apply_of_aemeasurable m mB]; rfl
  rw [← v (h.path I hρ), e, Measure.bind_apply mB (P156.measurable_uniform P149.L5_1_of).aemeasurable]
  refine (lintegral_prod _ (mix_inner hρ (N.ae I.map (mkd_marks (ae_OK_bind hρ))))).trans (lintegral_congr_ae (hρ.mono fun l hl => ?_))
  show ∫⁻ u, ∫⁻ p, _ ∂cutLaw (sp (l, u)) ∂un = uniformSplitLaw l B
  have m0 : Measurable fun u : ℝ => S07.cornerLaw (l * u, l * (1 - u)) := meas_corner.comp (by fun_prop)
  unfold uniformSplitLaw
  rw [Measure.bind_apply mB m0.aemeasurable]
  refine lintegral_congr_ae (un_ae.mono fun u hu => ?_)
  have hq : 0 < (l, u).1 ∧ 0 < (l, u).2 ∧ (l, u).2 < 1 := ⟨hl, hu.1, hu.2⟩
  refine (v (cut_path I hq)).trans ?_
  exact congrArg (fun m : Measure CornerPath => m B) (I.cut l u hl hu.1 hu.2).2.1.2.1

end CriticalFK.P475
