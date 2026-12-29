import CriticalFK.P281Chain

/-! P281, part D: proof of `Q3_reflect_chain`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal

namespace CriticalFK.P281
open S41

variable {γ : ℝ}

theorem measurable_mapR {R : HField → HField} (hR : Measurable R) : Measurable fun r : RawChain HField => r.map R :=
  measurable_pi_iff.2 fun n => (measurable_option_map (measurable_fst.prodMk (hR.comp measurable_snd))).comp (measurable_pi_apply n)

theorem measurable_rev : Measurable revChain :=
  measurable_pi_iff.2 fun n => (measurable_option_map (f := fun p : ℝ × HField => (-p.1, p.2))
    (measurable_fst.neg.prodMk measurable_snd)).comp (measurable_pi_apply n)

/-! ### The mirror: an equality for every list -/

theorem mirror_upLen (γ : ℝ) (s : Side) (r : RawChain HField) :
    upLen γ s.opp (fun n => (r n).map fun p => (p.1, mirrorField p.2)) = upLen γ s r := by
  unfold upLen
  refine tsum_congr fun n => ?_
  beta_reduce
  cases r n with
  | none => rfl
  | some p => simp only [Option.map_some, Option.elim_some, len_mirror, opp_opp]

theorem mirror_chain (γ : ℝ) (s : Side) (T : ℝ) (r : RawChain HField) : (setChainLen γ s T (upTo 1 r)).map mirrorField =
    setChainLen γ s.opp T (upTo 1 fun n => (r n).map fun p => (p.1, mirrorField p.2)) := by
  rw [setChain_up, setChain_up, mirror_upLen]
  funext n
  unfold RawChain.map cutE
  beta_reduce
  cases r n with
  | none => rfl
  | some p => by_cases h : p.1 ≤ 1 <;> simp [h, mirror_shift]

/-! ### The turn -/

/-- The reversal of the labels in `(0,1)`. -/
def flp (u : ℝ) : ℝ := if 0 < u ∧ u < 1 then 1 - u else u

theorem measurable_flp : Measurable flp :=
  Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter (measurableSet_lt measurable_id measurable_const))
    (measurable_const.sub measurable_id) measurable_id

theorem flp_law : (volume.restrict (Ioi (0 : ℝ))).map flp = volume.restrict (Ioi 0) := by
  have h1 : Ioi (0 : ℝ) = Ioo 0 1 ∪ Ici 1 := (Ioo_union_Ici_eq_Ioi one_pos).symm
  have hd : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) := Set.disjoint_left.2 fun x hx hy => not_le.2 hx.2 hy
  rw [h1, Measure.restrict_union hd measurableSet_Ici, Measure.map_add _ _ measurable_flp]
  congr 1
  · have e : (volume.restrict (Ioo (0 : ℝ) 1)).map flp = (volume.restrict (Ioo (0 : ℝ) 1)).map fun u => 1 - u :=
      Measure.map_congr ((ae_restrict_mem measurableSet_Ioo).mono fun u hu => ite_eq_left hu)
    have h2 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) 1).restrict_preimage (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
    have h3 : (fun u : ℝ => 1 - u) ⁻¹' Ioo 0 1 = Ioo 0 1 := by
      ext u; simp only [mem_preimage, mem_Ioo]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith
    rw [h3] at h2
    rw [e]; exact h2.map_eq
  · have e : (volume.restrict (Ici (1 : ℝ))).map flp = (volume.restrict (Ici (1 : ℝ))).map id :=
      Measure.map_congr ((ae_restrict_mem measurableSet_Ici).mono fun u hu => ite_eq_right fun h => not_lt.2 (mem_Ici.1 hu) h.2)
    rw [e, Measure.map_id]

/-- What holds for all entries of almost every chain. -/
def Ok (γ : ℝ) (p : ℝ × HField) : Prop := 0 < p.1 ∧ p.1 ≠ 1 ∧ ∀ s, len γ s (turnField γ p.2) = len γ s.opp p.2

theorem flp_le {u : ℝ} (h0 : 0 < u) : flp u ≤ 1 ↔ u ≤ 1 := by
  unfold flp
  split_ifs with h
  · exact ⟨fun _ => h.2.le, fun _ => by linarith⟩
  · exact Iff.rfl

theorem turn_upLen {r : RawChain HField} (hr : ∀ n p, r n = some p → Ok γ p) (s : Side) :
    upLen γ s.opp (fun n => (r n).map fun p => (flp p.1, turnField γ p.2)) = upLen γ s r := by
  unfold upLen
  refine tsum_congr fun n => ?_
  beta_reduce
  cases h : r n with
  | none => rfl
  | some p =>
    obtain ⟨h0, h1, h2⟩ := hr n p h
    simp only [Option.map_some, Option.elim_some, h2, opp_opp, flp_le h0]

theorem turn_chain {r : RawChain HField} (hr : ∀ n p, r n = some p → Ok γ p) (s : Side) (T : ℝ) :
    plainBeads γ (revChain ((setChainLen γ s T (upTo 1 r)).map (turnField γ))) =
      plainBeads γ (setChainLen γ s.opp T (upTo 1 fun n => (r n).map fun p => (flp p.1, turnField γ p.2))) := by
  rw [setChain_up, setChain_up, turn_upLen hr]
  set a := amt γ T (upLen γ s r)
  refine Quotient.sound (S13X.sameChain_map _ ?_)
  set L : RawChain HField := revChain (RawChain.map (turnField γ) fun n => (r n).elim none (cutE a)) with hL
  set M : RawChain HField := fun n => ((r n).map fun p => (flp p.1, turnField γ p.2)).elim none (cutE a) with hM
  have key : ∀ n, (L n = none ∧ M n = none) ∨ ∃ p : ℝ × HField, p.1 < 1 ∧
      L n = some (-p.1, p.2) ∧ M n = some (1 - p.1, p.2) := fun n => by
    simp only [hL, hM, revChain, RawChain.map]
    cases h : r n with
    | none => left; simp
    | some p =>
      obtain ⟨h0, h1, h2⟩ := hr n p h
      by_cases h3 : p.1 ≤ 1
      · have h4 : p.1 < 1 := lt_of_le_of_ne h3 h1
        have h5 : flp p.1 = 1 - p.1 := ite_eq_left ⟨h0, h4⟩
        right
        refine ⟨(p.1, turnField γ (IGBlueprint.shift p.2 a)), h4, ?_, ?_⟩
        · simp [cutE, h3]
        · simp [cutE, h5, h0.le, turn_shift]
      · left
        have h5 : ¬ flp p.1 ≤ 1 := fun h => h3 ((flp_le h0).1 h)
        simp [cutE, h3, h5]
  have hi : ∀ n, (L n).isSome ↔ (M n).isSome := fun n => by
    rcases key n with ⟨h1, h2⟩ | ⟨p, _, h1, h2⟩ <;> simp [h1, h2]
  have hv : ∀ n (h : (L n).isSome) (h' : (M n).isSome), ((L n).get h).2 = ((M n).get h').2 ∧
      ((M n).get h').1 = 1 + ((L n).get h).1 := fun n h h' => by
    rcases key n with ⟨h1, h2⟩ | ⟨p, _, h1, h2⟩
    · rw [h1] at h; simp at h
    · simp only [h1, h2, Option.get_some]; exact ⟨trivial, by ring⟩
  refine ⟨Equiv.subtypeEquivRight hi, fun n => (hv n.1 n.2 ((hi _).1 n.2)).1, fun n m => ?_⟩
  have e1 := (hv n.1 n.2 ((hi _).1 n.2)).2
  have e2 := (hv m.1 m.2 ((hi _).1 m.2)).2
  show _ ↔ ((M n.1).get _).1 < ((M m.1).get _).1
  rw [e1, e2]; exact (add_lt_add_iff_left 1).symm

theorem ae_ok (hu : S04.U4_2_local_chaos) (hγ : Near γ) (hs : ∀ W, 0 < wedgeDrift γ W → SigmaFinite (beadLaw γ W)) :
    ∀ᵐ r ∂chainLaw γ (chainWeight γ), ∀ n p, r n = some p → Ok γ p := by
  have := hs _ (drift_pos hγ)
  refine S08L.ae_poissonSeq ?_
  have h1 : ∀ᵐ u ∂volume.restrict (Ioi (0 : ℝ)), 0 < u ∧ u ≠ 1 :=
    (ae_restrict_mem measurableSet_Ioi).and (ae_restrict_of_ae (Measure.ae_ne volume 1))
  have h2 : ∀ᵐ h ∂beadLaw γ (γ ^ 2 - chainWeight γ), ∀ s, len γ s (turnField γ h) = len γ s.opp h := by
    have := (Q3_reflect_of hu beadWeight (Or.inr rfl) γ hγ _ (Or.inl rfl)).2.1
    rwa [show beadWeight γ = γ ^ 2 - chainWeight γ by unfold beadWeight chainWeight; ring] at this
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1, Measure.quasiMeasurePreserving_snd.ae h2] with p hp hp'
  exact ⟨hp.1, hp.2, hp'⟩

theorem Q3_reflect_chain_of (hu : CriticalFK.S04.U4_2_local_chaos) : CriticalFK.S41.Q3_reflect_chain := by
  intro γ hγ s T _ F hF w
  have hd := drift_pos hγ
  have := sigma_bead hd
  have mP := hF.comp (measurable_plainBeads γ)
  have hQ := measurable_Qs (γ := γ) (b := rate γ (γ ^ 2 - w)) (T := T) s.opp hF
  have hs := Qs_same (γ := γ) (b := rate γ (γ ^ 2 - w)) (T := T) s.opp F
  have hR : ∫⁻ r, F (plainBeads γ r) ∂chainBy γ w s.opp T = ENNReal.ofReal (rate γ (γ ^ 2 - w) * T ^ (rate γ (γ ^ 2 - w) - 1)) *
      ∫⁻ r, Qs γ (rate γ (γ ^ 2 - w)) T s.opp F r ∂chainLaw γ w := lintegral_chainBy γ w s.opp T mP
  constructor
  · have mΦ : Measurable fun p : ℝ × HField => (p.1, mirrorField p.2) := measurable_fst.prodMk (meas_mirror.comp measurable_snd)
    have hμ : ((volume.restrict (Ioi (0 : ℝ))).prod (beadLaw γ (γ ^ 2 - w))).map (fun p => (p.1, mirrorField p.2)) =
        (volume.restrict (Ioi (0 : ℝ))).prod (beadLaw γ (γ ^ 2 - w)) := by
      have := Measure.map_prod_map (volume.restrict (Ioi (0 : ℝ))) (beadLaw γ (γ ^ 2 - w)) measurable_id meas_mirror
      rw [Measure.map_id, beadLaw_refl (refl_mirror γ)] at this
      exact this.symm
    rw [hR, ← transfer hd mΦ hμ hQ hs]
    refine (lintegral_chainBy γ w s T (mP.comp (measurable_mapR meas_mirror))).trans ?_
    congr 1
    refine lintegral_congr fun r => ?_
    show _ * F (plainBeads γ ((setChainLen γ s T (upTo 1 r)).map mirrorField)) = _
    unfold Qs
    rw [← mirror_chain, mirror_upLen]
  · have mΦ : Measurable fun p : ℝ × HField => (flp p.1, turnField γ p.2) :=
      (measurable_flp.comp measurable_fst).prodMk ((meas_turn γ).comp measurable_snd)
    have hμ : ((volume.restrict (Ioi (0 : ℝ))).prod (beadLaw γ (γ ^ 2 - w))).map (fun p => (flp p.1, turnField γ p.2)) =
        (volume.restrict (Ioi (0 : ℝ))).prod (beadLaw γ (γ ^ 2 - w)) := by
      have := Measure.map_prod_map (volume.restrict (Ioi (0 : ℝ))) (beadLaw γ (γ ^ 2 - w)) measurable_flp (meas_turn γ)
      rw [flp_law, beadLaw_refl (refl_turn γ)] at this
      exact this.symm
    rw [hR, ← transfer hd mΦ hμ hQ hs]
    refine (lintegral_chainBy γ w s T (mP.comp (measurable_rev.comp (measurable_mapR (meas_turn γ))))).trans ?_
    congr 1
    refine lintegral_congr_ae ((ae_ok hu hγ fun W => sigma_bead).mono fun r hr => ?_)
    show _ * F (plainBeads γ (revChain _)) = _
    unfold Qs
    beta_reduce
    rw [turn_chain hr, turn_upLen hr]

end CriticalFK.P281
