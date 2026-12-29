import CriticalFK.P286Unit
import CriticalFK.P286Inst
import CriticalFK.P287Integral
import MoT.S13S1D

/-! P286, 17: scaling. The common length of the sectors, integrated over the label, has the density `T^(a-1)`, `a = rate γ 2`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Sk15 MoT.S15A4
open CriticalFK.S41 (NearBelow chainWeight beadWeight beadLaw chainLaw disksLaw trunkLaw rate)
open MoT.POIA (nexp nexp_le_one measurable_nexp)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {γ : ℝ} {G : Set Curve} {c : ℝ≥0∞}

/-! ## The scaled chain -/

/-- Labels times `l`, fields plus `b`. -/
def scD (l b : ℝ) (p : ℝ × Dec hWin 1) : ℝ × Dec hWin 1 := (l * p.1, IGBlueprint.shift p.2.1 b, p.2.2)
def scR (l b : ℝ) (r : RawChain (Dec hWin 1)) : RawChain (Dec hWin 1) := fun n => (r n).map (scD l b)

/-- A list of the pieces of the scaled chain. -/
def scL (b : ℝ) (e : CutData) : CutData := ⟨e.idx, e.piece, e.out.map fun h => IGBlueprint.shift h b⟩

theorem scR_some {l b : ℝ} {r : RawChain (Dec hWin 1)} {i : ℕ} : (scR l b r i).isSome ↔ (r i).isSome := by simp [scR]
theorem lab_scR (l b : ℝ) (r : RawChain (Dec hWin 1)) (i : ℕ) : lab (scR l b r) i = l * lab r i := by
  simp only [lab, scR]; cases r i <;> simp [scD]
theorem scL_some {b : ℝ} {e : CutData} {m : ℕ} : ((scL b e).out m).isSome ↔ (e.out m).isSome := by simp [scL, RawChain.map]
theorem lab_scL (b : ℝ) (e : CutData) (m : ℕ) : lab (scL b e).out m = lab e.out m := by
  simp only [lab, scL, RawChain.map]; cases e.out m <;> rfl

theorem conf_piece {s : Side} {c : Fin 1 → Curve} {p : Piece} (h : IsPiece half (walls (sideOf s) c) p) : Conf (localCoord p.F) hWin hWin :=
  MoT.S13S1.conf_piece h

theorem scL_of {l b : ℝ} (hl : 0 < l) {r : RawChain (Dec hWin 1)} {e : CutData} {s : Side} (he : e.Of γ half (walls (sideOf s)) r) :
    (scL b e).Of γ half (walls (sideOf s)) (scR l b r) := by
  obtain ⟨h1, h2, h3, h4⟩ := he
  refine ⟨fun m l' g hg => ?_, fun m m' hm hm' => h2 m m' (scL_some.1 hm) (scL_some.1 hm'), fun i t h c hi p hp => ?_, fun m m' hm hm' => ?_⟩
  · obtain ⟨⟨l₀, g₀⟩, hg₀, hq⟩ := Option.map_eq_some_iff.1 hg
    cases hq
    obtain ⟨t, h, c, a, hp, rfl⟩ := h1 m _ g₀ hg₀
    refine ⟨l * t, IGBlueprint.shift h b, c, ?_, hp, ?_⟩
    · show (r (e.idx m)).map _ = _
      rw [a]; rfl
    · exact (MoT.S11C1.chg_shift (conf_piece hp) h b).symm
  · obtain ⟨⟨t₀, h₀, c₀⟩, hi₀, hq⟩ := Option.map_eq_some_iff.1 hi
    cases hq
    obtain ⟨m, hm, hmi, hU⟩ := h3 i t₀ h₀ _ hi₀ p hp
    exact ⟨m, scL_some.2 hm, hmi, hU⟩
  · rw [lab_scL, lab_scL, h4 m m' (scL_some.1 hm) (scL_some.1 hm'), lab_scR, lab_scR]
    exact or_congr (mul_lt_mul_iff_right₀ hl).symm Iff.rfl

theorem dom_scR {l b : ℝ} (hl : 0 < l) {r : RawChain (Dec hWin 1)} : Dom G (scR l b r) ↔ Dom G r := by
  unfold Dom S13C0.Labelled
  refine and_congr (forall_congr' fun i => forall_congr' fun j => ?_) (forall_congr' fun j => ⟨fun h t h' c e => ?_, fun h t h' c e => ?_⟩)
  · rw [scR_some, scR_some, lab_scR, lab_scR, mul_right_inj' hl.ne']
  · exact h (l * t) (IGBlueprint.shift h' b) c (by show (r j).map _ = _; rw [e]; rfl)
  · obtain ⟨⟨t₀, h₀, c₀⟩, e₀, hq⟩ := Option.map_eq_some_iff.1 e
    cases hq
    exact h t₀ h₀ _ e₀

theorem ell_default : ell c γ (default : DD γ) = 0 := by
  show ∑' n, entry _ (fun _ => none) n = 0
  simp [entry]

/-- **The common length scales.** -/
theorem ell_scR {k : ℝ} {ws : Side → ℝ} (hG : ∀ c ∈ G, S12G.ChordGeom k ws c) {l b : ℝ} (hl : 0 < l) (r : RawChain (Dec hWin 1)) :
    ell c γ (SS γ G (scR l b r)) = ENNReal.ofReal (Real.exp (γ / 2 * b)) * ell c γ (SS γ G r) := by
  by_cases hr : Dom G r
  · obtain ⟨d, hd⟩ := hr.cut (γ := γ) hG
    have hr' : Dom G (scR l b r) := (dom_scR hl).2 hr
    rw [hr.eq hG hd, hr'.eq hG (d := fun s => scL b (d s)) fun s => scL_of hl (hd s)]
    show rawTot _ _ = _ * rawTot _ _
    unfold rawTot
    rw [← ENNReal.tsum_mul_left]
    refine tsum_congr fun m => ?_
    simp only [entry, RR, scL, RawChain.map]
    cases (d .left).out m with
    | none => simp
    | some p => exact fl_shift c γ .right p.2 b
  · rw [show SS γ G r = default from ite_eq_right hr, show SS γ G (scR l b r) = default from ite_eq_right fun h => hr ((dom_scR hl).1 h),
      ell_default, mul_zero]

theorem upTo_scR {l b : ℝ} (hl : 0 < l) (u : ℝ) (r : RawChain (Dec hWin 1)) : Sk04.upTo (l * u) (scR l b r) = scR l b (Sk04.upTo u r) := by
  funext n
  show ((r n).map (scD l b)).bind _ = ((r n).bind _).map (scD l b)
  cases r n with
  | none => rfl
  | some p =>
    show (if l * p.1 ≤ l * u then some (scD l b p) else none) = Option.map (scD l b) (if p.1 ≤ u then some p else none)
    by_cases h : p.1 ≤ u
    · rw [ite_eq_left h, ite_eq_left (mul_le_mul_of_nonneg_left h hl.le)]; rfl
    · rw [ite_eq_right h, ite_eq_right fun h' => h (le_of_mul_le_mul_left h' hl)]; rfl

/-! ## The law -/

theorem beadLaw_shift (h : NearBelow γ) (b : ℝ) :
    (beadLaw γ 2).map (fun g => IGBlueprint.shift g b) = ENNReal.ofReal (Real.exp (wedgeDrift γ 2 * b)) • beadLaw γ 2 := by
  have hc := drift_two (near h).1
  have h1 := (MoT.S04C1.beadSymm (near h).1 hc).2.2.1 b
  have p := (ENNReal.ofReal_pos.2 hc).ne'
  rw [bead_meas hc, Measure.map_smul _ (MoT.S04L4.measurable_shift b).aemeasurable, smul_comm] at h1
  have h2 := congrArg (fun μ : Measure HField => (ENNReal.ofReal (wedgeDrift γ 2))⁻¹ • μ) h1
  rw [smul_smul, smul_smul, ENNReal.inv_mul_cancel p ENNReal.ofReal_ne_top, one_smul, one_smul] at h2
  exact h2

theorem meas_scD (l b : ℝ) : Measurable (scD l b) :=
  (measurable_fst.const_mul l).prodMk (((MoT.S04L4.measurable_shift b).comp measurable_snd.fst).prodMk measurable_snd.snd)

/-- The intensity does not change. -/
theorem inten_sc (h : NearBelow γ) (b : ℝ) : ((volume.restrict (Ioi (0 : ℝ))).prod (nuD γ)).map (scD (Real.exp (wedgeDrift γ 2 * b)) b) =
    (volume.restrict (Ioi (0 : ℝ))).prod (nuD γ) := by
  have := P281.sigma_bead (drift_two (near h).1)
  have := trunk_prob h
  have : IsProbabilityMeasure (oneCurve (trunkLaw γ)) := MoT.S12N.prob_one
  have := sigma_nu h
  have hp := Real.exp_pos (wedgeDrift γ 2 * b)
  have e0 : scD (Real.exp (wedgeDrift γ 2 * b)) b =
      Prod.map (fun x => Real.exp (wedgeDrift γ 2 * b) * x) (Prod.map (fun g : HField => IGBlueprint.shift g b) (id : (Fin 1 → Curve) → _)) := rfl
  have m1 : Measurable fun x : ℝ => Real.exp (wedgeDrift γ 2 * b) * x := measurable_const_mul _
  have m2 : Measurable fun g : HField => IGBlueprint.shift g b := MoT.S04L4.measurable_shift b
  have e1 : (nuD γ).map (Prod.map (fun g : HField => IGBlueprint.shift g b) (id : (Fin 1 → Curve) → _)) =
      ENNReal.ofReal (Real.exp (wedgeDrift γ 2 * b)) • nuD γ := by
    unfold nuD
    rw [← Measure.map_prod_map _ _ m2 measurable_id, beadLaw_shift h, Measure.map_id, Measure.prod_smul_left]
  rw [e0, ← Measure.map_prod_map _ _ m1 (m2.prodMap measurable_id), e1, S04C2B.map_mul_vol hp, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, ← ENNReal.ofReal_mul (inv_pos.2 hp).le, inv_mul_cancel₀ hp.ne', ENNReal.ofReal_one, one_smul]

theorem scale_disks (h : NearBelow γ) (b : ℝ) {Q : RawChain (Dec hWin 1) → ℝ≥0∞} (hQ : Measurable Q) (hi : Inv Q) :
    ∫⁻ r, Q (scR (Real.exp (wedgeDrift γ 2 * b)) b r) ∂disksLaw γ = ∫⁻ r, Q r ∂disksLaw γ := by
  have := sigma_nu h
  have := std_dec
  have hφ := meas_scD (Real.exp (wedgeDrift γ 2 * b)) b
  have mr : Measurable (scR (Real.exp (wedgeDrift γ 2 * b)) b) :=
    measurable_pi_iff.2 fun n => (measurable_option_map hφ).comp (measurable_pi_apply n)
  have hi' : Inv fun r => Q (scR (Real.exp (wedgeDrift γ 2 * b)) b r) := fun r s hs => hi _ _ (by
    have e : ∀ t : RawChain (Dec hWin 1), scR (Real.exp (wedgeDrift γ 2 * b)) b t =
        fun n => (t n).bind fun p => some (scD (Real.exp (wedgeDrift γ 2 * b)) b p) := fun t => by
      funext n; unfold scR; cases t n <;> rfl
    rw [e, e]; exact same_bind _ hs)
  have mQ : Measurable fun r => Q (scR (Real.exp (wedgeDrift γ 2 * b)) b r) := hQ.comp mr
  rw [lint_disks h mQ hi', lint_disks h hQ hi]
  have hm := image_law _ _ hφ (inten_sc h b) hQ hi
  set μ := (volume.restrict (Ioi (0 : ℝ))).prod (nuD γ)
  have e1 := lintegral_map (μ := poissonSeq μ) (f := fun x : ℝ≥0∞ => x) measurable_id (hQ.comp mr)
  have e2 := lintegral_map (μ := poissonSeq μ) (f := fun x : ℝ≥0∞ => x) measurable_id hQ
  exact e1.symm.trans ((congrArg (fun μ : Measure ℝ≥0∞ => ∫⁻ x, x ∂μ) hm).trans e2)

/-- The integral of a function of the common length over the label. -/
def II (c : ℝ≥0∞) (γ : ℝ) (G : Set Curve) (g : ℝ≥0∞ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ u in Ioi 0, ∫⁻ r, g (ell c γ (SS γ G (Sk04.upTo u r))) ∂disksLaw γ

theorem II_scale (h : NearBelow γ) (hGm : MeasurableSet G) {k : ℝ} {ws : Side → ℝ} (hG : ∀ c ∈ G, S12G.ChordGeom k ws c) {g : ℝ≥0∞ → ℝ≥0∞}
    (hg : Measurable g) (b : ℝ) :
    II c γ G (fun y => g (ENNReal.ofReal (Real.exp (γ / 2 * b)) * y)) = ENNReal.ofReal (Real.exp (wedgeDrift γ 2 * b))⁻¹ * II c γ G g := by
  set l := Real.exp (wedgeDrift γ 2 * b) with hld
  have hl : 0 < l := Real.exp_pos _
  have mS := meas_SS (γ := γ) hGm hG
  have pP : IsProbabilityMeasure (disksLaw γ) := by
    have := trunk_prob h
    have : IsProbabilityMeasure (oneCurve (trunkLaw γ)) := MoT.S12N.prob_one
    unfold disksLaw
    exact (Measure.isProbabilityMeasure_map_iff S15O1.measurable_attach.aemeasurable).2 inferInstance
  have m2 : Measurable fun q : ℝ × RawChain (Dec hWin 1) => g (ell c γ (SS γ G (Sk04.upTo q.1 q.2))) :=
    hg.comp ((meas_ell c γ).comp (mS.comp meas_upTo₂))
  have m1 : Measurable fun u : ℝ => ∫⁻ r, g (ell c γ (SS γ G (Sk04.upTo u r))) ∂disksLaw γ := m2.lintegral_prod_right'
  have e1 : ∀ u, ∫⁻ r, g (ENNReal.ofReal (Real.exp (γ / 2 * b)) * ell c γ (SS γ G (Sk04.upTo u r))) ∂disksLaw γ =
      ∫⁻ r, g (ell c γ (SS γ G (Sk04.upTo (l * u) r))) ∂disksLaw γ := fun u => by
    have h2 := scale_disks h b (Q := fun r => g (ell c γ (SS γ G (Sk04.upTo (l * u) r)))) (m2.comp (measurable_const.prodMk measurable_id))
      (fun r s hs => congrArg (fun x => g (ell c γ x)) (inv_upTo (inv_SS hG) (l * u) r s hs))
    rw [← h2]
    refine lintegral_congr fun r => ?_
    rw [← hld, upTo_scR hl, ell_scR hG hl]
  unfold II
  simp only [e1]
  have h3 := lintegral_map (μ := volume.restrict (Ioi (0 : ℝ))) m1 (measurable_const_mul l)
  rw [S04C2B.map_mul_vol hl, lintegral_smul_measure] at h3
  exact h3.symm

end CriticalFK.P286
