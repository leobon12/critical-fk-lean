import CriticalFK.P432CDef

/-! P432, part 19: the right side of `Q7_R` as an integral over three chains of surfaces. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (len bank chainLen chainBy D1 D3 afterBead beforeBead weldInt moveStart consBead sideLens upTo)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

variable {G : Set HField} {F : ℝ × Cn × Cn → ℝ≥0∞}

/-- The labels of the chains are positive. -/
theorem lab_pos (s : Side) (T : ℝ) : ∀ᵐ r ∂chainBy 2 1 s T, ∀ n, (r n).isSome → 0 ≤ lab r n := by
  have : SigmaFinite (S41.beadLaw 2 ((2 : ℝ) ^ 2 - 1)) := P291.sigma_three
  have h4 : ∀ᵐ r ∂S41.chainLaw 2 1, ∀ n q, r n = some q → 0 < q.1 := by
    unfold S41.chainLaw
    exact S08L.ae_poissonSeq (Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi))
  have hS : MeasurableSet {r : RawChain HField | ∀ n, (r n).isSome → 0 ≤ lab r n} := by
    have e : {r : RawChain HField | ∀ n, (r n).isSome → 0 ≤ lab r n} = ⋂ n, ({r | (r n).isSome}ᶜ ∪ {r | 0 ≤ lab r n}) := by
      ext r
      simp only [mem_setOf_eq, mem_iInter, mem_union, mem_compl_iff]
      exact forall_congr' fun n => imp_iff_not_or
    rw [e]
    exact MeasurableSet.iInter fun n => (S04C2E.measurableSet_isSome n).compl.union (measurableSet_le measurable_const (S04C2E.measurable_lab n))
  unfold chainBy
  refine Measure.ae_smul_measure ?_ _
  refine (ae_map_iff (P291.measurable_scaled s T).aemeasurable hS).2 ((withDensity_absolutelyContinuous _ _).ae_le (h4.mono fun r hr n hn => ?_))
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.1 (show ((upTo 1 r) n).map (fun q => (q.1, IGBlueprint.shift q.2 _)) = some p from hp)
  have h1 : r n = some q := by
    unfold upTo at hq
    split_ifs at hq
    exact hq
  have h2 : lab (S41.setChainLen 2 s T (upTo 1 r)) n = q.1 := by unfold lab; rw [hp, ← e]; rfl
  rw [h2]; exact (hr n q h1).le

/-- The integral over the marks on one bead. -/
theorem rhs_bead (hG : Ok3 G) (hF : Measurable F) {h : HField} (hh : h ∈ G) :
    ∫⁻ T in Ioi 0, ∫⁻ t in Ioo 0 (rl .right h), (∫⁻ r, (∫⁻ r', F (t, plainBeads 2 (consBead (moveStart 2 .right t h) r), plainBeads 2 r')
      ∂chainBy 2 1 .left (rl .right h - t + T)) ∂chainBy 2 1 .right T) = ∫⁻ r, ∫⁻ r', Fv hG F h (plainBeads 2 r) (plainBeads 2 r') ∂D1 ∂D1 := by
  set R := rl .right h with hR
  let K : ℝ × ℝ × Cn → ℝ≥0∞ := fun q => P291.mass .left (fun y => F (q.2.1, jn (moveStart 2 .right q.2.1 h, q.2.2), y)) q.1
  have mK : Measurable K := by
    have m1 : Measurable fun q : (ℝ × Cn) × Cn => F (q.1.1, jn (moveStart 2 .right q.1.1 h, q.1.2), q.2) :=
      hF.comp (measurable_fst.fst.prodMk ((measurable_jn.comp ((mst measurable_const measurable_fst.fst).prodMk measurable_fst.snd)).prodMk measurable_snd))
    exact measurable_mass₂ (Y := ℝ × Cn) .left (H := fun q => F (q.1.1, jn (moveStart 2 .right q.1.1 h, q.1.2), q.2)) m1
  have e1 : ∀ T ∈ Ioi (0 : ℝ), ∀ t ∈ Ioo 0 R, ∫⁻ r, (∫⁻ r', F (t, plainBeads 2 (consBead (moveStart 2 .right t h) r), plainBeads 2 r')
      ∂chainBy 2 1 .left (R - t + T)) ∂chainBy 2 1 .right T = P291.mass .right (fun x => K (R - t + T, t, x)) T := fun T hT t ht => by
    refine lintegral_congr_ae ?_
    filter_upwards [lab_pos .right T, gd_by hG .right hT] with r k1 k2
    show _ = K (R - t + T, t, plainBeads 2 r)
    show _ = ∫⁻ r', F (t, jn (moveStart 2 .right t h, plainBeads 2 r), plainBeads 2 r') ∂chainBy 2 1 .left (R - t + T)
    rw [jn_eq _ (k2.1.cod hG.toOk), cons_bead _ k1]
  have m2 : Measurable fun q : (ℝ × ℝ) × Cn => K (R - q.1.2 + q.1.1, q.1.2, q.2) :=
    mK.comp (((measurable_const.sub measurable_fst.snd).add measurable_fst.fst).prodMk (measurable_fst.snd.prodMk measurable_snd))
  have m3 : Measurable fun q : ℝ × ℝ => P291.mass .right (fun x => K (R - q.2 + q.1, q.2, x)) q.1 :=
    Measurable.comp (g := fun q : ℝ × (ℝ × ℝ) => P291.mass .right (fun x => K (R - q.2.2 + q.2.1, q.2.2, x)) q.1) (f := fun q : ℝ × ℝ => (q.1, q))
      (measurable_mass₂ (Y := ℝ × ℝ) .right (H := fun q => K (R - q.1.2 + q.1.1, q.1.2, q.2)) m2) (measurable_fst.prodMk measurable_id)
  rw [setLIntegral_congr_fun measurableSet_Ioi fun T hT => setLIntegral_congr_fun measurableSet_Ioo fun t ht => e1 T hT t ht]
  rw [lintegral_lintegral_swap m3.aemeasurable]
  have m4 : Measurable fun q : ℝ × RawChain HField => K (R - q.1 + tl hG .right (plainBeads 2 q.2), q.1, plainBeads 2 q.2) := by
    have a1 : Measurable fun q : ℝ × RawChain HField => plainBeads 2 q.2 := (measurable_plainBeads 2).comp measurable_snd
    exact mK.comp (((measurable_const.sub measurable_fst).add ((measurable_tl hG .right).comp a1)).prodMk (measurable_fst.prodMk a1))
  have e2 : ∀ t : ℝ, ∫⁻ T in Ioi 0, P291.mass .right (fun x => K (R - t + T, t, x)) T =
      ∫⁻ r, K (R - t + tl hG .right (plainBeads 2 r), t, plainBeads 2 r) ∂D1 := fun t =>
    disint_len hG .right (H := fun q => K (R - t + q.1, t, q.2)) (mK.comp ((measurable_const.add measurable_fst).prodMk (measurable_const.prodMk measurable_snd)))
  simp only [e2]
  rw [lintegral_lintegral_swap m4.aemeasurable]
  refine lintegral_congr fun r => ?_
  set x := plainBeads 2 r with hx
  have hc : 0 ≤ tl hG .right x := ENNReal.toReal_nonneg
  let c := tl hG .right x
  have e3 : ∫⁻ t in Ioo 0 R, K (R - t + c, t, x) = ∫⁻ t in Ioo 0 R, (fun S => K (S, R + c - S, x)) (R - t + c) := by
    refine lintegral_congr fun t => ?_
    show _ = K (R - t + c, R + c - (R - t + c), x)
    rw [show R + c - (R - t + c) = t by ring]
  refine e3.trans ((flip_int (c := c) hc fun S => K (S, R + c - S, x)).trans ?_)
  let H : ℝ × Cn → ℝ≥0∞ := fun q => if 0 < R + c - q.1 ∧ R + c - q.1 < R then F (R + c - q.1, jn (moveStart 2 .right (R + c - q.1) h, x), q.2) else 0
  have mH : Measurable H := by
    have a1 : Measurable fun q : ℝ × Cn => R + c - q.1 := measurable_const.sub measurable_fst
    exact mite (mand (measurableSet_lt measurable_const a1) (measurableSet_lt a1 measurable_const))
      (hF.comp (a1.prodMk ((measurable_jn.comp ((mst measurable_const a1).prodMk measurable_const)).prodMk measurable_snd)))
  refine Eq.trans (setLIntegral_congr_fun measurableSet_Ioi fun S _ => ?_) ((disint_len hG .left mH).trans (lintegral_congr fun r' => ?_))
  · by_cases k : 0 < R + c - S ∧ R + c - S < R
    · simp only [H, k, and_self, if_true]; rfl
    · refine (ite_eq_right k).trans ?_
      refine ((lintegral_congr fun r' => ?_).trans lintegral_zero).symm
      exact ite_eq_right k
  · have e4 : tt hG h x (plainBeads 2 r') = R + c - tl hG .left (plainBeads 2 r') := rfl
    unfold Fv
    rw [e4]
    simp only [H, hh, true_and]
    rfl

/-- **The right side of `Q7_R`.** -/
theorem rhs_side (hG : Ok3 G) (hF : Measurable F) :
    ∫⁻ h, (∫⁻ T in Ioi 0, ∫⁻ t in Ioo 0 (sideLens 2 h).2, (∫⁻ r, (∫⁻ r', F (t, plainBeads 2 (consBead (moveStart 2 .right t h) r), plainBeads 2 r')
      ∂chainBy 2 1 .left ((sideLens 2 h).2 - t + T)) ∂chainBy 2 1 .right T)) ∂D3 =
    ∫⁻ h, ∫⁻ r, ∫⁻ r', Fv hG F h (plainBeads 2 r) (plainBeads 2 r') ∂D1 ∂D1 ∂D3 :=
  lintegral_congr_ae (hG.three.mono fun _ hh => rhs_bead hG hF hh)

end CriticalFK.P432
