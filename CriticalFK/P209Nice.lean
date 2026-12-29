import CriticalFK.P209SideOk
import CriticalFK.P209Keep
import CriticalFK.P209Index
import CriticalFK.P209PickEx
import CriticalFK.P205Palm
import CriticalFK.P208Traces

/-! P209: the almost sure facts about the walls of the auxiliary field, all in one place. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical

namespace CriticalFK.P209
open S10 P202

/-- The auxiliary law has no atoms. -/
theorem no_atom_aux (J₀ : AuxiliaryField) : ∀ᵐ J ∂auxiliaryLaw, J ≠ J₀ := by
  have := P206.auxiliary_standardBorel
  have : Nonempty PlaneField := ⟨0⟩
  obtain ⟨φ, hφ⟩ := P205.exists_unit
  obtain ⟨P, hP, hg, -⟩ := plane_regular 0
  rw [← phaseMixture_eq P hg]
  unfold phaseMixture
  refine ae_map_of measurable_addPhase' ?_
  let N : Set (PlaneField × ℝ) := {x | cis (x.1 φ + commonPeriod * x.2) = J₀.character φ}
  have hm : Measurable fun x : PlaneField × ℝ => cis (x.1 φ + commonPeriod * x.2) :=
    Lib.N27_1Fin.cis_cont.measurable.comp (((measurable_distOn_apply φ).comp measurable_fst).add
      (measurable_snd.const_mul _))
  have hN : MeasurableSet N := measurableSet_eq_fun hm measurable_const
  have h0 : (P.prod phaseLaw) N = 0 := by
    rw [Measure.measure_prod_null hN]
    refine ae_of_all _ fun h => ?_
    show phaseLaw (Prod.mk h ⁻¹' N) = 0
    have h1 : (Prod.mk h ⁻¹' N).Countable := by
      refine ((countable_cis (J₀.character φ)).preimage (f := fun u : ℝ => h φ + commonPeriod * u) ?_)
      intro a b hab
      exact mul_left_cancel₀ commonPeriod_pos.ne' (add_left_cancel hab)
    exact Measure.restrict_apply_eq_zero' measurableSet_Icc |>.2 ((h1.mono inter_subset_left).measure_zero _)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx he
  refine hx ?_
  show cis (x.1 φ + commonPeriod * x.2) = J₀.character φ
  have h2 : IsRealLift J₀ (LQGMetric.addConst x.1 (commonPeriod * x.2)) := he
  rw [character_lift h2 hφ, GFFInv.addConst_apply]
  congr 2
  exact ((congrArg (fun t => t * (commonPeriod * x.2)) hφ).trans (one_mul _)).symm

section
variable (hb : U6_1b) (hh : U6_1h) (p : Bool)
include hb hh

/-- From the coupling to the walls of the field. -/
theorem ae_walls {R : AuxiliaryField → Wall → Prop} (hR : ∀ J W V, SameWall W V → (R J W ↔ R J V))
    (h : ∀ᵐ x ∂cam p, R x.1.1 x.2) : ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → R J W := by
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let : Nonempty PalmSample := ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩
  let : SigmaFinite (wallCampbell (preliminaryLaw p)) := (hb p).1.2.2.2.2.2.1
  refine (P208.ae_loopIntensity_iff hb hh p (fun x => R x.1 x.2) hR).1 ?_
  rw [(hb p).2.2.2.1.2]
  exact Lib.N22_1.ae_map_pred_source_sigmaFinite (measurable_fst.fst.prodMk measurable_snd) h

omit hh in
/-- From the coupling to the field. -/
theorem ae_marg {R : AuxiliaryField → Prop} (h : ∀ᵐ y ∂preliminaryLaw p, R y.1) : ∀ᵐ J ∂auxiliaryLaw, R J := by
  have := P206.auxiliary_standardBorel
  have := P206.palm_standardBorel
  have := P206.wall_standardBorel
  have : IsProbabilityMeasure (preliminaryLaw p) := (hb p).1.1
  have : Nonempty WallSample := ⟨(reduceField commonPeriod 0, fun _ => none)⟩
  rw [← (hb p).1.2.1]
  exact ae_map_of measurable_fst h

/-- The parity system is not empty. -/
theorem ae_nonempty : ∀ᵐ J ∂auxiliaryLaw, ∃ P, Occurs (walls p J) P := by
  obtain ⟨rec, hrec, hre⟩ := (hb p).2.2.2.2.2
  have h1 := no_atom_aux (rec fun _ => none)
  rw [← (hb p).1.2.1] at h1
  refine ae_marg hb p ?_
  filter_upwards [hre, (hh p).1.2.1, ae_of_ae_map measurable_fst.aemeasurable h1] with y a b c
  have h2 : ∃ W, Occurs y.2 W := by
    by_contra hn
    refine c ?_
    rw [← a]
    congr 1
    funext n
    by_contra h3
    obtain ⟨W, hW⟩ := Option.ne_none_iff_exists'.1 h3
    exact hn ⟨W, n, hW⟩
  obtain ⟨W, hW⟩ := h2
  exact (b.1 W hW).imp fun _ h => h.1
end

/-- Carpets of the same system. -/
theorem sideCarpet_same {p : Bool} {S T : WallSystem} (hS : ValidSystem p S) (hT : ValidSystem p T)
    (h : SameSystem S T) {P Q : Wall} (hP : Occurs S P) (hQ : Occurs T Q) (hPQ : SameWall P Q) (t : Side) :
    sideCarpet S P t = sideCarpet T Q t := by
  rw [sideCarpet_eq hS hP, sideCarpet_eq hT hQ, same_side hPQ,
    keep_hol (R := univ) (K := ∅) hS hT hP hQ hPQ ⟨fun W hW _ => h.1 W hW, fun V hV _ => h.2 V hV⟩
      (fun _ _ _ => subset_univ _) (fun _ _ _ => subset_univ _) (empty_subset _)]

/-- **The almost sure facts.** -/
structure Nice (J : AuxiliaryField) : Prop where
  valid : ∀ p, ValidSystem p (walls p J)
  lift : ∀ p W, Occurs (walls p J) W → LiftAtWall J W (liftAtWall J W)
  noPole : ∀ p W, Occurs (walls p J) W → pole ∉ W.loop.trace
  carpet : ∀ p W, Occurs (walls p J) W → ∀ s, pt '' (lyr J W s).trace = sideCarpet (walls p J) W s \ {pole}
  noCross : ∀ W V, Occurs (walls false J) W → Occurs (walls true J) V → NoCrossing W V
  nonempty : ∀ p, ∃ P, Occurs (walls p J) P
  side : ∀ p W, Occurs (walls p J) W → ∀ s, SideOk J W s
  null : ∀ p W, Occurs (walls p J) W → ∀ s, volume ((lyr J W s).trace ∩ points (sideWindow W s)) = 0

theorem small_null {U : Window} {A : Set ℂ} (h : SmallCarpet U A) : volume (A ∩ points U) = 0 := by
  have hc : ∀ F : Finset (ℕ × ℕ), kb F ⊆ points U → volume (A ∩ kb F) = 0 := by
    intro F hF
    obtain ⟨C, d, hC, hd, N, hN⟩ := h (kb F) (isCompact_kb F) hF
    have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (C * Real.rpow 2 (-(n : ℝ) * d))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero, ← mul_zero C]
      refine (ENNReal.continuous_ofReal.tendsto _).comp (Tendsto.const_mul C ?_)
      have h1 : ∀ n : ℕ, Real.rpow 2 (-(n : ℝ) * d) = ((2 : ℝ) ^ (-d)) ^ n := fun n => by
        show (2 : ℝ) ^ (-(n : ℝ) * d) = _
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; congr 1; ring
      simp only [h1]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
    filter_upwards [eventually_ge_atTop N] with n hn
    refine le_trans (measure_mono fun z hz => ?_) (hN n hn)
    have h2 : dist z z < (2 : ℝ) ^ (-(n : ℤ)) := by rw [dist_self]; positivity
    exact ⟨z, hz, h2⟩
  have hU : A ∩ points U ⊆ ⋃ F : {F : Finset (ℕ × ℕ) // kb F ⊆ points U}, A ∩ kb F.1 := by
    rintro z ⟨hz, hzU⟩
    obtain ⟨F, h1, h2⟩ := exists_fb (isCompact_singleton (x := z)) U.isOpen (singleton_subset_iff.2 hzU)
    exact mem_iUnion.2 ⟨⟨F, h2⟩, hz, fb_sub_kb F (h1 rfl)⟩
  exact measure_mono_null hU (measure_iUnion_null fun F => hc F.1 F.2)

theorem sideOk_same {J : AuxiliaryField} {W V : Wall} (h : SameWall W V) {s : Side} (hW : SideOk J W s) : SideOk J V s := by
  have e1 : sideWindow V s = sideWindow W s := by unfold sideWindow; rw [P208.sameWall_side h]
  have e2 := P208.sameWall_datum h s
  have e3 := lyr_same J h s
  have e4 := P208.sameWall_liftAtWall h J
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1, ← e3, ← e2]; exact hW.label
  · rw [e1, ← e3, ← e4]; exact hW.read
  · rw [e1, ← e3]; exact hW.conn
  · rw [e1]; exact hW.tame
  · rw [e1, ← e4, ← e2]; exact hW.self

theorem ae_nice (ha : U6_1a) (hb : U6_1b) (hh : U6_1h) (hg : P6_1_geometry) : ∀ᵐ J ∂auxiliaryLaw, Nice J := by
  have h1 : ∀ᵐ J ∂auxiliaryLaw, ∀ p W, Occurs (walls p J) W → LiftAtWall J W (liftAtWall J W) :=
    ae_all_iff.2 fun p => P208.selected_liftAtWall_of hb hh p
  have h2 : ∀ᵐ J ∂auxiliaryLaw, ∀ p W, Occurs (walls p J) W → pole ∉ W.loop.trace :=
    ae_all_iff.2 fun p => ae_walls hb hh p (R := fun _ W => pole ∉ W.loop.trace)
      (fun J W V h => by rw [h.1]) (ae_no_pole ha hb p)
  have h3 : ∀ᵐ J ∂auxiliaryLaw, ∀ p W, Occurs (walls p J) W → ∀ s, SideOk J W s :=
    ae_all_iff.2 fun p => ae_walls hb hh p (R := fun J W => ∀ s, SideOk J W s)
      (fun J W V h => ⟨fun k s => sideOk_same h (k s), fun k s => sideOk_same (P208.sameWall_symm h) (k s)⟩)
      ((ae_sideOk ha hb p .left).and (ae_sideOk ha hb p .right) |>.mono fun x h s => by cases s; exacts [h.1, h.2])
  have h4 : ∀ᵐ J ∂auxiliaryLaw, ∀ p W, Occurs (walls p J) W → ∀ s, pole ∉ W.loop.trace →
      volume ((lyr J W s).trace ∩ points (sideWindow W s)) = 0 :=
    ae_all_iff.2 fun p => ae_walls hb hh p
      (R := fun J W => ∀ s, pole ∉ W.loop.trace → volume ((lyr J W s).trace ∩ points (sideWindow W s)) = 0)
      (fun J W V h => by
        have e1 : ∀ s, sideWindow V s = sideWindow W s := fun s => by unfold sideWindow; rw [P208.sameWall_side h]
        simp only [e1, lyr_same J h, h.1])
      (((ae_side_small ha hb p .left).and (ae_side_small ha hb p .right)).mono fun x h s hp => by
        cases s
        · exact small_null (h.1 hp)
        · exact small_null (h.2 hp))
  have h5 : ∀ᵐ J ∂auxiliaryLaw, ∀ p W, Occurs (walls p J) W → ∀ s,
      pt '' (lyr J W s).trace = sideCarpet (walls p J) W s \ {pole} := by
    refine ae_all_iff.2 fun p => ae_marg hb p ?_
    have h6 := (P208.ae_wallCampbell_iff _ _).1 (hb p).1.2.2.2.2.2.2.2.2.1
    have h7 : ∀ᵐ y ∂preliminaryLaw p, ValidSystem p (walls p y.1) :=
      ae_of_ae_map measurable_fst.aemeasurable (by rw [(hb p).1.2.1]; exact (hh p).1.2.2)
    filter_upwards [h6, h7, (hb p).1.2.2.1, (hh p).1.2.1] with y a b c d W hW s
    obtain ⟨V, hV, hs⟩ := d.2 W hW
    have h8 := a V hV s
    rw [lyr_eq y.1 y.2 V s, lyr_same y.1 hs] at h8
    rw [h8, sideCarpet_same c.1 b d hV hW hs s]
  filter_upwards [h1, h2, h3, h4, h5, hg, ae_all_iff.2 fun p => ae_nonempty hb hh p] with J a b c d e f g
  exact ⟨f.2.2, a, b, e, fun W V hW hV => (f.1 W V hW hV).1, g, c, fun p W hW s => d p W hW s (b p W hW)⟩

end CriticalFK.P209
