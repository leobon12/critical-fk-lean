import CriticalFK.P475Shift
import CriticalFK.P475Fresh
import CriticalFK.P231Tests
import CriticalFK.P156Readout
import CriticalFK.P229Unit
import CriticalFK.P465Fibre

/-! P475, part 9: **invariant null sets pass to the children.** For a law `ρ` of positive lengths there is a law `ρ'` of positive lengths
(all lengths of children together) such that an invariant test which vanishes for the critical disks with length law `ρ'` vanishes
at all children of a critical disk with length law `ρ` and a uniform target. From `S44.P5_3`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S04 (DiskAut autMap boundaryLabel diskState)
open S07 (freshMarked cutReadout jumpEnumeration jumpSize branchPath branchJumpKernel branchJumpPayload CornerPath MatchedJumps FullMarkedLaw
  CriticalBranch IsJump jumpComponent)
open S44 (levelLaw critLaw signedSample)
open P231 (mv)

/-! ## The free field in another chart of the disk -/

theorem mv_mv (θ : DiskAut) (J : Fld dWin) : mv θ (mv (P88.autI θ) J) = J := by
  have h1 := P88.conf_aut θ
  have h2 := P88.conf_aut (P88.autI θ)
  show pullAdd dWin (autMap θ) (fun _ => 0) (pullAdd dWin (autMap (P88.autI θ)) (fun _ => 0) J) = J
  rw [IGBlueprint.Lib.N4_6FieldCompose.pullAdd_comp h2.1 h2.2 h2.3 continuousOn_const h1.1 h1.2 h1.3 continuousOn_const]
  have e : EqOn (autMap (P88.autI θ) ∘ autMap θ) (fun z => z) (points dWin) := fun z hz => by
    have hz' : ‖z‖ < 1 := by rw [P131.points_dWin] at hz; exact mem_ball_zero_iff.1 hz
    have := P88.autMap_autI (P88.autI θ) hz'.le
    rwa [P88.autI_autI] at this
  rw [IGBlueprint.Lib.PullAddCongr.pullAdd_congr e]
  have h := IGBlueprint.Lib.N76_1Fin.pullAdd_id (b := fun _ => 0) (fun _ => rfl) J
  simp only [add_zero]
  exact h

theorem mv_law (θ : DiskAut) (b : ℝ) : (levelLaw b).map (mv θ) = levelLaw b := by
  have h1 := P88.conf_aut θ
  have hb : SupercriticalConformalCovariance.IsConformalBijection (autMap θ) (points dWin) (points dWin) := by
    refine ⟨h1.1, h1.3, h1.2, fun z hz => ?_⟩
    have hz' : ‖z‖ < 1 := by rw [P131.points_dWin] at hz; exact mem_ball_zero_iff.1 hz
    exact ⟨_, (P88.conf_aut (P88.autI θ)).3 hz, P88.autMap_autI θ hz'.le⟩
  have h := IGBlueprint.Lib.N9_5Fin.pull_law (U := dWin) (V := dWin) (f := autMap θ) (m := fun _ => b) (g := fun _ => 0)
    (P201.adm P465.bd) (P201.adm P465.bd) hb continuousOn_const continuousOn_const
  simpa using h

theorem measurable_mv (θ : DiskAut) : Measurable (mv θ) := IGBlueprint.Lib.N25_6.measurable_pullAdd_window (P88.conf_aut θ).1 (P88.conf_aut θ).2 (P88.conf_aut θ).3 continuousOn_const

/-! ## The test at the children, by the length of the child -/

section
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → CriticalBranch}

theorem ae_child_len (hm : AEMeasurable X μ) (hF : FullMarkedLaw μ X) (hj : ∀ᵐ ω ∂μ, MatchedJumps (X ω)) {F : S05.D → ℝ≥0∞}
    (hf : Measurable F) (hi : RootInvariant 2 F) (h1 : ∀ d, F d ≤ 1) :
    ∀ᵐ ω ∂μ, ∀ n c, (X ω).exploration.offspring n = some c → 0 < c.perimeter ∧ (∫⁻ d, F d ∂S05.K 2 c.perimeter = 0 → F c.disk = 0) := by
  set g : ℝ → ℝ≥0∞ := fun l => ∫⁻ d, F d ∂S05.K 2 l with hg
  have mg : Measurable g := (Measure.measurable_lintegral hf).comp meas_K
  have key : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ j, jumpEnumeration (branchPath (X ω)) k = some j → g (jumpSize (branchPath (X ω)) k) = 0 →
      branchJumpPayload (X ω) j F = 0 := by
    intro k
    have hE := P142.isJumpEnumeration
    let pick : CornerPath → Fin 1 → ℝ≥0 × S07.Side := fun v _ => (jumpEnumeration v k).getD (0, S07.Side.left)
    let A : Set CornerPath := {v | (jumpEnumeration v k).isSome} ∩ {v | g (jumpSize v k) = 0}
    have hk : Measurable fun v => jumpEnumeration v k := (measurable_pi_apply k).comp hE.1
    have hc : Measurable fun o : Option (ℝ≥0 × S07.Side) => ((if o.isSome then 1 else 0 : ℕ), o.getD (0, .left)) := comap_measurable _
    have hpick : Measurable pick := Measurable.of_eval fun _ => (hc.comp hk).snd
    have hA : MeasurableSet A := by
      refine MeasurableSet.inter ?_ ((mg.comp (P156.measurable_jumpSize k)) (measurableSet_singleton 0))
      have : {v : CornerPath | (jumpEnumeration v k).isSome} = (fun v => (if (jumpEnumeration v k).isSome then 1 else 0 : ℕ)) ⁻¹' {1} := by
        ext v; simp only [mem_ofPred_eq]; cases h : jumpEnumeration v k <;> simp [h]
      rw [this]; exact (hc.comp hk).fst (measurableSet_singleton 1)
    have h := hF 1 pick hpick (fun v => Function.injective_of_subsingleton _) (fun _ => F)
      (fun _ => hf) (fun _ => hi) (fun _ => h1) A hA
      (fun v hv i => by
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hv.1
        refine ((hE.2 v).1 _).2 ⟨k, ?_⟩
        change _ = some ((jumpEnumeration v k).getD _)
        rw [hj]; rfl)
    simp only [Finset.univ_unique, Finset.prod_singleton] at h
    have hzero : ∀ ω, ω ∈ (fun ω => branchPath (X ω)) ⁻¹' A → branchJumpKernel (X ω) (pick (branchPath (X ω)) default) F = 0 := by
      intro p hp
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hp.1
      have e : pick (branchPath (X p)) default = j := by
        change (jumpEnumeration _ k).getD _ = j
        rw [hj]; rfl
      rw [e]
      have := hp.2
      change g (jumpSize _ k) = 0 at this
      unfold jumpSize at this
      rw [hj] at this
      exact this
    have hbp : AEMeasurable (fun ω => branchPath (X ω)) μ := S07.measurable_branchPath.comp_aemeasurable hm
    have hpre : NullMeasurableSet ((fun ω => branchPath (X ω)) ⁻¹' A) μ := hbp.nullMeasurable hA
    rw [lintegral_congr_ae ((ae_restrict_iff'₀ hpre).2 (ae_of_all _ hzero)), lintegral_zero] at h
    have hpay : AEMeasurable (fun ω => branchJumpPayload (X ω) (pick (branchPath (X ω)) default) F) μ := by
      have hq0 : Measurable fun e : S05.E => pick (e.lifetime, e.lengths) default :=
        (measurable_pi_apply default).comp
          (hpick.comp (P231.measurable_parts.snd.snd.fst.prodMk P231.measurable_parts.snd.fst))
      have hq : Measurable fun e : S05.E => ((pick (e.lifetime, e.lengths) default).1, S07.toBool (pick (e.lifetime, e.lengths) default).2) :=
        hq0.fst.prodMk ((measurable_from_top (f := S07.toBool)).comp hq0.snd)
      exact ((P104.measurable_payload hq hf).comp P231.measurable_explore).comp_aemeasurable hm
    have h2 := (lintegral_eq_zero_iff' hpay.restrict).1 h
    rw [Filter.EventuallyEq, ae_restrict_iff'₀ hpre] at h2
    filter_upwards [h2] with p hp j hj hz
    have e : pick (branchPath (X p)) default = j := by
      change (jumpEnumeration _ k).getD _ = j
      rw [hj]; rfl
    have := hp ⟨show (jumpEnumeration _ k).isSome by rw [hj]; rfl, hz⟩
    rw [e] at this; exact this
  filter_upwards [ae_all_iff.2 key, hj] with p hp hmj n c hc
  obtain ⟨a, h1, h2, h3, -⟩ := hmj.1 n c hc
  refine ⟨by rw [h3]; exact abs_pos.2 h2.2.2, fun hz0 => ?_⟩
  obtain ⟨k, hk⟩ := ((P142.isJumpEnumeration.2 _).1 _).1 h2
  have hz := hp k _ hk (by
    have e : jumpSize (branchPath (X p)) k = c.perimeter := by unfold jumpSize; rw [hk, h3]
    rw [e]; exact hz0)
  have hcut : jumpComponent (X p) c.time a = some c := by
    obtain ⟨m, _, hu⟩ := hmj.2 _ h2
    have hex : ∃ n c', (X p).exploration.offspring n = some c' ∧ c'.time = c.time ∧ c'.side = S07.toBool a := ⟨n, c, hc, rfl, h1.symm⟩
    rw [jumpComponent, dite_eq_left hex]
    have e1 : Nat.find hex = m := hu _ (Nat.find_spec hex)
    have e2 : n = m := hu _ ⟨c, hc, rfl, h1.symm⟩
    rw [e1, ← e2, hc]
  have hcut' : S05.cutAt (X p).exploration c.time (S07.toBool a) = some c := hcut
  simpa [branchJumpPayload, S05.jumpPayload, hcut'] using hz
end

end CriticalFK.P475
