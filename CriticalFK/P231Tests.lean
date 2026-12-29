import CriticalFK.S07StatementsMain
import CriticalFK.P104Test
import CriticalFK.P104Meas
import CriticalFK.P142Enumeration

/-! P231: a bounded root-invariant test which vanishes almost surely for the critical disks
vanishes at every cut disk; a mark-invariant one at the remaining disk at a fixed time.
(The argument for the cut disks is that of `P228.ae_child`, for any sample space and test.) -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P231
open S07

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → CriticalBranch}

theorem measurable_explore : Measurable fun b : CriticalBranch => b.exploration :=
  (comap_measurable (fun b : CriticalBranch => (b.parent, b.exploration))).snd

theorem measurable_parts : Measurable fun e : S05.E => (e.geometry, e.lengths, e.lifetime, e.remaining,
    e.offspring) := comap_measurable _

theorem ae_child_test (hm : AEMeasurable X μ) (hF : FullMarkedLaw μ X)
    (hj : ∀ᵐ ω ∂μ, MatchedJumps (X ω)) {F : S05.D → ℝ≥0∞} (hf : Measurable F)
    (hi : S05.RootInvariant 2 F) (h1 : ∀ d, F d ≤ 1) (h0 : ∀ l : ℝ, 0 < l → ∫⁻ d, F d ∂S05.K 2 l = 0) :
    ∀ᵐ ω ∂μ, ∀ n c, (X ω).exploration.offspring n = some c → F c.disk = 0 := by
  have key : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ j, jumpEnumeration (branchPath (X ω)) k = some j →
      branchJumpPayload (X ω) j F = 0 := by
    intro k
    have hE := P142.isJumpEnumeration
    let pick : CornerPath → Fin 1 → ℝ≥0 × Side := fun v _ => (jumpEnumeration v k).getD (0, S07.Side.left)
    let A : Set CornerPath := {v | (jumpEnumeration v k).isSome}
    have hk : Measurable fun v => jumpEnumeration v k := (measurable_pi_apply k).comp hE.1
    have hc : Measurable fun o : Option (ℝ≥0 × Side) =>
        ((if o.isSome then 1 else 0 : ℕ), o.getD (0, .left)) := comap_measurable _
    have hpick : Measurable pick := Measurable.of_eval fun _ => (hc.comp hk).snd
    have hA : MeasurableSet A := by
      have : A = (fun v => (if (jumpEnumeration v k).isSome then 1 else 0 : ℕ)) ⁻¹' {1} := by
        ext v; simp only [A]; cases h : jumpEnumeration v k <;> simp [h]
      rw [this]; exact (hc.comp hk).fst (measurableSet_singleton 1)
    have h := hF 1 pick hpick (fun v => Function.injective_of_subsingleton _) (fun _ => F)
      (fun _ => hf) (fun _ => hi) (fun _ => h1) A hA
      (fun v hv i => by
        obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 hv
        refine ((hE.2 v).1 _).2 ⟨k, ?_⟩
        change _ = some ((jumpEnumeration v k).getD _)
        rw [hj]; rfl)
    simp only [Finset.univ_unique, Finset.prod_singleton] at h
    have hzero : ∀ ω, ω ∈ (fun ω => branchPath (X ω)) ⁻¹' A →
        branchJumpKernel (X ω) (pick (branchPath (X ω)) default) F = 0 := by
      intro p hp
      obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (show (jumpEnumeration _ k).isSome from hp)
      have hJ := ((hE.2 _).1 j).2 ⟨k, hj⟩
      have e : pick (branchPath (X p)) default = j := by
        change (jumpEnumeration _ k).getD _ = j
        rw [hj]; rfl
      rw [e]
      exact h0 _ (abs_pos.2 hJ.2.2)
    have hbp : AEMeasurable (fun ω => branchPath (X ω)) μ :=
      measurable_branchPath.comp_aemeasurable hm
    have hpre : NullMeasurableSet ((fun ω => branchPath (X ω)) ⁻¹' A) μ :=
      hbp.nullMeasurable hA
    rw [lintegral_congr_ae ((ae_restrict_iff'₀ hpre).2 (ae_of_all _ hzero)), lintegral_zero] at h
    have hpay : AEMeasurable (fun ω => branchJumpPayload (X ω)
        (pick (branchPath (X ω)) default) F) μ := by
      have hq0 : Measurable fun e : S05.E => pick (e.lifetime, e.lengths) default :=
        (measurable_pi_apply default).comp
          (hpick.comp (measurable_parts.snd.snd.fst.prodMk measurable_parts.snd.fst))
      have hq : Measurable fun e : S05.E => ((pick (e.lifetime, e.lengths) default).1,
          toBool (pick (e.lifetime, e.lengths) default).2) :=
        hq0.fst.prodMk ((measurable_from_top (f := toBool)).comp hq0.snd)
      exact ((P104.measurable_payload hq hf).comp measurable_explore).comp_aemeasurable hm
    have h2 := (lintegral_eq_zero_iff' hpay.restrict).1 h
    rw [Filter.EventuallyEq, ae_restrict_iff'₀ hpre] at h2
    filter_upwards [h2] with p hp j hj
    have e : pick (branchPath (X p)) default = j := by
      change (jumpEnumeration _ k).getD _ = j
      rw [hj]; rfl
    have := hp (show (jumpEnumeration _ k).isSome by rw [hj]; rfl)
    rw [e] at this; exact this
  filter_upwards [ae_all_iff.2 key, hj] with p hp hmj n c hc
  obtain ⟨a, h1, h2, -, -⟩ := hmj.1 n c hc
  obtain ⟨k, hk⟩ := ((P142.isJumpEnumeration.2 _).1 _).1 h2
  have hz := hp k _ hk
  have hcut : jumpComponent (X p) c.time a = some c := by
    obtain ⟨m, _, hu⟩ := hmj.2 _ h2
    have hex : ∃ n c', (X p).exploration.offspring n = some c' ∧ c'.time = c.time ∧
        c'.side = toBool a := ⟨n, c, hc, rfl, h1.symm⟩
    rw [jumpComponent, dite_eq_left hex]
    have e1 : Nat.find hex = m := hu _ (Nat.find_spec hex)
    have e2 : n = m := hu _ ⟨c, hc, rfl, h1.symm⟩
    rw [e1, ← e2, hc]
  have hcut' : S05.cutAt (X p).exploration c.time (toBool a) = some c := hcut
  simpa [branchJumpPayload, S05.jumpPayload, hcut'] using hz

/-- At a fixed time the remaining disk passes the test, where the lengths are positive. -/
theorem ae_post_test (hm : AEMeasurable X μ) (hP : MarkedPastLaw μ X) (t : ℝ≥0)
    (hs : ∀ᵐ ω ∂μ, (X ω).exploration.lengths.val t ∈ F04.positiveQuadrant →
      S05.Survives (X ω).exploration t)
    {F : S05.MarkedD → ℝ≥0∞} (hf : Measurable F) (hi : S05.MarkInvariant 2 F) (h1 : ∀ d, F d ≤ 1)
    (h0 : ∀ z ∈ F04.positiveQuadrant, ∫⁻ d, F d ∂S05.J 2 z = 0) :
    ∀ᵐ ω ∂μ, (X ω).exploration.lengths.val t ∈ F04.positiveQuadrant →
      S05.postValue (X ω).exploration t F = 0 := by
  have hQ : MeasurableSet F04.positiveQuadrant :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  let A : Set S05.E := {e | e.lengths.val t ∈ F04.positiveQuadrant}
  have hev : Measurable fun z : S05.LengthPath => z.val t :=
    (measurable_pi_apply t).comp measurable_subtype_coe
  have hA : MeasurableSet[S05.lengthPast t] A := by
    refine ⟨{z | z t ∈ F04.positiveQuadrant}, (measurable_pi_apply t) hQ, ?_⟩
    ext e
    show S05.stoppedPath e.lengths t t ∈ F04.positiveQuadrant ↔
      e.lengths.val t ∈ F04.positiveQuadrant
    have : S05.stoppedPath e.lengths t t = e.lengths.val t := by
      show e.lengths.val (min t t) = _
      rw [min_self]
    rw [this]
  have h := hP.1 t 0 (fun _ i => i.elim0) (measurable_const) (fun _ i => i.elim0) F hf hi h1
    (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) A hA
    (hs.mono fun ω hω hA => ⟨hω hA, fun i => i.elim0⟩)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at h
  have hA' : MeasurableSet A := (hev.comp measurable_parts.snd.fst) hQ
  have hX : AEMeasurable (fun ω => (X ω).exploration) μ := measurable_explore.comp_aemeasurable hm
  have hpre : NullMeasurableSet ((fun ω => (X ω).exploration) ⁻¹' A) μ := hX.nullMeasurable hA'
  rw [lintegral_congr_ae (g := fun _ => 0) ((ae_restrict_iff'₀ hpre).2
    (ae_of_all _ fun ω hω => h0 _ hω)), lintegral_zero] at h
  have hp : AEMeasurable (fun ω => S05.postValue (X ω).exploration t F) μ :=
    (P104.measurable_post t hf).comp_aemeasurable hX
  have h2 := (lintegral_eq_zero_iff' hp.restrict).1 h
  rw [Filter.EventuallyEq, ae_restrict_iff'₀ hpre] at h2
  exact h2

end CriticalFK.P231
