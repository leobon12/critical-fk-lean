import CriticalFK.P616Plan
import CriticalFK.P937Disk
import CriticalFK.P937Seen
import CriticalFK.P618Pole
import CriticalFK.P791Good
import CriticalFK.P792

/-! P937: `P616.Gap4`. The cuts of the disks are carried to the sphere through the coupling; the outer side and the large loops come from the inversion. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P937
open S49 P616 P723
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior mapCollection_spec)

/-! ## One sample -/

/-- What the disks give for one sphere. -/
structure GoodBall (y : Ball) : Prop where
  near : ∀ i : Occurrence y.2, S08.surroundsZero (occurrenceLoop i) → pole ∉ (occurrenceLoop i).trace →
    (∃ p I, Inner deletedPlane y.1 y.2 (occurrenceLoop i) p I) ∧
    ∃ (K : ℝ) (c : ℂ) (x : Core) (M : Loop) (q : ℂ) (O : Rim) (I : Core), Seen K c x y ∧ (occurrenceLoop i).trace ⊆ S43.disk (Real.exp K) ∧
      M.trace = turn c '' (occurrenceLoop i).trace ∧ LoopHole pWin (pt 1) x.1 x.2 M q O I
  tiny : Tiny y.2

theorem disk_mono {r R : ℝ} (h : r ≤ R) : S43.disk r ⊆ S43.disk R := image_mono (Metric.ball_subset_ball h)

theorem trace_bounded {L : Loop} (hp : pole ∉ L.trace) : ∃ R : ℝ, L.trace ⊆ S43.disk R := by
  have h1 : L.trace ⊆ range (OnePoint.some : ℂ → Sph) := by
    intro x hx
    induction x using OnePoint.rec with
    | infty => exact absurd hx hp
    | coe z => exact ⟨z, rfl⟩
  have hc : IsCompact {z : ℂ | (OnePoint.some z : Sph) ∈ L.trace} :=
    (OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage_iff h1).2 (P170.trace_isCompact L)
  obtain ⟨R, hR⟩ := hc.isBounded.subset_ball (0 : ℂ)
  refine ⟨R, fun x hx => ?_⟩
  obtain ⟨z, rfl⟩ := h1 hx
  exact ⟨z, hR hx, rfl⟩

theorem goodBall_of_disks {y : Ball} (hg : P47.CriticalGood y.1) (hs : y.2.IsSimpleDisjoint) {K : ℕ → ℝ} (hK : Tendsto K atTop atTop) {s : ℕ → Core}
    {T : ℕ → Prop} (hT : ∀ᶠ j in atTop, T j) (h : ∀ j, T j → (∃ c, Seen (K j) c (s j) y) ∧ GoodDisk (s j)) : GoodBall y := by
  constructor
  · intro i hi hp
    obtain ⟨R, hR⟩ := trace_bounded hp
    obtain ⟨j, hj, hRj⟩ := (hT.and (hK.eventually_ge_atTop R)).exists
    obtain ⟨⟨c, S⟩, G⟩ := h j hj
    have hc := S.scale.1
    have hL : (occurrenceLoop i).trace ⊆ S43.disk (Real.exp (K j)) := hR.trans (disk_mono (by linarith [Real.add_one_le_exp (K j)]))
    obtain ⟨β, hβ⟩ := S.loops
    have hM := hβ ⟨i, hL⟩
    have e : occurrenceLoop (β ⟨i, hL⟩).1 = (occurrenceLoop i).map (mulS c hc) := by
      apply P209.loop_eq_of_trace_eq (G.simple.1 _) (mul_simple (hs.1 i))
      rw [hM, turn_eq hc, mul_trace]
    have h0 : S08.surroundsZero (occurrenceLoop (β ⟨i, hL⟩).1) := by
      rw [e]; exact mul_around (hs.1 i) hp hi
    obtain ⟨q, O, I, H, hI⟩ := G.holes _ h0
    exact ⟨⟨_, I, inner_of_seen S hg (hs.1 i) hi hL hM H hI⟩, _, c, _, _, q, O, I, S, hL, hM, H⟩
  · intro ε hε
    obtain ⟨j, hj⟩ := hT.exists
    obtain ⟨⟨c, S⟩, G⟩ := h j hj
    have hc := S.scale.1
    have hn : 0 < ‖c‖ := norm_pos_iff.2 hc
    obtain ⟨i', h0, hi'⟩ := G.tiny (‖c‖ * min ε (Real.exp (K j))) (mul_pos hn (lt_min hε (Real.exp_pos _)))
    obtain ⟨β, hβ⟩ := S.loops
    have hb : (occurrenceLoop i').trace ⊆ S43.disk (‖c‖ * Real.exp (K j)) :=
      hi'.trans (disk_mono (mul_le_mul_of_nonneg_left (min_le_right _ _) hn.le))
    obtain ⟨⟨i, hi⟩, hii⟩ := β.surjective ⟨i', hb⟩
    have hM := hβ ⟨i, hi⟩
    rw [hii, turn_eq hc] at hM
    have hp := disk_sub hi
    have e : occurrenceLoop i' = (occurrenceLoop i).map (mulS c hc) := by
      apply P209.loop_eq_of_trace_eq (G.simple.1 _) (mul_simple (hs.1 i))
      rw [hM, mul_trace]
    refine ⟨i, ?_, fun x hx => ?_⟩
    · have h1 : pt 0 ∈ loopInterior (occurrenceLoop i') := h0
      rw [e, (mul_sides (hs.1 i) hp).2] at h1
      have h2 : mulS c hc (pt 0) = pt 0 := by rw [mulS_pt, mul_zero]
      rw [← h2] at h1
      exact (mulS c hc).injective.mem_set_image.1 h1
    · obtain ⟨z, -, rfl⟩ := hi hx
      obtain ⟨w, hw, hwz⟩ := hi' (hM ▸ mem_image_of_mem (mulS c hc) hx)
      have h3 : w = c * z := OnePoint.coe_injective (hwz.trans (mulS_pt (hc := hc) z))
      have h4 := mem_ball_zero_iff.1 hw
      rw [h3, norm_mul] at h4
      exact ⟨z, mem_ball_zero_iff.2 ((lt_of_mul_lt_mul_left h4 hn.le).trans_le (min_le_left _ _)), rfl⟩

/-! ## The inversion -/

theorem flip_occ (Γ : LoopCollection) : ∃ e : Occurrence Γ ≃ Occurrence (P617.flipLoops Γ), ∀ i, occurrenceLoop (e i) = P792.flipLoop (occurrenceLoop i) :=
  mapCollection_spec P792.ih Γ

theorem flip_trace (L : Loop) : (P792.flipLoop L).trace = invSphere '' L.trace := by
  rw [P792.flipLoop, P38.loop_map_trace, P617.invSphere_eq_invert]
  rfl

theorem flipOf (y : Ball) : FlipOf y (P792.flipBase y) := by
  obtain ⟨e, he⟩ := flip_occ y.2
  have key : ∀ i : Occurrence (P617.flipLoops y.2), (occurrenceLoop (e.symm i)).trace = invSphere '' (occurrenceLoop i).trace := fun i => by
    have h := he (e.symm i)
    rw [e.apply_symm_apply] at h
    rw [← flip_trace, h, P792.flip_flip]
  exact ⟨rfl, e.symm, key⟩

theorem flip_pole {L : Loop} (h0 : pt 0 ∉ L.trace) : pole ∉ (P792.flipLoop L).trace := by
  rw [← P792.ih_zero, P792.mem_flip]
  exact h0

theorem unbounded_of {Γ : LoopCollection} (h : Tiny (P617.flipLoops Γ)) : Unbounded Γ := by
  intro R
  have hR : 0 < |R| + 1 := by positivity
  obtain ⟨i', h0, hi'⟩ := h (|R| + 1)⁻¹ (inv_pos.2 hR)
  obtain ⟨e, he⟩ := flip_occ Γ
  obtain ⟨i, rfl⟩ := e.surjective i'
  have hL : occurrenceLoop i = P792.flipLoop (occurrenceLoop (e i)) := by rw [he, P792.flip_flip]
  have hp' := disk_sub hi'
  have hin : pt 0 ∈ loopInterior (occurrenceLoop i) := by rw [hL]; exact P792.surrounds_flip h0 hp'
  refine ⟨i, ?_, by rw [hL]; exact flip_pole (P792.zero_notMem h0)⟩
  refine (disk_mono (show R ≤ |R| + 1 by linarith [le_abs_self R])).trans fun x hx => ?_
  have hd : S43.disk (|R| + 1) ⊆ (occurrenceLoop i).traceᶜ := by
    rintro _ ⟨z, hz, rfl⟩ hzL
    have hz1 : ‖z‖ < |R| + 1 := mem_ball_zero_iff.1 hz
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact P792.zero_notMem hin hzL
    have h1 : P792.ih (pt z) ∈ (occurrenceLoop (e i)).trace := by rw [he, P792.mem_flip]; exact hzL
    rw [P792.ih_pt hz0] at h1
    obtain ⟨w, hw, hwz⟩ := hi' h1
    have h2 : w = z⁻¹ := OnePoint.coe_injective hwz
    have h3 := mem_ball_zero_iff.1 hw
    rw [h2, norm_inv] at h3
    exact absurd ((inv_lt_inv₀ (norm_pos_iff.2 hz0) hR).1 h3) (not_lt.2 hz1.le)
  have hpre : IsPreconnected (S43.disk (|R| + 1)) :=
    (Metric.isConnected_ball hR).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
  have hzero : pt 0 ∈ S43.disk (|R| + 1) := ⟨0, Metric.mem_ball_self hR, rfl⟩
  rintro (hh | hh)
  · exact hd hx hh
  · refine hin (Or.inr ?_)
    have hsub := hpre.subset_connectedComponentIn hx hd hzero
    rwa [← connectedComponentIn_eq hh] at hsub

/-- The two almost sure facts, for the sphere and for the flipped sphere, give everything. -/
theorem ready_of {y : Ball} (hg : P47.CriticalGood y.1) (hf : mass 2 y.1 < ⊤) (hs : y.2.IsSimpleDisjoint)
    (hp : ∀ i : Occurrence y.2, pole ∉ (occurrenceLoop i).trace) (h : GoodBall y) (h' : GoodBall (P792.flipBase y)) :
    Unbounded y.2 ∧ ∀ i : Occurrence y.2, S08.surroundsZero (occurrenceLoop i) → Ready y (occurrenceLoop i) := by
  refine ⟨unbounded_of h'.tiny, fun i hi => ?_⟩
  obtain ⟨hn, hd⟩ := h.near i hi (hp i)
  refine ⟨hg, hf, hs, hn, ⟨_, flipOf y, ?_⟩, hd⟩
  obtain ⟨e, he⟩ := flip_occ y.2
  have h0 : S08.surroundsZero (occurrenceLoop (e i)) := by rw [he]; exact P792.surrounds_flip hi (hp i)
  have hp' : pole ∉ (occurrenceLoop (e i)).trace := by rw [he]; exact flip_pole (P792.zero_notMem hi)
  obtain ⟨⟨p, I, hI⟩, -⟩ := h'.near (e i) h0 hp'
  have ht : (occurrenceLoop (e i)).trace = invSphere '' (occurrenceLoop i).trace := by rw [he, flip_trace]
  exact ⟨_, p, I, ht, hI⟩

/-! ## Almost every sphere -/

theorem ball_ae (hC : Coupling) (hE : E1_twoEnded) (hd : E2_deep) (hc : E2_count) (hn : S43.NestedDisk)
    (hs : ∀ᵐ Γ ∂S49.whole, Γ.IsSimpleDisjoint) : ∀ᵐ y ∂ballLaw, GoodBall y := by
  have hS : SFinite twoEnded := hE.2.1
  have hB : SFinite ballLaw := inferInstanceAs (SFinite (twoEnded.prod S49.whole))
  obtain ⟨l, K, κ, S, hκ, hl, -, hK, mS, hlaw, hae, -⟩ := hC
  have h1 : ∀ j, ∀ᵐ ω ∂ballLaw ⊗ₘ κ, ω ∈ S j → GoodDisk (ω.2 j) := fun j => by
    have h2 := (Measure.absolutelyContinuous_of_le (hlaw j)).ae_le (Measure.ae_smul_measure (disk_ae hd hc hn (hl j)) _)
    exact (ae_restrict_iff' (mS j)).1 (ae_of_ae_map ((measurable_pi_apply j).comp measurable_snd).aemeasurable h2)
  have h3 := Measure.ae_ae_of_ae_compProd (hae.and (ae_all_iff.2 h1))
  have hg : ∀ᵐ y ∂ballLaw, P47.CriticalGood y.1 := Measure.quasiMeasurePreserving_fst.ae P791.twoEnded_good
  have hs' : ∀ᵐ y ∂ballLaw, y.2.IsSimpleDisjoint := Measure.quasiMeasurePreserving_snd.ae hs
  filter_upwards [h3, hg, hs'] with y h4 h5 h6
  obtain ⟨s, ⟨h7, h8, -⟩, h9⟩ := h4.exists
  exact goodBall_of_disks h5 h6 hK (T := fun j => (y, s) ∈ S j) h8 fun j hj => ⟨h7 j hj, h9 j hj⟩

theorem ball_flip (hE : E1_twoEnded) (hM : S43.WholePlaneMobius) (hN : LoopNames) : ballLaw.map P792.flipBase = ballLaw := by
  have hS : SFinite twoEnded := hE.2.1
  have h := Measure.map_prod_map twoEnded S49.whole P792.measurable_flipField P792.measurable_flipLoops
  rw [hE.2.2.2.2.2.2, P617.whole_inversion hM hN] at h
  exact h.symm

theorem Gap4_of : CriticalFK.P616.Gap4 := by
  intro hC hE hd hc hN hn hW hM
  have hS : SFinite twoEnded := hE.2.1
  have hs := P618.whole_simple hW hM hN
  have h1 := ball_ae hC hE hd hc hn hs
  have h2 : ∀ᵐ y ∂ballLaw, GoodBall (P792.flipBase y) :=
    ae_of_ae_map P792.measurable_flipBase.aemeasurable (by rw [ball_flip hE hM hN]; exact h1)
  have h3 : ∀ᵐ y ∂ballLaw, P47.CriticalGood y.1 ∧ 0 < mass 2 y.1 ∧ mass 2 y.1 < ⊤ :=
    Measure.quasiMeasurePreserving_fst.ae (P791.twoEnded_good.and hE.2.2.2.1)
  have h4 : ∀ᵐ y ∂ballLaw, y.2.IsSimpleDisjoint ∧ ∀ i : Occurrence y.2, pole ∉ (occurrenceLoop i).trace :=
    Measure.quasiMeasurePreserving_snd.ae (hs.and (P618.no_pole hW hM hN))
  filter_upwards [h1, h2, h3, h4] with y a b c d
  exact ready_of c.1 c.2.2 d.1 d.2 a b

#print axioms Gap4_of
end CriticalFK.P937
