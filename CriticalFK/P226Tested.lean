import CriticalFK.P226Stops
import IGBlueprint.Lib.N62_8FinRdCar
import IGBlueprint.Lib.N62_8FinStDet

/-!
# P226: tested stages at `k = 4`

`Re`: at the time `t` the stage restarts as a sample of the carrier `C`. `Tested`: the stage is regular, returns to the
open half-plane at once, and restarts at every landing end and at the first hit of every closed set of a countable family.
`ae_tested`: this holds almost surely for every legal word and every `0 < k ≤ 4`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory
open scoped Classical NNReal ENNReal

namespace CriticalFK.P226

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin (Reg)
open IGBlueprint.Lib.N43_1Fin (Rst)
open IGBlueprint.Lib.N62_8Fin (Sample Carrier later timeCarrier later_facts stage_leaves ae_timeCarrier later_rst later_reg exists_read_carrier)
open IGBlueprint.Lib.N59_1Fin (later_good)
open IGBlueprint.Lib.N62_4 (futureStage)
open IGBlueprint.Lib.N4_6Gen (Gen)
open IGBlueprint.Lib.N4_6LandingStop (landingStopN isStoppingTime_landingStopN)
open IGBlueprint.Lib.N4_6PrefixStop
open IGBlueprint.Lib.N4_6ClosedHit (closedHit closedHit_valid)

variable {k : ℝ} {C : Set Sample} {X : Stage} {v : Word} {g : HField} {t : ℝ≥0} {E : ℕ → Set Sph}

/-- At the time `t` the stage restarts as a sample of `C`. -/
structure Re (k : ℝ) (C : Set Sample) (v : Word) (X : Stage) (g : HField) (t : ℝ≥0) : Prop where
  rst : Rst X (later X v t) t
  reg : Reg (X.reword v t) (later X v t)
  mem : (X.reword v t, ((later X v t).path, X.active k g t)) ∈ C

/-- What is used of an ordinary stage and its field. -/
structure Tested (k : ℝ) (C : Set Sample) (v : Word) (X : Stage) (g : HField) (E : ℕ → Set Sph) : Prop where
  reg : Reg v X
  life : X.life = ⊤
  simple : N2_8.SimpleStage X
  self : (v, (X.path, g)) ∈ C
  leaves : ∀ s t : ℝ≥0, s < t → ∃ u : ℝ≥0, s < u ∧ u < t ∧ X.η u ∈ H
  land : ∀ t : ℝ≥0, (X.η t).im = 0 → ∀ u < t, (∀ r ∈ Ioo u t, (X.η r).im ≠ 0) → Re k C v X g t
  hit : ∀ i, ∀ t : ℝ≥0, 0 < t → pt (X.η t) ∈ E i → (∀ r < t, pt (X.η r) ∉ E i) → Re k C v X g t

theorem re_of (hX : Reg v X) (hC : Carrier k C) (ht0 : 0 < t) (htl : (t : ℝ≥0∞) < X.life)
    (hG : futureStage X t ∈ Gen) (hm : (X.reword v t, (X.liftedFuture t, X.active k g t)) ∈ C) : Re k C v X g t := by
  obtain ⟨a1, a2⟩ := later_good hX hG ht0 htl (hC.2.1 _ hm).1
  refine ⟨a1, a2, ?_⟩
  rwa [N4_6Lifted.liftedFuture_eq a1.ga a1.gb a1.Wa a1.Wb a1.a0 a1.b0 a1.pos a1.lt a1.life a1.shift] at hm

/-- The first hit of a closed set is an alive hitting stop. -/
theorem aliveHitN_eq {F : Set Sph} (hX : Reg v X) (hF : IsClosed F) (htl : (t : ℝ≥0∞) < X.life) (ht : pt (X.η t) ∈ F)
    (h : ∀ r < t, pt (X.η r) ∉ F) : aliveHitN (closedHit F) (⌈(t : ℝ)⌉₊ : ℝ≥0) X = t := by
  have hm : ∀ q : ℝ≥0, X ∈ aliveHit (closedHit F) q ↔ (q : ℝ≥0∞) < X.life ∧ t ≤ q := by
    intro q
    rw [mem_aliveHit hX.gen hX.fr.1 hX.zero]
    refine and_congr_right fun _ => ?_
    show ¬ Disjoint (X.segment q).trace F ↔ _
    rw [not_disjoint_iff]
    constructor
    · rintro ⟨z, hz, hzF⟩
      obtain ⟨u, hu, rfl⟩ := N42_1Fin.segment_pt hX q hz
      by_contra hn
      exact h u (hu.trans_lt (not_le.1 hn)) hzF
    · intro hq
      exact ⟨_, N42_1Fin.mem_segment hX q hq, ht⟩
  have hE : aliveHitE (closedHit F) X = t := by
    apply le_antisymm
    · refine le_of_forall_gt fun c hc => ?_
      obtain ⟨q, hq0, hq1, hq2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 (lt_min hc htl)
      have h1 := ENNReal.coe_lt_coe.1 hq1
      have h2 : 0 < q := by
        have : (0 : ℝ) < q := Real.toNNReal_pos.1 (zero_le.trans_lt h1)
        exact_mod_cast this
      refine lt_of_le_of_lt (iInf_le _ (⟨q, h2⟩ : {q : ℚ // 0 < q})) ?_
      rw [ite_eq_left ((hm _).2 ⟨hq2.trans_le (min_le_right _ _), h1.le⟩)]
      exact hq2.trans_le (min_le_left _ _)
    · refine le_iInf fun q => ?_
      split_ifs with hq
      · exact ENNReal.coe_le_coe.2 ((hm _).1 hq).2
      · exact le_top
  rw [← ENNReal.coe_inj, coe_aliveHitN, hE]
  refine min_eq_left (ENNReal.coe_le_coe.2 ?_)
  exact_mod_cast Nat.le_ceil (t : ℝ)

theorem ae_tested (hk : ordinary k) (hv : v.legal) (hv0 : ∀ m ∈ v.marks, m = 0) (hC : Carrier k C) (hE : ∀ i, IsClosed (E i)) :
    ∀ᵐ p ∂coupled k v, Tested k C v p.1 p.2 E := by
  have hr : v.ready := N5_2.ready_of_legal hv
  obtain ⟨S₁, hS₁, -⟩ := exists_read_carrier hk.1
  have h1 : ∀ᵐ p ∂coupled k v, p.1.toDrive.frozen v ∧ p.1.generated ∧ N2_8.SimpleStage p.1 ∧ p.1.W 0 = 0 ∧
      p.1.toDrive.transports v ∧ (v.legal → p.1.life = ⊤) := by
    have h := N7_2Fin.ae_facts hk hr
    rw [← N15_6.coupled_fst hk.1 hr.1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  have h2 : ∀ᵐ p ∂coupled k v, (v, (p.1.path, p.2)) ∈ C :=
    ae_of_ae_map (N4_1.aemeasurable_pathPair hk.1 hr.1) (hC.2.2 v hr)
  have h3 := ae_stop_family hk.1 hr.1 (fun (i : ℚ × ℕ) a => landingStopN a (i.1 : ℝ).toNNReal i.2)
    (fun hC hX i => isStoppingTime_landingStopN hk.1 hr.1 hC hX _ _) hC.1 hC.2.2
  have h4 := ae_stop_family hk.1 hr.1 (fun (i : ℕ × ℕ) a => aliveHitN (closedHit (E i.1)) i.2 a)
    (fun hC hX i => isStoppingTime_aliveHitN hk.1 hC hX (closedHit_valid (hE i.1)) _) hC.1 hC.2.2
  filter_upwards [h1, h2, h3, h4, ae_timeCarrier hk.1 hr.1 hS₁.1 hS₁.2.2] with p h1 h2 h3 h4 h5
  obtain ⟨X, g⟩ := p
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  have hl : X.life = ⊤ := a6 hv
  have hX : Reg v X := ⟨a1, a2, a4, a5, fun s _ t _ h => a3.1 (show (s : ℝ≥0∞) < X.life from hl ▸ ENNReal.coe_lt_top)
    (show (t : ℝ≥0∞) < X.life from hl ▸ ENNReal.coe_lt_top) h⟩
  have hlt : ∀ t : ℝ≥0, (t : ℝ≥0∞) < X.life := fun t => hl ▸ ENNReal.coe_lt_top
  refine ⟨hX, hl, a3, h2, fun s t hst => stage_leaves hX hS₁.2.1 h5 hst (hlt t), fun t hi u hu hr => ?_,
    fun i t ht0 ht hr => ?_⟩
  · have ht0 : 0 < t := bot_le.trans_lt hu
    obtain ⟨s, hs⟩ := a3.2.1 t ht0 (hlt t) hi
    have hm : (X.η t).re ∉ v.marks := fun hm => by
      have h6 : X.η t = X.η 0 := by
        rw [hX.gen.1.1]
        exact Complex.ext (by simpa using hv0 _ hm) (by simpa using hi)
      exact ht0.ne' (a3.1 (hlt t) (hlt 0) h6)
    obtain ⟨-, -, j, hj⟩ := N4_6BoundaryFamily.exists_landing_stop_index hX.gen
      (show X.landingEnd v s _ t from ⟨hlt t, hs, hm, rfl, u, hu, hr⟩)
    have h7 := h3.2 j
    rw [hj] at h7
    obtain ⟨b1, b2⟩ := h7 ht0 (hlt t)
    exact re_of hX hC ht0 (hlt t) b1 b2
  · have h7 := h4.2 (i, ⌈(t : ℝ)⌉₊)
    simp only [aliveHitN_eq hX (hE i) (hlt t) ht hr] at h7
    obtain ⟨b1, b2⟩ := h7 ht0 (hlt t)
    exact re_of hX hC ht0 (hlt t) b1 b2

end CriticalFK.P226
