import CriticalFK.P1114Sole
import CriticalFK.P1075Plan

/-! P1114: the piece `P1075.Gap3`, from the Möbius invariance of the sphere law of the loops. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal
namespace CriticalFK.P1114
open S10

/-- A valid system in which all walls have one loop is enumerated by a collection with one loop. -/
theorem sole_of_system {p : Bool} {S : WallSystem} {Γ : ST3.LoopCollection}
    (hS : ValidSystem p S) (hΓ : Enumerates S Γ) {W : Wall} (hW : Occurs S W)
    (h : ∀ V, Occurs S V → V.loop = W.loop) : Γ ∈ Sole := by
  obtain ⟨n, hn⟩ := hW
  have hdiam : 0 < W.loop.diameter := by
    obtain ⟨a, ha, b, hb, hab⟩ := P209.simple_trace_nontrivial (hS.1 W ⟨n, hn⟩).1.1
    exact (dist_pos.2 hab).trans_le
      (Metric.dist_le_diam_of_mem (isCompact_univ.isBounded.subset (subset_univ _)) ha hb)
  have h1 : Γ.multiplicity ⟨W.loop, hdiam⟩ = 1 := by
    have h2 := hΓ ⟨W.loop, hdiam⟩
    have h3 : {m | ∃ V, S m = some V ∧ V.loop = W.loop} = {n} := by
      ext m
      constructor
      · rintro ⟨V, hV, hVW⟩
        exact hS.2.1 m n V W hV hn hVW
      · rintro rfl
        exact ⟨W, hn, rfl⟩
    rw [h3, encard_singleton] at h2
    exact_mod_cast h2
  have h0 : ∀ L : ST3.NonconstantLoop, Γ.multiplicity L ≠ 0 → L = ⟨W.loop, hdiam⟩ := by
    intro L hL
    have h2 := hΓ L
    have h3 : ({m | ∃ V, S m = some V ∧ V.loop = L.val} : Set ℕ).encard ≠ 0 := by
      rw [← h2]
      exact_mod_cast hL
    obtain ⟨m, V, hV, hVL⟩ := encard_ne_zero.1 h3
    exact Subtype.ext (hVL.symm.trans (h V ⟨m, hV⟩))
  refine mem_sole.2 ⟨⟨(⟨W.loop, hdiam⟩, 0), by rw [h1]; exact one_pos⟩, ?_⟩
  rintro ⟨⟨L, k⟩, hk⟩
  obtain rfl := h0 L (Nat.ne_zero_of_lt hk)
  have hk' : k < 1 := h1 ▸ hk
  obtain rfl : k = 0 := Nat.lt_one_iff.1 hk'
  rfl

/-- Every wall has a companion, through the pole or not, for every preliminary coupling. -/
theorem ae_companion (hC : S02.CLE4SphereLaw) {p : Bool} {Q : Measure WallSample}
    (hQ : PreliminaryCoupling p Q) :
    ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W → ∃ V, Occurs x.2 V ∧ V.loop ≠ W.loop := by
  obtain ⟨-, -, hval, hum, ⟨ν, hν, hQν⟩, -⟩ := hQ
  obtain rfl := hC.2.1 ν hν
  have h1 := sole_null hC.2.2.1 hC.2.2.2.1
  rw [← hQν] at h1
  filter_upwards [ae_of_ae_map hum.aemeasurable h1, hval] with x hx hv W hW
  by_contra hn
  push Not at hn
  exact hx (sole_of_system hv.1 hv.2 hW hn)

/-- The piece `Gap3` of the plan P1075, from the sphere law of the loops. -/
theorem Gap3_of (hC : CriticalFK.S02.CLE4SphereLaw) : CriticalFK.P1075.Gap3 := by
  intro _ _ p Q hQ L _ _ _
  exact (ae_companion hC hQ).mono fun x hx W hW _ => hx W hW

#print axioms Gap3_of
end CriticalFK.P1114
