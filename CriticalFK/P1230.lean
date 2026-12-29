import CriticalFK.P1230Setup
import CriticalFK.P1230Unread
import CriticalFK.P909Plan

/-! P1230: `P909.Gap5`: a coupled root has matched children. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P1230
open I01 S48 S08 S07 P660 P909 P799 P658

theorem rootMatching : RootMatching := by
  intro Ω Z _ _ _ _ T Φ hΦ k w hA Q hQ hnear
  obtain ⟨-, hQ1, hQ2⟩ := hQ
  have down : ∀ {P : Z → Prop}, (∀ᵐ z ∂Φ.law, P z) → ∀ᵐ z ∂Q, P z.2 := fun h => by
    rw [← hQ2] at h; exact ae_of_ae_map measurable_snd.aemeasurable h
  have hper : ∀ᵐ z ∂Q, ∀ n, (z.1 n).1.1 = k n := by
    rw [ae_all_iff]; intro n
    have h1 := P658.fanLaw_perimeter (k n)
    rw [← hQ1 n] at h1
    exact ae_of_ae_map ((measurable_pi_apply n).comp measurable_fst).aemeasurable h1
  filter_upwards [hnear, hper, down (P910.FanRegular_of Ω Z T Φ hΦ), down (P908.typical_ae hΦ), down (swallowed_ae hΦ)]
    with ⟨X, z⟩ ⟨⟨A, hL, hS⟩, hN⟩ hk hR ⟨hT, hp, _, _⟩ hU
  dsimp only at *
  obtain rfl : k = fun n => (X n).1.1 := funext fun n => (hk n).symm
  obtain ⟨b1, b2, b3⟩ := start_std Φ.start
  have hown : ∀ p, (startRim Φ.start).own p = p := fun p => by simp [Rim.own, b2, b3]
  have hG := hR.1 []
  have hnr := near_of A hL hS
  have hst := starts_of hA
  have hends : 0 < (startRim Φ.start).hi ∧ (startRim Φ.start).hi ≤ 1 := by
    cases hs : Φ.start with
    | none => exact ⟨one_pos, le_rfl⟩
    | some p => have := hΦ.2.2.1 p hs
                exact ⟨this.1.trans_lt this.2.1, this.2.2⟩
  have hfit := fit_of hA fun p hs => by have h := hends.1; rw [hs] at h; exact h
  have haim := hT.aim []
  have hfirst : firstIndex (startRim Φ.start) (P908.list (Φ.marks z) (startRim Φ.start)) =
      firstIndex (startRim Φ.start) (fun k => Φ.marks z [] (k + 1)) := by unfold P908.list; rw [b1]
  set j₀ := firstIndex (startRim Φ.start) (fun k => Φ.marks z [] (k + 1)) with hj₀
  have hm0 : Φ.marks z [] (j₀ + 1) ∈ Ioo (startRim Φ.start).lo (startRim Φ.start).hi ∧ sidePath (Φ.path z []) .left 0 = Φ.marks z [] (j₀ + 1) := by
    have h1 : P908.list (Φ.marks z) (startRim Φ.start) j₀ ∈ Ioo (startRim Φ.start).lo (startRim Φ.start).hi ∧
        sidePath (Φ.path z []) .left 0 = (startRim Φ.start).own (P908.list (Φ.marks z) (startRim Φ.start) j₀) := by
      rw [← hfirst]; exact haim
    rw [hown] at h1
    unfold P908.list at h1
    rwa [b1] at h1
  have hsides : ∀ a, Tendsto (fun n => ((rich (w n) (X n)).1.1.get a : ℝ) / (X n).1.1) atTop (𝓝 (sidePath (Φ.path z []) (continuumSide a) 0)) := by
    intro a
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [numbers_of hN hε 0] with n hn
    have h1 := P910.start_near hn.2.2.2
    rw [Real.dist_eq]
    cases a
    · exact h1.1
    · exact h1.2
  have hset : Setup (fun n => (X n).1.1) (fun n => (rich (w n) (X n)).1) w Φ.start (Φ.path z []) (fun j n => A.level.step j (n - A.offset)) :=
    ⟨hnr, hst, hG.2.2.1.1, hG.2.2.2.1, hp [], hT.path [], hT.free [], by rw [hm0.2]; exact hm0.1, hends.2, hG.2.2.2.2.2.2.2.1, hsides⟩
  have hlim : ∀ j, Tendsto (fun n => entry X n j) atTop (𝓝 (Φ.marks z [] (j + 1))) := fun j =>
    Metric.tendsto_nhds.2 fun ε hε => (numbers_of hN hε j).mono fun n hn => by rw [Real.dist_eq]; exact hn.2.2.1 j le_rfl
  have hE : Entries X Φ.start (Φ.path z []) (fun j => Φ.marks z [] (j + 1)) := by
    refine ⟨hlim, fun j => hR.2.2.2.2.1 [] (j + 1), fun j => ?_, j₀, hm0.2.symm, fun i hi => ?_, fun j hj => hU j hj⟩
    · have h1 : P908.list (Φ.marks z) (startRim Φ.start) j ≠ (startRim Φ.start).lo ∧ P908.list (Φ.marks z) (startRim Φ.start) j ≠ (startRim Φ.start).hi :=
        hT.ends [] j fun c hc hc' => absurd (List.prefix_nil.1 hc) hc'
      unfold P908.list at h1
      rwa [b1] at h1
    · exact P908.firstIndex_min (R := startRim Φ.start) (l := fun k => Φ.marks z [] (k + 1)) ⟨j₀, hm0.1⟩ hi
  have hready := ready_of hnr ⟨_, (hR.2.2.2.2.2 []).2.1 0⟩ hfit ((numbers_of hN one_pos 0).mono fun n hn => hn.1)
  have hboard := board_near hset hready hE
  refine ⟨hA.1, hfit, fun ε hε => (numbers_of hN hε 0).mono fun n hn => hn.2.2.2, fun ε hε => (numbers_of hN hε 0).mono fun n hn => hn.2.1,
    fun i δ hδ => hset.step i hδ, fun j => ?_, fun j h0 ε hε => ?_⟩
  · rcases hboard j with ⟨h1, -, h3⟩ | ⟨i, h1, h3⟩
    · exact h3.mono fun n hn => .inl ⟨h1, congrArg Prod.fst hn⟩
    · exact h3.mono fun n hn => .inr ⟨i, h1, hn⟩
  · rcases hboard j with ⟨h1, h2, h3⟩ | ⟨i, h1, h3⟩
    · filter_upwards [h3, (hlim j).eventually (Metric.ball_mem_nhds _ hε)] with n hn h4
      rw [Real.dist_eq] at h4
      have e1 : ((rich (w n) (X n)).2.2 j).2 = entry X n j := congrArg Prod.snd hn
      have e2 : ((limitRich Φ z).2.2 j).2 = Φ.marks z [] (j + 1) := h2
      rw [e1, e2]; exact h4
    · have h5 : (limitBoard Φ.start (Φ.path z []) (fun j => Φ.marks z [] (j + 1)) j).1 = 0 := h0
      rw [h1] at h5; exact absurd h5 (Nat.succ_ne_zero _)

/-- **Gap 5 of the plan P909.** -/
theorem Gap5_of : CriticalFK.P909.Gap5 := fun _ _ _ => rootMatching

#print axioms Gap5_of
end CriticalFK.P1230
