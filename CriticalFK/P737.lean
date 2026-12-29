import CriticalFK.P221Plan
import CriticalFK.P211Walls
import CriticalFK.P209Main

/-! `P221.Gap4`: the raw drawing of a bounded ordinary wall side is the ball
of the comparison graph around the wall, at every raw generation. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P737
open S10 S11 P221

/-- One sample: the wall state of a side gives the identity at every generation. -/
theorem sideBall {J : AuxiliaryField} (C : P211.Ctx J) {W : S10.Wall}
    (hW : Occurs (walls false J) W) {s : Side} (hs : IsJordanWindow (sideWindow W s))
    (hNC : ∀ V, Occurs (walls true J) V → NoCrossing W V)
    (hE : ∃ P t, EnclosingParent (walls true J) (W.side s) P t)
    (hA : ∀ P t, EnclosingParent (walls true J) (W.side s) P t →
      ∃ σ : ℝ, (σ = -1 ∨ σ = 1) ∧
        (closure (W.side s) ∩ (sideCarpet (walls true J) P t ∪ W.loop.trace)) \ {pole} =
          pt '' (asymmetricLayer (sideWindow W s) (baseMean W s) σ (baseField J W s)).trace)
    (hR : RawNice (P211.sideNode J W s)) (base : ℕ)
    (hbase : comparisonWalls J base = some W) : SideBallReadout J base W s := by
  obtain ⟨P, r, hP⟩ := hE
  obtain ⟨σ, hσ, hAP⟩ := hA P r hP
  obtain ⟨b, rfl⟩ : ∃ b, P211.sg b = σ := by
    rcases hσ with h | h
    · exact ⟨false, by rw [h]; rfl⟩
    · exact ⟨true, by rw [h]; rfl⟩
  intro n
  exact rawDrawing_restrict_of_image_eq (P211.sideNode J W s) (comparisonWalls J) base n
    (raw_root_ball_eq C hW hs hP hNC hAP hR base hbase n)

/-- **Gap4 of P221.** The corrected Gaussian input `S10.U6_1a` is a theorem
(`P201.U6_1a_new`), so the walls of P6.1 are the only input. -/
theorem Gap4_of (h : CriticalFK.S10.P6_1) : CriticalFK.P221.Gap4 := by
  have h1 : S10.U6_1a := P201.U6_1a_new
  filter_upwards [P211.ae_ctx h1 (P201.U6_2a_of h1) L6_5_closed h, P209.U6_2b_of h1 h,
    wall_raw_nice_new h.1 h.2.1, h.2.2.2.1] with J hC hA hR hg base W hb hp s hs
  have hW : Occurs (walls false J) W := by
    obtain ⟨q, hq⟩ := (occurs_comparisonWalls_iff J W).mp ⟨base, hb⟩
    cases q
    · exact hq
    · have h2 := ((hC.val true).1 W hq).2.1
      simp only [WallParity] at hp h2
      simp_all
  exact sideBall hC hW hs (fun V hV => (hg.1 W V hW hV).1) (hA W hW s).1
    (fun P t hP => let ⟨σ, h3, _, h4⟩ := (hA W hW s).2 P t hP; ⟨σ, h3, h4⟩)
    (hR false W hW s hs) base hb

#print axioms Gap4_of

end CriticalFK.P737
