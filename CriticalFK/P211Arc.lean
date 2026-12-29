import CriticalFK.P211Sides
import CriticalFK.P211Crosscuts
import CriticalFK.P208Circle

/-! P211: a point of a loop inside an open set, when the loop has two points outside, lies on an arc of the
loop which is a crosscut of the open set. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric
open IGBlueprint hiding Wall
namespace CriticalFK.P211
open S10

theorem cpt_turn (θ : ℝ) : cpt (θ - 2 * Real.pi) = cpt θ := by
  have := P208.cpt_one_turn (θ - 2 * Real.pi)
  rw [sub_add_cancel] at this; exact this.symm

theorem arc_through {W : Wall} (hW : W.Valid) {O : Region} (hO : IsOpen O) (hcl : W.loop.trace ⊆ closure O)
    {z u w : Sph} (hz : z ∈ W.loop.trace) (hzO : z ∈ O) (hu : u ∈ W.loop.trace) (hw : w ∈ W.loop.trace)
    (huO : u ∉ O) (hwO : w ∉ O) (hne : u ≠ w) :
    ∃ a : Curve, Crosscut O a ∧ a.trace ⊆ W.loop.trace ∧ z ∈ a.trace := by
  have hπ := Real.pi_pos
  obtain ⟨hext, hinj⟩ := P205.sideChart_spec hW .left
  set f := sideChart W .left with hf
  have hfr : f '' frontier disc = W.loop.trace := P208.sideChart_frontier hW .left
  have hfc : ContinuousOn f (closure disc) := hext.2
  let γ : ℝ → Sph := fun θ => f (cpt θ)
  have hγ : Continuous γ := by
    apply continuousOn_univ.mp
    exact hfc.comp P208.cpt_continuous.continuousOn fun _ _ => frontier_subset_closure (P208.cpt_frontier _)
  have hmem : ∀ θ, γ θ ∈ W.loop.trace := fun θ => hfr ▸ ⟨_, P208.cpt_frontier θ, rfl⟩
  have hsurj : ∀ α, ∀ x ∈ W.loop.trace, ∃ θ ∈ Icc α (α + 2 * Real.pi), γ θ = x := fun α x hx => by
    rw [← hfr, ← P208.cpt_full_turn α] at hx
    obtain ⟨_, ⟨θ, hθ, rfl⟩, h⟩ := hx
    exact ⟨θ, hθ, h⟩
  have hper : ∀ θ, γ (θ - 2 * Real.pi) = γ θ := fun θ => by show f _ = f _; rw [cpt_turn]
  obtain ⟨θ₀, -, h0⟩ := hsurj 0 z hz
  obtain ⟨b₁, hb₁, e₁⟩ := hsurj θ₀ u hu
  obtain ⟨b₂, hb₂, e₂⟩ := hsurj θ₀ w hw
  have hbne : b₁ ≠ b₂ := fun h => hne (by rw [← e₁, ← e₂, h])
  let C : Set ℝ := Icc θ₀ (θ₀ + 2 * Real.pi) ∩ γ ⁻¹' Oᶜ
  have hC : IsCompact C := isCompact_Icc.inter_right (hO.isClosed_compl.preimage hγ)
  have h1C : b₁ ∈ C := ⟨hb₁, by rw [mem_preimage, e₁]; exact huO⟩
  have h2C : b₂ ∈ C := ⟨hb₂, by rw [mem_preimage, e₂]; exact hwO⟩
  obtain ⟨β, hβ, hβm⟩ := hC.exists_isLeast ⟨_, h1C⟩
  obtain ⟨α', hα, hαm⟩ := hC.exists_isGreatest ⟨_, h1C⟩
  have hβα : β < α' := by
    rcases lt_or_gt_of_ne hbne with h | h
    · exact (hβm h1C).trans_lt (h.trans_le (hαm h2C))
    · exact (hβm h2C).trans_lt (h.trans_le (hαm h1C))
  have h0O : γ θ₀ ∈ O := h0 ▸ hzO
  have h0O' : γ (θ₀ + 2 * Real.pi) ∈ O := by
    have := hper (θ₀ + 2 * Real.pi)
    rw [add_sub_cancel_right] at this
    rw [← this]; exact h0O
  have hβ0 : θ₀ < β := lt_of_le_of_ne hβ.1.1 fun h => hβ.2 (h ▸ h0O)
  have hα0 : α' < θ₀ + 2 * Real.pi := lt_of_le_of_ne hα.1.2 fun h => hα.2 (h ▸ h0O')
  set α := α' - 2 * Real.pi with hαdef
  set t := β - α with ht
  have ht0 : 0 < t := by simp only [ht, hαdef]; linarith
  have ht1 : t < 2 * Real.pi := by simp only [ht, hαdef]; linarith
  have hαt : α + t = β := by simp only [ht]; ring
  have hin : ∀ θ ∈ Ioo α β, γ θ ∈ O := fun θ hθ => by
    by_contra hn
    rcases le_or_gt θ₀ θ with h | h
    · exact absurd (hβm ⟨⟨h, by linarith [hθ.2, hβ.1.2]⟩, hn⟩) (not_le.2 hθ.2)
    · have h5 : θ + 2 * Real.pi ∈ C := by
        refine ⟨⟨by have := hθ.1; have := hα.1.1; simp only [hαdef] at *; linarith, by linarith⟩, ?_⟩
        have := hper (θ + 2 * Real.pi)
        rw [add_sub_cancel_right] at this
        rw [mem_preimage, ← this]; exact hn
      have := hαm h5
      have := hθ.1
      simp only [hαdef] at this; linarith
  have hends := P208.circleArc_ends hfc α t
  have hinjA := P208.circleArc_inj hinj α ht0 ht1
  have htr := P208.circleArc_trace hfc α ht0
  have hot := P208.circleArc_open hfc hinj α ht0 ht1
  have hfrO : ∀ θ, γ θ ∉ O → γ θ ∈ frontier O := fun θ h => by
    rw [hO.frontier_eq]; exact ⟨hcl (hmem θ), h⟩
  refine ⟨P208.circleArc f α t, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · exact Lib.N11_3Fin.simple_ofFun (P208.circleArc_cont hfc α t).continuousOn hinjA
  · rw [hot, hαt]
    rintro _ ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩; exact hin θ hθ
  · rw [hends.1]
    refine hfrO α ?_
    show γ (α' - 2 * Real.pi) ∉ O
    rw [hper]; exact hα.2
  · rw [hends.2, hαt]; exact hfrO β hβ.2
  · rw [htr]
    rintro _ ⟨_, ⟨θ, -, rfl⟩, rfl⟩; exact hmem θ
  · rw [htr, hαt]
    exact ⟨_, ⟨θ₀, ⟨by simp only [hαdef]; linarith, hβ0.le⟩, rfl⟩, h0⟩

end CriticalFK.P211
