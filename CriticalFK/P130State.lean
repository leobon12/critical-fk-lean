import CriticalFK.P130Length

/-! P130: under the law of the disk every interval of either side has positive finite length. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P130
open CriticalFK.S04

/-- The state is a measurable function of the field (as in P101). -/
theorem measurable_state (γ : ℝ) : Measurable (diskState γ) := by
  by_cases hγ : γ = 2
  · subst hγ
    refine measurable_id.prodMk (Measurable.prodMk ?_ ?_)
    · refine P91.measurable_finiteVersion.comp ((Measure.measurable_map _ P91.measurable_compactify).comp ?_)
      have e : S04.stripArea 2 = stripAreaCritical := by funext h; exact ite_eq_left rfl
      rw [e]; exact P47.measurable_criticalChaos _
    · refine P91.measurable_finiteVersion.comp ((Measure.measurable_map _ P91.measurable_compactify).comp ?_)
      have h1 : Measurable (stripLengthInitial 2) := by
        have e : stripLengthInitial 2 = stripBoundaryCritical := by funext h; exact ite_eq_left rfl
        rw [e]
        exact (Measure.measurable_map _ P90.measurable_stripBoundary).comp
          ((measurable_boundaryCritical S08L.flat_zero).comp (measurable_chg 2 S06P9.conf_log))
      refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
      simp only [stripLength, Measure.smul_apply, smul_eq_mul]
      exact ((Measure.measurable_coe hA).comp h1).const_mul _
  · exact P91.measurable_diskState hγ

/-- **The length of the disk field**, for a random perimeter. -/
theorem good_len (h1 : U4_1_marking) (h2 : L4_4_limit) {γ : ℝ} (hγ : Subcritical γ ∨ γ = 2) :
    ∀ᵐ ω ∂shapeLaw γ, ∀ t : ℝ, GoodLen (stripLength γ (S04.diskField γ t ω)) := by
  have h3 : ∀ᵐ d ∂diskLaw γ 1, CircleLength d.2.2 1 := by
    rcases hγ with h | rfl
    · exact (h1.2 γ h 1 one_pos).2.1
    · exact (h2 1 one_pos).2.1.mono fun d hd => hd.1
  have hm : Measurable fun ω => diskState γ (S04.diskField γ 1 ω) :=
    (measurable_state γ).comp (measurable_disk γ (s := fun _ => 1) measurable_const)
  filter_upwards [ae_of_ae_map hm.aemeasurable h3] with ω hω t
  obtain ⟨κ, h0, ht, e⟩ := disk_len γ 1 t ω
  rw [e]
  exact (good_of_circle one_pos hω).smul h0 ht

end CriticalFK.P130
