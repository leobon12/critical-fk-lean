import CriticalFK.S01StatementsLocalLaws
import CriticalFK.P40Reference
import CriticalFK.P02Normalization
import MoT.S03S2A

/-! Restriction of the pinned local absolute-continuity class. -/
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P54
open S01

theorem restrict_shift {U V : Window} (hVU : V ≤ U) (h : Fld U) (c : ℝ) :
    restrictField V (shift h c) = shift (restrictField V h) c := by
  apply DFunLike.ext
  intro φ
  rw [Lib.N2_3R.restrictField_apply hVU, P02.shift_apply, P02.shift_apply,
    Lib.N2_3R.restrictField_apply hVU]
  congr 1
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z => MoT.S03F1.asTest_apply hVU φ z

theorem pin_restrict_pin {U V : Window} (hVU : V ≤ U) (ρ : Test U) (σ : Test V)
    (hσ : (∫ z : ℂ, σ z) = 1) (h : Fld U) :
    pin σ (restrictField V (pin ρ h)) = pin σ (restrictField V h) := by
  change pin σ (restrictField V (shift h (-(h ρ)))) = _
  rw [restrict_shift hVU]
  exact P02.centered_shift σ hσ _ _

theorem pinnedAC_mono {U V W : Window} {P : Measure (Fld U)} {ρ : Test V}
    (h : PinnedAC P V ρ) (hWV : W ≤ V) (σ : Test W)
    (hσ : (∫ z : ℂ, σ z) = 1) : PinnedAC P W σ := by
  refine ⟨hWV.trans h.1, hσ, ?_⟩
  have hmap := P40.measurable_pin_restrict hWV σ
  have hsource := P40.measurable_pin_restrict h.1 ρ
  have href := P40.measurable_pin_restrict (show V ≤ ⊤ from le_top) ρ
  have ha := h.2.2.map hmap
  rw [Measure.map_map hmap hsource] at ha
  unfold pinnedReference at ha ⊢
  rw [Measure.map_map hmap href] at ha
  have hp (k : Fld U) :
      pin σ (restrictField W (pin ρ (restrictField V k))) =
        pin σ (restrictField W k) := by
    rw [pin_restrict_pin hWV ρ σ hσ, MoT.S03S2.rest_rest hWV h.1]
  have hr (k : Fld ⊤) :
      pin σ (restrictField W (pin ρ (restrictField V k))) =
        pin σ (restrictField W k) := by
    rw [pin_restrict_pin hWV ρ σ hσ, MoT.S03S2.rest_rest hWV le_top]
  simpa only [Function.comp_def, hp, hr] using ha

theorem localAC_restrict {U : Window} {P : Measure (Fld U)}
    (H : LocalAC U P) (W : Window) (hWU : W ≤ U) :
    LocalAC W (P.map (restrictField W)) := by
  obtain ⟨V, ρ, hcover, hpin⟩ := H
  let T : ℕ → Window := fun n => V n ⊓ W
  have hTV (n : ℕ) : T n ≤ V n := inf_le_left
  have hTW (n : ℕ) : T n ≤ W := inf_le_right
  have hσ (n : ℕ) : ∃ σ : Test (T n), (points (T n)).Nonempty →
      (∫ z : ℂ, σ z) = 1 := by
    by_cases hn : (points (T n)).Nonempty
    · obtain ⟨σ, hσ⟩ := P40.exists_pin (T n) hn
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  choose σ hσ using hσ
  refine ⟨T, σ, ?_, fun n hn => ?_⟩
  · ext z
    constructor
    · intro hz
      have hzU : z ∈ points U := hWU hz
      rw [hcover] at hzU
      obtain ⟨n, hn⟩ := mem_iUnion.mp hzU
      exact mem_iUnion.mpr ⟨n, hn, hz⟩
    · intro hz
      obtain ⟨n, hn⟩ := mem_iUnion.mp hz
      exact hn.2
  · have hv : (points (V n)).Nonempty := hn.mono (hTV n)
    have hp := pinnedAC_mono (hpin n hv).1 (hTV n) (σ n) (hσ n hn)
    refine ⟨⟨hTW n, hσ n hn, ?_⟩, P40.measurable_pin_restrict (hTW n) (σ n)⟩
    rw [Measure.map_map (P40.measurable_pin_restrict (hTW n) (σ n))
      (Lib.N2_3R.measurable_restrictField hWU)]
    simpa only [Function.comp_def, MoT.S03S2.rest_rest (hTW n) hWU] using hp.2.2

end CriticalFK.P54
