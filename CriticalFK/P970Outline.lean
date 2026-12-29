import CriticalFK.P929Plan

/-! P970: the positive-side statement reduces to matching entire excursions
and comparing their winding directions. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P970
open S05 S44 P474

def ExcursionsMatch : Prop :=
  ∀ (d e : MarkedD) (g h : Geometry) (s : ℝ≥0) (φ : ℝ≥0 → ℝ≥0),
    ClockPrefix d e g h s φ →
    ∀ j a b, g.excursion j = some (a, b) → b ≤ s →
      ∃ k, h.excursion k = some (φ a, φ b)

def TourTurns : Prop :=
  ∀ (d e : MarkedD) (g h : Geometry) (J K : HField)
    (s : ℝ≥0) (φ : ℝ≥0 → ℝ≥0),
    ClockPrefix d e g h s φ → IsTour J g → IsTour K h →
    ∀ n m a b, b ≤ s → Met J n → Tours J g n a b →
      Met K m → Tours K h m (φ a) (φ b) → turn J n = turn K m

theorem Gap1_of_steps (hMatch : ExcursionsMatch) (hTurns : TourTurns) :
    CriticalFK.P929.Gap1 := by
  intro d e g h J K s φ hp _ hg hh q hq hs hpos
  obtain ⟨j, a, b, hj, eb⟩ := hpos
  subst b
  obtain ⟨k, hk⟩ := hMatch d e g h s φ hp j a _ hj hs
  obtain ⟨n, hn, T⟩ := hg.tours j a _ hj
  obtain ⟨m, hm, T'⟩ := hh.tours k _ _ hk
  have et : (birthTime e h q).toNNReal = φ (birthTime d g q).toNNReal := by
    rw [hp.birth hq hs, ENNReal.toNNReal_coe]
  have hk' : h.excursion k = some (φ a, (birthTime e h q).toNNReal) := by
    rwa [et]
  rw [P100.side_exc hg.fine hj, P100.side_exc hh.fine hk', et]
  exact decide_eq_decide.2
    (T.mid.trans ((hTurns d e g h J K s φ hp hg hh n m a _ hs hn T hm T') ▸
      T'.mid.symm))

end CriticalFK.P970
