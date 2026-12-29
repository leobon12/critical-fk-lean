import CriticalFK.P466Asm
import CriticalFK.S43Statements

/-!
# `S44.Q13_restart`

The rest of the exploration after a free stopping time is the exploration of the field in the remaining domain, and this field is free and
independent of the past.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
open S44 S10
open S07 (SignedRecord signedStopPast)

theorem ae_prod_of_slices {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {ν : Measure A} {ρ : Measure B} [SFinite ν] [SFinite ρ] {E : Set (A × B)}
    (hE : NullMeasurableSet E (ν.prod ρ)) (h : ∀ᵐ a ∂ν, ∀ᵐ b ∂ρ, (a, b) ∈ E) : ∀ᵐ w ∂ν.prod ρ, w ∈ E := by
  obtain ⟨T, h1, h2⟩ := hE
  have h4 : ∀ᵐ w ∂ν.prod ρ, w ∈ T := by
    refine ae_iff.2 (show ν.prod ρ Tᶜ = 0 from (Measure.measure_prod_null h1.compl).2 ?_)
    filter_upwards [h, Measure.ae_ae_of_ae_prod h2.mem_iff] with a b1 b2
    have k : ∀ᵐ b ∂ρ, (a, b) ∈ T := by filter_upwards [b1, b2] with b c d using d.1 c
    exact ae_iff.1 k
  filter_upwards [h2.mem_iff, h4] with w a b using a.2 b

/-- **`S44.Q13_restart`.** -/
theorem Q13_restart_of (h1 : CriticalFK.S43.U6_1a) (h2 : CriticalFK.S44.CritMap_exists) (h3 : CriticalFK.S44.Q13_trunk)
    (h4 : CriticalFK.S44.Q13_loops) (h5 : CriticalFK.S44.Q13_meet) (h6 : CriticalFK.S44.Q13_transport) (h7 : CriticalFK.S44.Q13_chart)
    (h8 : CriticalFK.S44.Q13_stop) : CriticalFK.S44.Q13_restart := by
  have tv : P201.TV := ⟨h1.1, h1.2.1⟩
  have U : Use := ⟨tv, h7, h6, h8, ae_hs tv h2 h3 h4 h5⟩
  refine ⟨?_, fun c x y τ hd hτ hf S hS Φ hΦ => U.one_law hd hτ hf hS hΦ⟩
  intro c Ω mΩ ν X Y τ hν mX mY mτ hg hf
  have ae1 : ∀ᵐ w ∂ν.prod (levelLaw c), Hs (chordField c (X w.1) (Y w.1) w.2) (crit (chordField c (X w.1) (Y w.1) w.2)) :=
    ae_field' (ν := ν) (h6.2.1 c) mX mY (hg.mono fun _ h => h.1) U.hs
  have ae2 : ∀ᵐ w ∂ν.prod (levelLaw c), GoodMarks (X w.1) (Y w.1) := Measure.quasiMeasurePreserving_fst.ae (hg.mono fun _ h => h.1)
  have good : ∀ᵐ w ∂ν.prod (levelLaw c), GoodMarks (X w.1) (Y w.1) ∧ P106.Gen (geo c (X w.1) (Y w.1) w.2) := by
    filter_upwards [ae1, ae2] with w a b
    exact ⟨b, by rw [geo_crit c b]; exact a.tour.fine.gen⟩
  have ms : Measurable fun w : Ω × Fld dWin => signedExploration c (X w.1) (Y w.1) w.2 :=
    h6.1.comp (f := fun w : Ω × Fld dWin => (c, X w.1, Y w.1, w.2))
      (measurable_const.prodMk ((mX.comp measurable_fst).prodMk ((mY.comp measurable_fst).prodMk measurable_snd)))
  have mt : Measurable fun w : Ω × Fld dWin => tj c (X w.1) (Y w.1) (τ w.1) w.2 :=
    mτ.comp (f := fun w : Ω × Fld dWin => (w.1, signedExploration c (X w.1) (Y w.1) w.2)) (measurable_fst.prodMk ms)
  have n1 := null_ev (μ := ν.prod (levelLaw c)) (c := c) (x := fun w => X w.1) (y := fun w => Y w.1) (J := fun w => w.2)
    (t := fun w => tj c (X w.1) (Y w.1) (τ w.1) w.2) h6.1 (mX.comp measurable_fst) (mY.comp measurable_fst) measurable_snd mt good
  have key := ae_prod_of_slices n1 (by
    filter_upwards [hg, Measure.ae_ae_of_ae_prod hf] with ω a b
    exact U.one_ev a.1 a.2 b)
  filter_upwards [key, good] with w ⟨α, a⟩ b
  exact a.continues b.1 b.2

end CriticalFK.P466
