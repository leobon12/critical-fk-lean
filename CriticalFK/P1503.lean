import CriticalFK.P1503Buffers

/-! `P578.Gap6` with the hypothesis `X ≠ Y`: a large ring before the windows shows the record. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1503
open CriticalFK.I01 CriticalFK.P578

/-- READING, A LARGE RING BEFORE THE WINDOWS, for records with two different chunks. -/
theorem GainReading_of : GainReading := by
  intro e d he hk
  have hf : e.half.forward = false := he.2.2.2.2.1 (Or.inl hk)
  have hh : e.hasHelper = true := by simp [PassageCase.hasHelper, hk]
  have hv : (0 : ℝ) < e.regime.v := by exact_mod_cast he.1.2.2.2.2.1
  obtain ⟨r₁,-,hunit⟩ := unit_large (max 1 (2/e.regime.v))
  refine ⟨max 2 r₁, ?_⟩
  intro r hr P R X Y hR hpl hXY hne A₀ A₁ Gm Gp Z runs J A m at' hw h0 h1 hZ hfit hJ
  have hr2 : 2 ≤ r := (le_max_left _ _).trans hr
  have hP : 1 ≤ P := (le_max_left _ _).trans (hunit r ((le_max_right _ _).trans hr))
  have hvP : 1 < (e.regime.v : ℝ) * P := by
    have := (le_max_right _ _).trans (hunit r ((le_max_right _ _).trans hr))
    rw [div_le_iff₀ hv, mul_comm] at this
    change 2 ≤ (e.regime.v : ℝ) * P at this
    linarith
  have hP0 : 0 < P := by linarith
  have ha : |(wsum A₁ e.half.coordinate : ℝ)| ≤ (slack e : ℝ) * P := by
    simpa using h1 A₁.length le_rfl e.half.coordinate
  constructor
  · have F := frame he hr2 hP0 hR hw h0 h1 hZ (T := ⟨0, mainWord R A Gm Gp Z, pointFilling⟩)
      (List.prefix_refl _)
    have S := sizes he hP hvP hR hk hfit (p := ⌈100 * ((jump e : ℝ) * P)⌉) (Int.le_ceil _) ha
    intro j hj a
    have := bounded F S j hj a
    rw [path_take] at this
    refine this.trans ?_
    linarith [jump_big S, S.P1, S.q1, S.q2, S.i0, S.xD, S.Dv, S.v0, ext_pos S]
  · intro y hy
    obtain ⟨hy1,-,hy3,hy4⟩ := hy
    have F := frame he hr2 hP0 hR hw h0 h1 hZ hy4
    have S := sizes he hP hvP hR hk hfit (p := y.trace.perimeter)
      (by change _ ≤ (((y.main.1 : ℕ) : ℤ) : ℝ); push_cast; linarith) ha
    refine ⟨(view_eq F hf hk hy3 S).2, ?_⟩
    rintro ⟨E,B,G,hE,hB,hG,hG'⟩
    have hs : |((y.source : ℤ) - (runs.sum - at' m : ℤ) : ℝ)| ≤ (sourceWidth e : ℝ) * P := hG.1
    have C := corners he hP hvP hR hk hfit ha rfl rfl rfl hs
    obtain ⟨-,-,f3,-,-,-,f7,f8⟩ := id hfit
    have K := run_facts he (by linarith) hP0 hR hh hB (hpl.2.2 B hB)
      (by simp only [at', Int.cast_sub, Int.cast_natCast]; exact f7)
      (by simp only [at', Int.cast_sub, Int.cast_natCast]; exact f8) hG hG'
    have hview := targetedView_eq F hf hk hy3 S hJ C hE
    constructor
    · change S20.Buffered _ _ _ _ _ _ _
      rw [hview]
      exact buffered he hr2 hk F hf hJ rfl S f3 C hs K rfl
    · rw [hview]
      exact record_eq hR hpl hk F hf hJ hXY hne hfit C hB hG K

end CriticalFK.P1503
