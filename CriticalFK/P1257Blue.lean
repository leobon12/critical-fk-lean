import CriticalFK.P1257Main
import CriticalFK.P1257Red
import CriticalFK.P1259Exists
import CriticalFK.P507Measurable

/-! P1257: the installed drawings `I01.Coloured.drawing red ell` have the properties which the theorem
of p. 178 needs; the final theorem from the named statements and one open claim, `CarriesAll`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1257
open I01 S19 F14

theorem drawing_ok (red : Bool) (ell : ℝ) : Drawing (drawing red ell) where
  code p x y h := by
    obtain ⟨D, s⟩ := x
    obtain ⟨E, t⟩ := y
    have hE := P503.DiskEncoding_of
    have h1 := hE.1 p D s
    have h2 := hE.1 p E t
    dsimp only at h h1 h2
    rw [← h] at h2
    have hD : D = E := eq_of_heq (Sigma.mk.inj ((hE.2.1 _ h1.1).unique h1.2.1 h2.2.1)).2
    subst hD
    exact P507.geometry_code D s t h
  life p x := by
    unfold I01.Coloured.drawing
    cases I01.Coloured.joinedAt red x.1 with
    | none => exact .inl rfl
    | some J => exact .inr rfl

theorem drawing_same (red : Bool) : SameBad (drawing red) :=
  fun ell _ x e c scale T k N => badTimes_ell red ell 1 x e c scale T k N

theorem drawing_recurrence (h : I01.U10_10_recurrence_real) (red : Bool) :
    RecurrenceFor (drawing red) := h red

/-- OPEN: the joined spheres carry the original sphere, for both colours. Pure finite geometry, no
probability. Tips correspond under the two dart maps into the same filling.
Blue: a primal step of the joined sphere is one of the original sphere, because the cap is one red
point; short links cost `O(L)` as in `P1260.link_cost`, with the degree bound only at the red vertices
inside the disk (the cap has a large degree).
Red: `P1257.sphere_le_red` with `ell = 14 L`. -/
def CarriesAll : Prop := ∃ D₀ > 0, Carries drawing D₀

/-- **`Gap5` after the repairs**: central start (P1259), join reader for valid separators, and the
drawings of both colours. -/
theorem Gap5_of_carries (h1 : CriticalFK.S09.C5_19) (h2 : CriticalFK.S09.IntrinsicLengthCorrect)
    (h3 : CriticalFK.S02.T1_1) (h4 : CriticalFK.S08.P5_9) (hL : S19.L10_7) (hP : S19.P10_6)
    (hE : I01.E9_13_actual) (hU : I01.U9_6c)
    (hrec : I01.U10_10_recurrence_real) (hbad : I01.BadTimeBound_close) (hC : CarriesAll) :
    ∃ β > 0, ∀ η > 0, ∃ C > 0, ∀ᶠ n in atTop,
      finiteLaw n (sphereFailure n β C) ≤ ENNReal.ofReal η := by
  obtain ⟨D₀, hD₀, hc⟩ := hC
  exact trunks_of_drawings (P1259.CentralExists_of h1 h2 h3 h4) hL hP hE hU drawing_ok
    (drawing_recurrence hrec) drawing_same (badTimeFor_drawing hbad) hD₀ hc

#print axioms Gap5_of_carries
end CriticalFK.P1257
