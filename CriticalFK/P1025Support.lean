import CriticalFK.P1025Defs
import CriticalFK.P202Lift
import CriticalFK.P203Walls
import CriticalFK.S02StatementsFinal

/-! The elementary samplewise prerequisites for reconstruction. The named
sphere-law statement supplies nonemptiness even before the ST3 alias switch;
regularity comes from the field marginal, without using reconstruction. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory IGBlueprint
open scoped Classical

namespace CriticalFK.P1025
open S10

theorem ae_nonempty (hC : S02.CLE4SphereLaw) {p : Bool} {Q : Measure WallSample}
    (hQ : PreliminaryCoupling p Q) :
    ∀ᵐ x ∂Q, ∃ W, Occurs x.2 W := by
  obtain ⟨ν, hν, he⟩ := hQ.2.2.2.2.1
  have hn : ∀ᵐ Γ ∂(ST3.cle4Law : Measure ST3.LoopCollection),
      Γ ≠ ST3.emptyCollection := by
    simpa only [Set.mem_singleton_iff] using
      (measure_eq_zero_iff_ae_notMem.1 hC.2.2.2.2)
  rw [← hC.2.1 ν hν, ← he] at hn
  filter_upwards [ae_of_ae_map hQ.2.2.2.1.aemeasurable hn] with x hx
  by_contra h
  have hs : x.2 = fun _ => none := by
    funext n
    cases he : x.2 n with
    | none => rfl
    | some W => exact (h ⟨W, n, he⟩).elim
  exact hx (hs ▸ P203.empty_unmarked)

theorem removable_of_small {p : Bool} {Q : Measure WallSample}
    (hQ : PreliminaryCoupling p Q)
    (hs : ∀ᵐ x ∂Q, ∀ W, Occurs x.2 W →
      SmallCarpet ⊤ (pt ⁻¹' W.loop.trace)) :
    ∀ᵐ x ∂Q, RemovableSample x := by
  have hl := (P208.ae_wallCampbell_iff Q _).1 hQ.2.2.2.2.2.2.1
  have hr := P202.ae_lift_regular
  rw [← hQ.2.1] at hr
  filter_upwards [hQ.2.2.1, hl, ae_of_ae_map measurable_fst.aemeasurable hr, hs]
    with x hv hx hreg hsmall
  intro W hW
  exact ⟨(hv.1.1 W hW).1, hx W hW, hreg _ (hx W hW).1, hsmall W hW⟩

end CriticalFK.P1025
