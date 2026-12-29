import CriticalFK.P208ConditionalCampbell
import CriticalFK.P208AllContacts

noncomputable section
open MeasureTheory ProbabilityTheory Set
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

theorem preliminary_valid_lifts (hb : S10.U6_1b) (p : Bool) :
    ∀ᵐ x ∂preliminaryLaw p, ValidSystem p x.2 ∧
      ∀ W, Occurs x.2 W → LiftAtWall x.1 W (liftAtWall x.1 W) := by
  have h := (ae_wallCampbell_iff _ _).mp (hb p).1.2.2.2.2.2.2.1
  filter_upwards [(hb p).1.2.2.1, h] with x hv hl
  exact ⟨hv.1, hl⟩

theorem conditional_pairs_valid_lifts (hb : S10.U6_1b) (p q : Bool) :
    ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel p).prod (wallKernel q)),
      (ValidSystem p x.2.1 ∧
        ∀ W, Occurs x.2.1 W → LiftAtWall x.1 W (liftAtWall x.1 W)) ∧
      (ValidSystem q x.2.2 ∧
        ∀ V, Occurs x.2.2 V → LiftAtWall x.1 V (liftAtWall x.1 V)) := by
  let : IsProbabilityMeasure (preliminaryLaw p) := (hb p).1.1
  let : IsProbabilityMeasure auxiliaryLaw := by
    rw [← (hb p).1.2.1]
    infer_instance
  let : IsMarkovKernel (wallKernel p) := (hb p).2.1.1
  let : IsMarkovKernel (wallKernel q) := (hb q).2.1.1
  have hp := preliminary_valid_lifts hb p
  have hq := preliminary_valid_lifts hb q
  rw [← (hb p).2.1.2] at hp
  rw [← (hb q).2.1.2] at hq
  exact (P206.ae_conditional_product_left hp).and (P206.ae_conditional_product_right hq)

/-- The contact barriers transfer to all proper components of preliminary
samples. This is prior to, and independent of, physical wall determination. -/
theorem conditional_contact_level_of (hb : S10.U6_1b) (hl : S10.L6_2)
    (h4 : S10.L6_4) (p q : Bool) (B : Window) (hB : CoordinateBall B) :
    ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel p).prod (wallKernel q)),
      ∀ W V, Occurs x.2.1 W → Occurs x.2.2 V → ∀ a : ArcData,
        ProperArc B V a.arc → a.level = V.level → ∀ s,
          ValidPair (initialRecord (x.1, W, V, a)) s →
            FirstContact (x.1, W, V, a) s →
              actualLevel (liftAtWall x.1 W) V = W.datum s := by
  have hc := ae_conditional_pairs_of_doubleLaw hb hl p q B hB
    (fun J W V a => ∀ s, ValidPair (initialRecord (J, W, V, a)) s →
      FirstContact (J, W, V, a) s →
        IsActualLevel (liftAtWall J W) V (actualLevel (liftAtWall J W) V) →
          actualLevel (liftAtWall J W) V = W.datum s)
    (L6_4_contact_level_of h4 p q B hB)
  filter_upwards [hc, conditional_pairs_valid_lifts hb p q] with x hx hv
  intro W V hW hV a ha hlevel s hs ht
  exact hx W V hW hV a ha hlevel s hs ht
    (actualLevel_spec (hv.2.1.1 V hV).1 (hv.2.2 V hV) (hv.1.2 W hW).1)

theorem conditional_all_contact_level_of (hb : S10.U6_1b) (hl : S10.L6_2)
    (h4 : S10.L6_4) (p q : Bool) :
    ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel p).prod (wallKernel q)),
      ∀ W V, Occurs x.2.1 W → Occurs x.2.2 V → ∀ s,
        (V.loop.trace ∩ W.side s).Nonempty →
          (V.loop.trace ∩ W.loop.trace).Nonempty →
            actualLevel (liftAtWall x.1 W) V = W.datum s := by
  have hc := ae_all_iff.mpr (fun b : BallCode =>
    conditional_contact_level_of hb hl h4 p q (codedBall b) (codedBall_coordinate b))
  filter_upwards [hc, conditional_pairs_valid_lifts hb p q] with x hx hv
  intro W V hW hV s hside hmeet
  have hWv := (hv.1.1.1 W hW).1
  have hVv := (hv.2.1.1 V hV).1
  obtain ⟨b, a, ha, haS⟩ := properArc_on_side hWv hVv s hside hmeet
  let a' : ArcData := ⟨a, V.level⟩
  exact hx b W V hW hV a' ha rfl s
    (validPair_of_properArc hWv ha s haS)
    (firstContact_of_properArc hWv hVv ha s haS hmeet)

/-- Unequal same-parity loops from two independent conditional samples are
disjoint. The argument does not assume that the samples are already equal. -/
theorem conditional_sameParity_disjoint_of (hb : S10.U6_1b) (hl : S10.L6_2)
    (h4 : S10.L6_4) (p : Bool) :
    ∀ᵐ x ∂auxiliaryLaw.compProd ((wallKernel p).prod (wallKernel p)),
      ∀ W V, Occurs x.2.1 W → Occurs x.2.2 V → W.loop ≠ V.loop →
        Disjoint W.loop.trace V.loop.trace := by
  filter_upwards [conditional_all_contact_level_of hb hl h4 p p,
    conditional_pairs_valid_lifts hb p p] with x hc hv
  intro W V hW hV hne
  have hWv := (hv.1.1.1 W hW).1
  have hVv := (hv.2.1.1 V hV).1
  have hmiss : ¬ V.loop.trace ⊆ W.loop.trace := by
    intro hs
    have he := P209.trace_eq_of_subset hVv.1 hWv.1 hWv.2 hs
    exact hne (P209.loop_eq_of_trace_eq hVv.1 hWv.1 he).symm
  obtain ⟨z, hzV, hzW⟩ := not_subset.mp hmiss
  have hside : ∃ s : Side, z ∈ W.side s := by
    have hs := P209.wall_sides hWv
    rcases (hs.union ▸ hzW : z ∈ W.left ∪ W.right) with hl | hr
    · exact ⟨.left, hl⟩
    · exact ⟨.right, hr⟩
  obtain ⟨s, hzs⟩ := hside
  apply disjoint_left.mpr
  intro t htW htV
  have he := hc W V hW hV s ⟨z, hzV, hzs⟩ ⟨t, htV, htW⟩
  exact sameParity_actualLevel_ne_datum (hv.2.1.1 V hV).2.1
    (hv.1.1.1 W hW).2.1
    (actualLevel_spec hVv (hv.2.2 V hV) (hv.1.2 W hW).1) s he

end CriticalFK.P208
