import CriticalFK.P70CircleCoordinates

noncomputable section
open scoped Classical
open Set Topology
namespace CriticalFK.P70

def circleQuotientHomeo {X : Type} [TopologicalSpace X] [T2Space X]
    {m : ℕ} (hm : 0 < m) (q : Fin m × unitInterval → X)
    (hq : Continuous q) (hs : Function.Surjective q)
    (hf : ∀ a b, q a = q b ↔ circleCoordinate a.1 a.2 = circleCoordinate b.1 b.2) :
    ST1.LoopCircle ≃ₜ X := by
  let f : X → AddCircle (m : ℝ) := fun x =>
    circleCoordinate (hs x).choose.1 (hs x).choose.2
  have hcomp : ∀ a, f (q a) = circleCoordinate a.1 a.2 := fun a =>
    (hf _ a).mp (hs (q a)).choose_spec
  have hfc : Continuous f := by
    apply (IsQuotientMap.of_surjective_continuous hs hq).continuous_iff.mpr
    have he : f ∘ q = fun a => circleCoordinate a.1 a.2 := funext hcomp
    rw [he]
    change Continuous (fun a : Fin m × unitInterval =>
      (((a.1.val : ℝ) + a.2.val : ℝ) : AddCircle (m : ℝ)))
    exact continuous_quotient_mk'.comp
      (((continuous_of_discreteTopology : Continuous (fun i : Fin m => (i.val : ℝ))).comp
        continuous_fst).add (continuous_subtype_val.comp continuous_snd))
  have hfi : Function.Injective f := by
    intro x y h
    have he := (hf (hs x).choose (hs y).choose).mpr h
    simpa only [(hs x).choose_spec, (hs y).choose_spec] using he
  have hfs : Function.Surjective f := by
    intro z
    obtain ⟨a, ha⟩ := circleCoordinate_surjective hm z
    exact ⟨q a, (hcomp a).trans ha⟩
  letI : CompactSpace X := isCompact_univ_iff.mp (by
    rw [← Set.image_univ_of_surjective hs]
    exact isCompact_univ.image hq)
  let e : X ≃ AddCircle (m : ℝ) := Equiv.ofBijective f ⟨hfi, hfs⟩
  exact (AddCircle.homeomorphAddCircle (1 : ℝ) (m : ℝ) one_ne_zero
    (by exact_mod_cast hm.ne')).trans (Continuous.homeoOfEquivCompactToT2 (f := e) hfc).symm

#print axioms circleQuotientHomeo
end CriticalFK.P70
