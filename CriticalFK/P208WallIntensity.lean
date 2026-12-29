import CriticalFK.P208Atoms

noncomputable section
open MeasureTheory ProbabilityTheory Set
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

/-- Campbell descent for any predicate invariant under the auxiliary side root. -/
theorem ae_loopIntensity_iff (hb : S10.U6_1b) (hh : S10.U6_1h) (p : Bool)
    (R : AuxiliaryField × Wall → Prop)
    (hR : ∀ J W V, SameWall W V → (R (J, W) ↔ R (J, V))) :
    (∀ᵐ x ∂auxiliaryLaw.compProd (loopIntensity p), R x) ↔
      ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → R (J, W) := by
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let : Nonempty PalmSample := ⟨((reduceField commonPeriod 0, fun _ => none), defaultWall)⟩
  let : SigmaFinite (wallCampbell (preliminaryLaw p)) := (hb p).1.2.2.2.2.2.1
  let : IsProbabilityMeasure (preliminaryLaw p) := (hb p).1.1
  have hm : Measurable (fun x : PalmSample => (x.1.1, x.2)) :=
    measurable_fst.fst.prodMk measurable_snd
  rw [(hb p).2.2.2.1.2]
  constructor
  · intro h
    have hc := (ae_wallCampbell_iff _ _).mp (ae_of_ae_map hm.aemeasurable h)
    have hQ : ∀ᵐ x ∂preliminaryLaw p,
        ∀ W, Occurs (walls p x.1) W → R (x.1, W) := by
      filter_upwards [hc, (hh p).1.2.1] with x hx hs
      intro W hW
      obtain ⟨V, hV, hVW⟩ := hs.2 W hW
      exact (hR x.1 V W hVW).mp (hx V hV)
    rw [← (hb p).1.2.1]
    exact Lib.N22_1.ae_map_pred_source_sigmaFinite measurable_fst hQ
  · intro h
    have hQ : ∀ᵐ x ∂preliminaryLaw p,
        ∀ W, Occurs (walls p x.1) W → R (x.1, W) := by
      rw [← (hb p).1.2.1] at h
      exact ae_of_ae_map measurable_fst.aemeasurable h
    apply Lib.N22_1.ae_map_pred_source_sigmaFinite hm
    apply (ae_wallCampbell_iff _ _).mpr
    filter_upwards [hQ, (hh p).1.2.1] with x hx hs
    intro W hW
    obtain ⟨V, hV, hWV⟩ := hs.1 W hW
    exact (hR x.1 W V hWV).mpr (hx V hV)

/-- The loop intensity is carried by the physical walls of the selected system. -/
theorem loopIntensity_matches_of (hb : S10.U6_1b) (hh : S10.U6_1h) (p : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ᵐ W ∂loopIntensity p J,
      ∃ V, Occurs (walls p J) V ∧ SameWall W V := by
  let : IsSFiniteKernel (loopIntensity p) := (hb p).2.2.2.1.1
  apply Measure.ae_ae_of_ae_compProd
    (p := fun x => ∃ V, Occurs (walls p x.1) V ∧ SameWall x.2 V)
  apply (ae_loopIntensity_iff hb hh p
    (fun x => ∃ V, Occurs (walls p x.1) V ∧ SameWall x.2 V) ?_).mpr
  · exact Filter.Eventually.of_forall fun J W hW => ⟨W, hW, sameWall_refl W⟩
  · intro J W V hWV
    constructor
    · rintro ⟨X, hX, hWX⟩
      exact ⟨X, hX, sameWall_trans (sameWall_symm hWV) hWX⟩
    · rintro ⟨X, hX, hVX⟩
      exact ⟨X, hX, sameWall_trans hWV hVX⟩

def loopCodeIntensity (p : Bool) : Kernel AuxiliaryField ST3.Loop :=
  (loopIntensity p).map Wall.loop

theorem measurable_wallLoop : Measurable Wall.loop := P206.measurable_wallCode.fst

/-- Every selected physical wall is a positive atom after forgetting its side root. -/
theorem loopCodeIntensity_positive (hb : S10.U6_1b) (hh : S10.U6_1h) (p : Bool) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W →
      loopCodeIntensity p J {W.loop} ≠ 0 := by
  let := P12.loop_secondCountable
  let : IsSFiniteKernel (loopIntensity p) := (hb p).2.2.2.1.1
  let : IsSFiniteKernel (loopCodeIntensity p) := by
    unfold loopCodeIntensity
    infer_instance
  have hcount (J : AuxiliaryField) :
      {L | ∃ W, Occurs (walls p J) W ∧ L = W.loop}.Countable := by
    apply (countable_range (fun n => (selectedWall (walls p J) n).loop)).mono
    rintro L ⟨W, ⟨n, hn⟩, rfl⟩
    exact ⟨n, by simp [selectedWall, hn]⟩
  have hc : ∀ᵐ J ∂auxiliaryLaw, ∀ᵐ L ∂loopCodeIntensity p J,
      ∃ W, Occurs (walls p J) W ∧ L = W.loop := by
    filter_upwards [loopIntensity_matches_of hb hh p] with J hJ
    rw [loopCodeIntensity, Kernel.map_apply _ measurable_wallLoop]
    apply (ae_map_iff measurable_wallLoop.aemeasurable (hcount J).measurableSet).mpr
    filter_upwards [hJ] with W hW
    obtain ⟨V, hV, hWV⟩ := hW
    exact ⟨V, hV, hWV.1⟩
  have ha : ∀ᵐ x ∂auxiliaryLaw.compProd (loopIntensity p),
      loopCodeIntensity p x.1 {x.2.loop} ≠ 0 := by
    apply Measure.ae_compProd_of_ae_ae
      (measurableSet_eq_fun
        ((measurable_kernel_atom (loopCodeIntensity p)).comp
          (measurable_fst.prodMk (measurable_wallLoop.comp measurable_snd)))
        measurable_const).compl
    filter_upwards [hc] with J hJ
    have hpos := ae_atom_ne_zero_of_countable _ (hcount J) hJ
    change ∀ᵐ W ∂loopIntensity p J, loopCodeIntensity p J {W.loop} ≠ 0
    rw [loopCodeIntensity, Kernel.map_apply _ measurable_wallLoop] at hpos ⊢
    exact ae_of_ae_map measurable_wallLoop.aemeasurable hpos
  exact (ae_loopIntensity_iff hb hh p _ (fun _ _ _ h => by rw [h.1])).mp ha

end CriticalFK.P208
