import CriticalFK.P1182
import CriticalFK.P208Labels
import CriticalFK.P801Assembly

/-! P1182: a witness which is a limit of disk systems is, after unrooted identification,
the system `walls p J` selected by the field. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1182
open S10 P801

/-- A preliminary witness which is the local limit of the mixed disk laws. -/
def LimitWitness : Prop :=
  ∀ p : Bool, ∃ Q : Measure WallSample, PreliminaryCoupling p Q ∧ P203.LocalDiskLimit p Q

/-- The limit witness carries the physical walls selected by the field. -/
def SelectedLimit : Prop :=
  ∀ p : Bool, ∃ Q : Measure WallSample, PreliminaryCoupling p Q ∧ P203.LocalDiskLimit p Q ∧
    ∀ᵐ x ∂Q, SameSystem x.2 (walls p x.1)

theorem sameSystem_trans {S T R : WallSystem} (h : SameSystem S T) (h' : SameSystem T R) :
    SameSystem S R := by
  constructor
  · intro W hW
    obtain ⟨V, hV, e⟩ := h.1 W hW
    obtain ⟨X, hX, e'⟩ := h'.1 V hV
    exact ⟨X, hX, e.1.trans e'.1, e.2.1.trans e'.2.1, e.2.2.trans e'.2.2⟩
  · intro X hX
    obtain ⟨V, hV, e'⟩ := h'.2 X hX
    obtain ⟨W, hW, e⟩ := h.2 V hV
    exact ⟨W, hW, e.1.trans e'.1, e.2.1.trans e'.2.1, e.2.2.trans e'.2.2⟩

theorem sameSystem_of_sameLoops {p : Bool} {J : AuxiliaryField} {S T : WallSystem}
    (gS : Good p J S) (gT : Good p J T) (h : P208.SameLoops S T) : SameSystem S T := by
  have key : ∀ W V, Occurs S W → Occurs T V → W.loop = V.loop → SameWall W V := by
    intro W V hW hV he
    have hw := gS.valid.1 W hW
    have hv := gT.valid.1 V hV
    exact P208.sameWall_of_loop_eq hw.1 hv.1 he hw.2.2 hv.2.2 (gS.lift W hW) (gT.lift V hV)
  exact ⟨fun W hW => (h.1 W hW).imp fun V hV => ⟨hV.1, key W V hW hV.1 hV.2⟩,
    fun V hV => (h.2 V hV).imp fun W hW => ⟨hW.1, key W V hW.1 hV hW.2⟩⟩

theorem selectedLimit_of (hb : S10.U6_1b) (hh : S10.U6_1h) (hg : UniversalGibbs)
    (hc : ConditionalCoalescence) (ht : RerootingTopology) (hw : LimitWitness) :
    SelectedLimit := by
  intro p
  obtain ⟨Q, hQ, hl⟩ := hw p
  refine ⟨Q, hQ, hl, ?_⟩
  have := P206.auxiliary_standardBorel
  have := P206.wall_standardBorel
  have : IsProbabilityMeasure Q := hQ.1
  have : Nonempty WallSystem := ⟨fun _ => none⟩
  have hK : auxiliaryLaw.compProd Q.condKernel = Q := by
    have h := Q.disintegrate Q.condKernel
    rwa [Measure.fst, hQ.2.1] at h
  have hp := (hb p).1
  have hL := (hb p).2.1.2
  have : IsMarkovKernel (wallKernel p) := (hb p).2.1.1
  have g1 := ae_good hQ (hg p Q hQ)
  have g2 := (ae_good hp (hg p _ hp)).and (hh p).1.2.1
  rw [← hK] at g1
  rw [← hL] at g2
  have hs : ∀ᵐ x ∂auxiliaryLaw.compProd (Q.condKernel.prod (wallKernel p)),
      SameSystem x.2.1 (walls p x.1) := by
    filter_upwards [hc p Q _ hQ hp (hg p Q hQ) (hg p _ hp) Q.condKernel (wallKernel p)
        inferInstance inferInstance hK hL,
      P206.ae_conditional_product_left (η := wallKernel p) g1,
      P206.ae_conditional_product_right (κ := Q.condKernel) g2] with x hx h1 h2
    exact sameSystem_trans
      (sameSystem_of_sameLoops h1 h2.1 (sameLoops_of_certificate ht h1.valid h2.1.valid hx)) h2.2
  have hm : Measurable (fun x : AuxiliaryField × (WallSystem × WallSystem) => (x.1, x.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  have he : (auxiliaryLaw.compProd (Q.condKernel.prod (wallKernel p))).map
      (fun x => (x.1, x.2.1)) = Q := by
    have h := Measure.compProd_map (μ := auxiliaryLaw)
      (κ := Q.condKernel.prod (wallKernel p)) (measurable_fst (α := WallSystem) (β := WallSystem))
    rw [← Kernel.fst_eq, Kernel.fst_prod, hK] at h
    exact h.symm
  rw [← he]
  exact Lib.N22_1.ae_map_pred_source_sigmaFinite hm hs

/-- The witness from the main plan. -/
theorem limitWitness_of (hA : ∀ p Q, P203.PreliminaryCoupling43 p Q → PreliminaryCoupling p Q)
    (hF : S43.U6_1a) (hM : S43.WholePlaneMobius) (hD : S10.U6_1c_disk)
    (hR : S10.U6_1c_removal) (hj : JointLocality) (hc : BoundaryComparison)
    (hx : CrosscutExclusion) (h6 : P801.Gap6) (hd : DiskStabilization) (h8 : P801.Gap8)
    (h9 : P801.Gap9) : LimitWitness := by
  obtain ⟨ν, -, -, hQ⟩ := h8 hF hd
  intro p
  obtain ⟨Q, hg, hl, -⟩ := hQ p
  exact ⟨Q, hA p Q (preliminary43_of_palm hg (h9 hF hM hD hR hj hc hx h6 hd p Q hg hl)), hl⟩

end CriticalFK.P1182
