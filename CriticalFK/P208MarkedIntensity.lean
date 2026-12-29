import CriticalFK.P208WallIntensity

noncomputable section
open MeasureTheory ProbabilityTheory Set
open IGBlueprint hiding Wall
namespace CriticalFK.P208
open S10

theorem ae_markedArcCampbell_iff (hl : S10.L6_2) (p : Bool)
    (B : Window) (hB : CoordinateBall B) (R : AuxiliaryField → Wall → ArcData → Prop) :
    (∀ᵐ x ∂arcCampbell p B, R x.1.1.1 x.1.2 x.2) ↔
      ∀ᵐ x ∂preliminaryLaw p, ∀ W, Occurs x.2 W →
        ∀ a, ProperArc B W a.arc → a.level = W.level → R x.1 W a := by
  have he := (hl.1 p B hB).1
  have hen := (hl.1 p B hB).2.2.2.2.2.2.1
  rw [ae_arcCampbell_iff he]
  constructor
  · intro h
    apply (ae_wallCampbell_iff (preliminaryLaw p)
      (fun x => ∀ a : ArcData, ProperArc B x.2 a.arc → a.level = x.2.level →
        R x.1.1 x.2 a)).mp
    filter_upwards [h, hen] with x hx hxen
    intro a ha hlevel
    obtain ⟨n, hn⟩ := (hxen.1 a.arc).mp ha
    have hr := hx n (by simp [hn])
    have heq : arcAt B x.2 n = a := by cases a; simp_all [arcAt]
    simpa only [heq] using hr
  · intro h
    have hwall := (ae_wallCampbell_iff (preliminaryLaw p)
      (fun x => ∀ a : ArcData, ProperArc B x.2 a.arc → a.level = x.2.level →
        R x.1.1 x.2 a)).mpr h
    filter_upwards [hwall, hen] with x hx hxen
    intro n hn
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hn
    apply hx
    · simpa only [arcAt, ha, Option.getD_some] using (hxen.1 a).mpr ⟨n, ha⟩
    · rfl

/-- The marked intensity retains the parent wall, modulo its auxiliary root. -/
theorem ae_markedArcIntensity_iff (hb : S10.U6_1b) (hh : S10.U6_1h) (hl : S10.L6_2)
    (p : Bool) (B : Window) (hB : CoordinateBall B)
    (R : AuxiliaryField → Wall → ArcData → Prop)
    (hR : ∀ J W V a, SameWall W V → (R J W a ↔ R J V a)) :
    (∀ᵐ x ∂auxiliaryLaw.compProd (markedArcIntensity p B), R x.1 x.2.1 x.2.2) ↔
      ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W →
        ∀ a, ProperArc B W a.arc → a.level = W.level → R J W a := by
  let := P206.auxiliary_standardBorel
  let := P206.wall_standardBorel
  let := P206.arc_standardBorel
  let := P206.arcSample_standardBorel
  let : Nonempty ArcSample := ⟨(((reduceField commonPeriod 0, fun _ => none),
    defaultWall), ⟨Curve.const (pt 0), 0⟩)⟩
  let : SigmaFinite (arcCampbell p B) := (hl.1 p B hB).2.2.2.2.2.1
  let : IsProbabilityMeasure (preliminaryLaw p) := (hb p).1.1
  have hm : Measurable (fun x : ArcSample => (x.1.1.1, (x.1.2, x.2))) :=
    measurable_fst.fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  rw [(hl.1 p B hB).2.2.2.1.2]
  constructor
  · intro h
    have hc := (ae_markedArcCampbell_iff hl p B hB R).mp
      (ae_of_ae_map hm.aemeasurable h)
    have hQ : ∀ᵐ x ∂preliminaryLaw p, ∀ W, Occurs (walls p x.1) W →
        ∀ a, ProperArc B W a.arc → a.level = W.level → R x.1 W a := by
      filter_upwards [hc, (hh p).1.2.1] with x hx hs
      intro W hW a ha hlevel
      obtain ⟨V, hV, hVW⟩ := hs.2 W hW
      exact (hR x.1 V W a hVW).mp
        (hx V hV a ((sameWall_properArc hVW B a.arc).mpr ha) (hlevel.trans hVW.2.2.symm))
    rw [← (hb p).1.2.1]
    exact Lib.N22_1.ae_map_pred_source_sigmaFinite measurable_fst hQ
  · intro h
    have hQ : ∀ᵐ x ∂preliminaryLaw p, ∀ W, Occurs (walls p x.1) W →
        ∀ a, ProperArc B W a.arc → a.level = W.level → R x.1 W a := by
      rw [← (hb p).1.2.1] at h
      exact ae_of_ae_map measurable_fst.aemeasurable h
    apply Lib.N22_1.ae_map_pred_source_sigmaFinite hm
    apply (ae_markedArcCampbell_iff hl p B hB R).mpr
    filter_upwards [hQ, (hh p).1.2.1] with x hx hs
    intro W hW a ha hlevel
    obtain ⟨V, hV, hWV⟩ := hs.1 W hW
    exact (hR x.1 W V a hWV).mpr
      (hx V hV a ((sameWall_properArc hWV B a.arc).mp ha) (hlevel.trans hWV.2.2))

theorem markedArcIntensity_matches_of (hb : S10.U6_1b) (hh : S10.U6_1h) (hl : S10.L6_2)
    (p : Bool) (B : Window) (hB : CoordinateBall B) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ᵐ x ∂markedArcIntensity p B J,
      ∃ W, Occurs (walls p J) W ∧ SameWall x.1 W ∧
        ProperArc B W x.2.arc ∧ x.2.level = W.level := by
  let : IsSFiniteKernel (markedArcIntensity p B) := (hl.1 p B hB).2.2.2.1.1
  apply Measure.ae_ae_of_ae_compProd
    (p := fun x : AuxiliaryField × (Wall × ArcData) =>
      ∃ W, Occurs (walls p x.1) W ∧ SameWall x.2.1 W ∧
      ProperArc B W x.2.2.arc ∧ x.2.2.level = W.level)
  apply (ae_markedArcIntensity_iff hb hh hl p B hB
    (fun J V a => ∃ W, Occurs (walls p J) W ∧ SameWall V W ∧
      ProperArc B W a.arc ∧ a.level = W.level) ?_).mpr
  · exact Filter.Eventually.of_forall fun J W hW a ha hl => ⟨W, hW, sameWall_refl W, ha, hl⟩
  · intro J W V a hWV
    constructor
    · rintro ⟨X, hX, hWX, ha, hl⟩
      exact ⟨X, hX, sameWall_trans (sameWall_symm hWV) hWX, ha, hl⟩
    · rintro ⟨X, hX, hVX, ha, hl⟩
      exact ⟨X, hX, sameWall_trans hWV hVX, ha, hl⟩

def markedArcCode (x : Wall × ArcData) : ST3.Loop × ArcData := (x.1.loop, x.2)

theorem measurable_markedArcCode : Measurable markedArcCode :=
  (measurable_wallLoop.comp measurable_fst).prodMk measurable_snd

def markedArcCodeIntensity (p : Bool) (B : Window) :
    Kernel AuxiliaryField (ST3.Loop × ArcData) :=
  (markedArcIntensity p B).map markedArcCode

theorem markedArcCode_countable {B : Window} {S : WallSystem} {p : Bool}
    (he : ArcEnumerator B (arcEnumeration B)) (hS : ValidSystem p S) :
    {x : ST3.Loop × ArcData | ∃ W, Occurs S W ∧ x.1 = W.loop ∧
      ProperArc B W x.2.arc ∧ x.2.level = W.level}.Countable := by
  apply (countable_range (fun n : ℕ × ℕ =>
    ((selectedWall S n.1).loop, arcAt B (selectedWall S n.1) n.2))).mono
  rintro ⟨L, a⟩ ⟨W, ⟨i, hi⟩, hL, ha, hl⟩
  obtain ⟨n, hn⟩ := (he.2 W (hS.1 W ⟨i, hi⟩).1).1 a.arc |>.mp ha
  refine ⟨(i, n), ?_⟩
  cases a
  simp_all [arcAt, selectedWall]

/-- Every observed component with its physical parent gives a positive code atom. -/
theorem markedArcCodeIntensity_positive (hb : S10.U6_1b) (hh : S10.U6_1h) (hl : S10.L6_2)
    (p : Bool) (B : Window) (hB : CoordinateBall B) :
    ∀ᵐ J ∂auxiliaryLaw, ∀ W, Occurs (walls p J) W → ∀ a : ArcData,
      ProperArc B W a.arc → a.level = W.level →
        markedArcCodeIntensity p B J {(W.loop, a)} ≠ 0 := by
  let := P12.loop_secondCountable
  let := P12.loop_complete
  let := P206.arc_standardBorel
  let : IsSFiniteKernel (markedArcIntensity p B) := (hl.1 p B hB).2.2.2.1.1
  let : IsSFiniteKernel (markedArcCodeIntensity p B) := by
    unfold markedArcCodeIntensity
    infer_instance
  have hc : ∀ᵐ J ∂auxiliaryLaw, ∀ᵐ x ∂markedArcCodeIntensity p B J,
      ∃ W, Occurs (walls p J) W ∧ x.1 = W.loop ∧
        ProperArc B W x.2.arc ∧ x.2.level = W.level := by
    filter_upwards [markedArcIntensity_matches_of hb hh hl p B hB, (hh p).1.2.2]
      with J hJ hvalid
    rw [markedArcCodeIntensity, Kernel.map_apply _ measurable_markedArcCode]
    apply (ae_map_iff measurable_markedArcCode.aemeasurable
      (markedArcCode_countable (hl.1 p B hB).1 hvalid).measurableSet).mpr
    filter_upwards [hJ] with x hx
    obtain ⟨W, hW, hsame, ha, hl⟩ := hx
    exact ⟨W, hW, hsame.1, ha, hl⟩
  have ha : ∀ᵐ x ∂auxiliaryLaw.compProd (markedArcIntensity p B),
      markedArcCodeIntensity p B x.1 {markedArcCode x.2} ≠ 0 := by
    apply Measure.ae_compProd_of_ae_ae
      (measurableSet_eq_fun
        ((measurable_kernel_atom (markedArcCodeIntensity p B)).comp
          (measurable_fst.prodMk (measurable_markedArcCode.comp measurable_snd)))
        measurable_const).compl
    filter_upwards [hc, (hh p).1.2.2] with J hJ hvalid
    have hpos := ae_atom_ne_zero_of_countable _
      (markedArcCode_countable (hl.1 p B hB).1 hvalid) hJ
    change ∀ᵐ x ∂markedArcIntensity p B J,
      markedArcCodeIntensity p B J {markedArcCode x} ≠ 0
    rw [markedArcCodeIntensity, Kernel.map_apply _ measurable_markedArcCode] at hpos ⊢
    exact ae_of_ae_map measurable_markedArcCode.aemeasurable hpos
  exact (ae_markedArcIntensity_iff hb hh hl p B hB _
    (fun _ _ _ _ h => by simp only [h.1])).mp ha

end CriticalFK.P208
