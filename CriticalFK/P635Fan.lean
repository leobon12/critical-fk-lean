import CriticalFK.S50Statements1
import CriticalFK.P437Cut

/-! P635: measurability of the observations in the middle-disk statement. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set IGBlueprint MoT
open MoT.S13R3 (GC meas_GC)
open scoped Classical

namespace CriticalFK.P635
open S41 (Cut)

/-- Both chains admit a Borel extension from the set of simple half-plane
chords. This avoids making any measurability assertion at junk curves. -/
theorem exists_measurable_sides :
    ∃ f : Cut → Chain (Bead 2) × Chain (Bead 2), Measurable f ∧
      ∀ p : Cut, p.2 ∈ GC → f p = p.sides 2 := by
  let G : Set (Fin 1 → Curve) := {c | c 0 ∈ GC}
  have hG : MeasurableSet G := (measurable_pi_apply 0) meas_GC
  have hD : MeasurableSet {d : P437.D1 | d.2 ∈ G} := measurable_snd hG
  have hs := fun i => S13C2.measurable_sector 2 hG
    (fun c hc i => P437.goodW hc i) i
  have hr : ∀ z : {d : P437.D1 // d.2 ∈ G},
      S13C0.Labelled (RawChain.single z.1) ∧
      ∀ j l h c, RawChain.single z.1 j = some (l, h, c) → c ∈ G := by
    intro z
    refine ⟨S13C0.labelled_single _, fun j l h c e => ?_⟩
    obtain ⟨-, e'⟩ := S13C0.single_eq e
    have hz := z.2
    rwa [e'] at hz
  have hm : Measurable fun z : {d : P437.D1 // d.2 ∈ G} =>
      (⟨RawChain.single z.1, hr z⟩ :
        {r : RawChain P437.D1 // S13C0.Labelled r ∧
          ∀ j l h c, r j = some (l, h, c) → c ∈ G}) :=
    (RawChain.measurable_single.comp measurable_subtype_coe).subtype_mk
  have hsd : Measurable fun z : {d : P437.D1 // d.2 ∈ G} => P437.sd z.1 :=
    ((hs 0).comp hm).prodMk ((hs 1).comp hm)
  obtain ⟨f, hf, he⟩ := (MeasurableEmbedding.subtype_coe hD).exists_measurable_extend
    hsd (fun _ => inferInstance)
  refine ⟨f ∘ P437.uu, hf.comp P437.meas_uu, fun p hp => ?_⟩
  exact congrFun he ⟨P437.uu p, hp⟩

/-- The sides of an almost surely simple chord are almost everywhere
measurable on its original sample space. -/
theorem aemeasurable_sides {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → Cut} (hX : AEMeasurable X P) (hg : ∀ᵐ ω ∂P, (X ω).2 ∈ GC) :
    AEMeasurable (fun ω => (X ω).sides 2) P := by
  obtain ⟨f, hf, he⟩ := exists_measurable_sides
  exact (hf.comp_aemeasurable hX).congr (hg.mono fun ω hω => he (X ω) hω)

theorem view_goodChord {x : ST2.State} {l r k : Curve} {c : Cut}
    (h : S50.View x l r k c) : c.2 ∈ GC := by
  obtain ⟨U, f, _, _, _, hc, hs, _⟩ := h
  exact ⟨hs, hc⟩

theorem aemeasurable_first_last {J : Measure S08.CutRecord} {P : Measure S50.Fan}
    (hP : S50.IsFan J P) :
    AEMeasurable S50.Fan.first P ∧ AEMeasurable S50.Fan.last P := by
  have h1 : Measurable S50.Fan.one := by unfold S50.Fan.one; fun_prop
  have h2 : Measurable S50.Fan.two := by unfold S50.Fan.two; fun_prop
  have g1 : ∀ᵐ y ∂P, y.one.2 ∈ GC := hP.valid.mono fun y hy => by
    obtain ⟨ξ, η, h, _⟩ := hy.2
    exact view_goodChord h
  have g2 : ∀ᵐ y ∂P, y.two.2 ∈ GC := hP.valid.mono fun y hy => by
    obtain ⟨ξ, η, _, h, _⟩ := hy.2
    exact view_goodChord h
  exact ⟨(aemeasurable_sides h1.aemeasurable g1).fst,
    (aemeasurable_sides h2.aemeasurable g2).snd⟩

/-- All three measurability clauses in the target follow already from the
definition of a fan; only the integral identity remains to be proved. -/
theorem mid_observations_measurable {J : Measure S08.CutRecord} {P : Measure S50.Fan}
    (hP : S50.IsFan J P) :
    AEMeasurable (fun y => (Bead.of 2 y.mid.1, y.first, y.last)) P ∧
    AEMeasurable (fun y => y.mid.2) P ∧
    AEMeasurable (fun _ : Bead 2 × Chain (Bead 2) × Chain (Bead 2) => S41.trunkLaw 2)
      (P.map fun y => (Bead.of 2 y.mid.1, y.first, y.last)) := by
  obtain ⟨h1, h2⟩ := aemeasurable_first_last hP
  have hm : Measurable S50.Fan.mid := by unfold S50.Fan.mid; fun_prop
  exact ⟨((Bead.measurable_of 2).comp hm.fst).aemeasurable.prodMk (h1.prodMk h2),
    hm.snd.aemeasurable, measurable_const.aemeasurable⟩

end CriticalFK.P635

#print axioms CriticalFK.P635.exists_measurable_sides
#print axioms CriticalFK.P635.aemeasurable_first_last
#print axioms CriticalFK.P635.mid_observations_measurable
