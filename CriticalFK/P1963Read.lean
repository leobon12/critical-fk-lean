import CriticalFK.P1963Push
import CriticalFK.P202SideWindow
import CriticalFK.P781Sets

/-! P1963, part 5: **the field of a side, on finite unions of rational balls, is a Borel function of loop, flag, chart and the field of the disk**
(`exists_read`); and it is fixed by these parts (`ext_fb`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open MoT hiding Q
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal
open scoped ENNReal Classical
namespace CriticalFK.P1963
open S08 S10 S11 P223 P227 P1942
open ST3 (Loop)

/-- A wall with the loop L whose left side is the side of infinity. -/
def wallOf (L : Loop) : S10.Wall := ⟨L, pole, 0⟩
def sd (c : Bool) : Side := if c then .left else .right

theorem side_wallOf (L : Loop) (c : Bool) : (wallOf L).side (sd c) = sideDomain L c := by
  cases c
  · show L.traceᶜ \ connectedComponentIn L.traceᶜ pole = (L.trace ∪ connectedComponentIn L.traceᶜ pole)ᶜ
    rw [compl_union]; rfl
  · rfl

theorem wallOf_valid {L : Loop} (h : L.IsSimple) (hp : pole ∉ L.trace) : (wallOf L).Valid := ⟨h, hp⟩

theorem window_wallOf (L : Loop) (c : Bool) : sideWindow (wallOf L) (sd c) = sideWin L c := by
  unfold sideWindow sideWin; rw [side_wallOf]

/-- The finite union F lies in the side, with its closure. -/
def Adm (F : Finset (ℕ × ℕ)) : Set (Loop × Bool) := {l | P202.kb F ⊆ points (P202.sw (sd l.2) (wallOf l.1))}

theorem wallOf_measurable : Measurable wallOf :=
  P206.measurable_wallDecode.comp (measurable_id.prodMk (measurable_const.prodMk measurable_const))

theorem adm_measurable (F : Finset (ℕ × ℕ)) : MeasurableSet (Adm F) := by
  have h : ∀ c, MeasurableSet {L : Loop | P202.kb F ⊆ points (P202.sw (sd c) (wallOf L))} := fun c =>
    wallOf_measurable (P202.measurableSet_sub_sw (sd c) (P202.isCompact_kb F))
  have e : Adm F = ({l : Loop × Bool | l.2 = true} ∩ Prod.fst ⁻¹' {L : Loop | P202.kb F ⊆ points (P202.sw (sd true) (wallOf L))}) ∪
      ({l : Loop × Bool | l.2 = false} ∩ Prod.fst ⁻¹' {L : Loop | P202.kb F ⊆ points (P202.sw (sd false) (wallOf L))}) := by
    ext ⟨L, c⟩; cases c <;> simp [Adm]
  rw [e]
  exact ((measurable_snd (measurableSet_singleton true)).inter (measurable_fst (h true))).union
    ((measurable_snd (measurableSet_singleton false)).inter (measurable_fst (h false)))

theorem adm_iff {F : Finset (ℕ × ℕ)} {L : Loop} (h : L.IsSimple) (hp : pole ∉ L.trace) (c : Bool) :
    (L,c) ∈ Adm F ↔ P202.kb F ⊆ points (sideWin L c) := by
  unfold Adm
  rw [mem_ofPred_eq, P202.sw_eq (wallOf_valid h hp), window_wallOf]

/-- A field is fixed by its restrictions to finite unions of rational balls. -/
theorem ext_fb {D : Window} {S T : Fld D} (h : ∀ F, P202.kb F ⊆ points D → restrictField (P202.fb F) S = restrictField (P202.fb F) T) : S = T := by
  refine S03S2.fext fun φ => ?_
  obtain ⟨F, hF, hFD⟩ := P202.exists_fb φ.hasCompactSupport.isCompact D.isOpen φ.tsupport_subset
  have hle : P202.fb F ≤ D := (P202.fb_sub_kb F).trans hFD
  let ψ : Test (P202.fb F) := ⟨φ, φ.contDiff, φ.hasCompactSupport, hF⟩
  have h1 := congrArg (fun h : Fld (P202.fb F) => h ψ) (h F hFD)
  rw [S03F1.restrict_eval hle, S03F1.restrict_eval hle] at h1
  rwa [show asTest D (ψ : ℂ → ℝ) = φ from P231.asTest_of φ fun _ => rfl] at h1

/-- The inverse of the chart, at a finite point of its image. -/
theorem inverse_meas (E : Set ((Loop × Bool) × SphereClosureMap)) (w : ℂ)
    (h : ∀ x ∈ E, InjOn (qOf x.2).embed cB ∧ pt w ∈ (qOf x.2).embed '' cB) :
    Measurable fun x : E => (qOf x.1.2).inverse (pt w) := by
  have : CompactSpace S07.ClosedDisk := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  refine measurable_of_isClosed fun C hC => ?_
  have hK : IsClosed {p : SphereClosureMap × S07.ClosedDisk | (p.2 : ℂ) ∈ C ∧ p.1 p.2 = pt w} :=
    (hC.preimage (continuous_subtype_val.comp continuous_snd)).inter (isClosed_eq continuous_eval continuous_const)
  have hP : IsClosed (Prod.fst '' {p : SphereClosureMap × S07.ClosedDisk | (p.2 : ℂ) ∈ C ∧ p.1 p.2 = pt w}) := isClosedMap_fst_of_compactSpace _ hK
  have m : Measurable fun x : E => x.1.2 := measurable_snd.comp measurable_subtype_coe
  convert m hP.measurableSet using 1
  ext x
  obtain ⟨hi, hw⟩ := h x.1 x.2
  have hm : (qOf x.1.2).inverse (pt w) ∈ cB := Function.invFunOn_mem hw
  have he : (qOf x.1.2).embed ((qOf x.1.2).inverse (pt w)) = pt w := Function.invFunOn_eq hw
  constructor
  · intro hx
    refine ⟨(x.1.2,⟨_, cB_eq.subset hm⟩), ⟨hx, ?_⟩, rfl⟩
    exact Eq.trans (congrArg x.1.2 (closedRetraction_of_mem ⟨_, cB_eq.subset hm⟩).symm) he
  · rintro ⟨⟨e, z⟩, ⟨z1, z2⟩, rfl⟩
    have h1 : (qOf x.1.2).embed z = pt w := (congrArg x.1.2 (closedRetraction_of_mem z)).trans z2
    show (qOf x.1.2).inverse (pt w) ∈ C
    rw [hi hm (cB_eq.superset z.2) (he.trans h1.symm)]
    exact z1

theorem glue {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {S : Set A} [∀ x, Decidable (x ∈ S)] (hS : MeasurableSet S) {f : B × S → C}
    (hf : Measurable f) (c : C) : Measurable fun p : A × B => if h : p.1 ∈ S then f (p.2,⟨p.1,h⟩) else c :=
  Measurable.dite (s := {p : A × B | p.1 ∈ S}) (f := fun p => f (p.1.2,⟨p.1.1,p.2⟩)) (g := fun _ => c)
    (hf.comp ((measurable_snd.comp measurable_subtype_coe).prodMk ((measurable_fst.comp measurable_subtype_coe).subtype_mk)))
    measurable_const (measurable_fst hS)

/-- Loops with a chart of one side. -/
structure Charted (x : (Loop × Bool) × SphereClosureMap) : Prop where
  simple : x.1.1.IsSimple
  planar : pole ∉ x.1.1.trace
  chart : OneChart (sideDomain x.1.1 x.1.2) x.2

theorem Charted.tame {x : (Loop × Bool) × SphereClosureMap} (h : Charted x) : P227.Tame (qOf x.2) (sideWin x.1.1 x.1.2) :=
  h.chart.tame (sides_at h.simple h.planar _) h.planar

theorem exists_read {E : Set ((Loop × Bool) × SphereClosureMap)} (mE : MeasurableSet E) (hE : ∀ x ∈ E, Charted x) (F : Finset (ℕ × ℕ)) :
    ∃ r : ((Loop × Bool) × SphereClosureMap) × Fld dWin → Fld (P202.fb F), Measurable r ∧ ∀ x ∈ E, ∀ k,
      (x.1 ∉ Adm F → r (x,k) = 0) ∧ (x.1 ∈ Adm F → ∀ T : Fld (sideWin x.1.1 x.1.2),
        restrictField (offPole (qOf x.2)) k = chg 0 (offPole (qOf x.2)) (qOf x.2).coord T → r (x,k) = restrictField (P202.fb F) T) := by
  let E' : Set ((Loop × Bool) × SphereClosureMap) := E ∩ Prod.fst ⁻¹' Adm F
  have mE' : MeasurableSet E' := mE.inter (measurable_fst (adm_measurable F))
  let g : E' → ℂ → ℂ := fun x w => (qOf x.1.2).inverse (pt w)
  have key : ∀ x : E', P202.fb F ≤ sideWin x.1.1.1 x.1.1.2 ∧ ∀ w ∈ points (P202.fb F), g x w ∈ points (offPole (qOf x.1.2)) ∧ (qOf x.1.2).coord (g x w) = w := by
    intro x
    have hx := hE _ x.2.1
    have h1 : P202.kb F ⊆ points (sideWin x.1.1.1 x.1.1.2) := (adm_iff hx.simple hx.planar _).1 x.2.2
    refine ⟨(P202.fb_sub_kb F).trans h1, fun w hw => ?_⟩
    have hf := hx.tame.fits
    obtain ⟨z, hz, e⟩ := hf.mem_iff.2 (h1 (P202.fb_sub_kb F hw))
    have h2 : g x w = z := by
      have hw' : pt w ∈ (qOf x.1.2).embed '' cB := ⟨z, D_cB hz, e⟩
      exact hf.2 (Function.invFunOn_mem hw') (D_cB hz) ((Function.invFunOn_eq hw').trans e.symm)
    rw [h2]
    refine ⟨P1864.mem_offPole.2 ⟨hz, by rw [e]; exact OnePoint.coe_ne_infty w⟩, ?_⟩
    unfold QuantumChart.coord; rw [e]; rfl
  have conf : ∀ x : E', Conf (g x) (P202.fb F) (offPole (qOf x.1.2)) := by
    intro x
    have hx := hE _ x.2.1
    have hb := coord_bij hx.tame.fits
    have hi := SupercriticalConformalCovariance.Reversal.inverse_conformal hb
    have e : EqOn (g x) (Function.invFunOn (qOf x.1.2).coord (offPole (qOf x.1.2) : Set ℂ)) (points (P202.fb F)) := fun w hw => by
      obtain ⟨a, b⟩ := (key x).2 w hw
      have hw' : w ∈ (qOf x.1.2).coord '' (offPole (qOf x.1.2) : Set ℂ) := ⟨_, a, b⟩
      exact hb.2.injOn a (Function.invFunOn_mem hw') (b.trans (Function.invFunOn_eq hw').symm)
    refine ⟨(hi.1.mono (key x).1).congr e, fun a ha b hb e' => ?_, fun w hw => ((key x).2 w hw).1⟩
    rw [← ((key x).2 a ha).2, ← ((key x).2 b hb).2, e']
  have hoff : ∀ q : QuantumChart, offPole q ≤ dWin := fun q z hz => by
    show z ∈ points dWin
    rw [P212.pD]; exact (P1864.mem_offPole.1 hz).1
  have m : Measurable fun p : Fld dWin × E' => pullAdd (P202.fb F) (g p.2) ((fun _ _ => (0 : ℝ)) p.2) p.1 := by
    refine Lib.N29_2.measurable_pullAdd_chartFamily g (fun _ _ => 0) (fun x => (conf x).diff) (fun x => (conf x).inj)
      (fun x w hw => hoff _ ((conf x).maps hw)) (fun w hw => ?_) (fun _ => continuousOn_const) fun _ _ => measurable_const
    refine inverse_meas E' w fun x hx => ⟨(hE _ hx.1).tame.fits.2, ?_⟩
    obtain ⟨z, hz, e⟩ := (hE _ hx.1).tame.fits.mem_iff.2 ((key ⟨x, hx⟩).1 hw)
    exact ⟨z, D_cB hz, e⟩
  refine ⟨fun p => if h : p.1 ∈ E' then pullAdd (P202.fb F) (g ⟨p.1, h⟩) (fun _ => 0) p.2 else 0,
    glue mE' (f := fun p => pullAdd (P202.fb F) (g p.2) (fun _ => 0) p.1) m 0, fun x hx k => ⟨fun hn => dite_eq_right fun h => hn h.2, fun ha T e => ?_⟩⟩
  · have hx' : x ∈ E' := ⟨hx, ha⟩
    have e1 : (if h : x ∈ E' then pullAdd (P202.fb F) (g ⟨x, h⟩) (fun _ => 0) k else 0) = chg 0 (P202.fb F) (g ⟨x, hx'⟩) k := by
      rw [dite_eq_left hx']; unfold chg; rw [corr_nil]
    have c := conf ⟨x, hx'⟩
    have hf := (hE _ hx).tame.fits
    refine e1.trans ?_
    rw [← S03S2.chg_rest 0 c (hoff _), e, chg_comp 0 (P231.coord_into hf) c, ← S03S2.chg_incl 0 (key ⟨x, hx'⟩).1]
    exact S03S2.chg_congr' 0 (fun w hw => ((key ⟨x, hx'⟩).2 w hw).2) _

end CriticalFK.P1963
#print axioms CriticalFK.P1963.exists_read
