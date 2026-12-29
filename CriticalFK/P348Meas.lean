import CriticalFK.P348Run
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.Floor

/-! P348: the states of the walk as a measurable space; all functions of the recursion are measurable. -/
noncomputable section
open MeasureTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P348

def St.tup (s : St) : ℝ × ℝ × ℕ × ℕ × Prop := (s.x, s.p, s.l, s.a, s.fr)

instance : MeasurableSpace St := MeasurableSpace.comap St.tup inferInstance

theorem St.measurable_tup : Measurable St.tup := comap_measurable _

theorem St.measurable_mk {X : Type*} [MeasurableSpace X] {f : X → St} (h1 : Measurable fun x => (f x).x) (h2 : Measurable fun x => (f x).p)
    (h3 : Measurable fun x => (f x).l) (h4 : Measurable fun x => (f x).a) (h5 : Measurable fun x => (f x).fr) : Measurable f :=
  measurable_comap_iff.2 (h1.prodMk (h2.prodMk (h3.prodMk (h4.prodMk h5))))

theorem St.measurable_x : Measurable St.x := measurable_fst.comp St.measurable_tup
theorem St.measurable_p : Measurable St.p := (measurable_fst.comp measurable_snd).comp St.measurable_tup
theorem St.measurable_l : Measurable St.l := (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp St.measurable_tup
theorem St.measurable_a : Measurable St.a :=
  (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp St.measurable_tup
theorem St.measurable_fr : Measurable St.fr :=
  (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))).comp St.measurable_tup

namespace Par
variable (P : Par) {X : Type*} [MeasurableSpace X] {s : X → St} {ξ Y : X → ℝ} {φ : X → Prop}

theorem meas_d (hs : Measurable s) : Measurable fun x => P.d (s x) := by
  have h1 : Measurable fun x => ((s x).l : ℝ) := measurable_from_nat.comp (St.measurable_l.comp hs)
  exact ((h1.const_mul P.w).const_add P.u0).sub (St.measurable_x.comp hs)

theorem set_fr (hs : Measurable s) : MeasurableSet {x | (s x).fr} := measurableSet_setOf.2 (St.measurable_fr.comp hs)

theorem set_n (hs : Measurable s) : MeasurableSet {x | P.n ≤ (s x).l} := (St.measurable_l.comp hs) (measurableSet_Ici (a := P.n))

theorem meas_e (hs : Measurable s) (hY : Measurable Y) : Measurable fun x => P.e (s x) (Y x) :=
  ((St.measurable_p.comp hs).add hY).const_mul P.C0

theorem meas_next (hs : Measurable s) (hξ : Measurable ξ) (hY : Measurable Y) : Measurable fun x => P.next (s x) (ξ x) (Y x) := by
  have hd := P.meas_d hs
  have hx := St.measurable_x.comp hs
  have hp := St.measurable_p.comp hs
  have hl := St.measurable_l.comp hs
  have ha := St.measurable_a.comp hs
  have hc : MeasurableSet {x | P.d (s x) ≤ ξ x} := measurableSet_le hd hξ
  unfold next
  refine Measurable.ite hc ?_ ?_
  · refine St.measurable_mk (hx.add hξ) ((hp.div_const 2).add hY) ?_ measurable_const ?_
    · exact (hl.add_const 1).add (Nat.measurable_floor.comp ((hξ.sub hd).div_const P.w))
    · exact measurableSet_setOf.1 (measurableSet_lt (hξ.sub hd) measurable_const)
  · exact St.measurable_mk (hx.add hξ) ((hp.div_const 2).add hY) hl (ha.add_const 1) measurable_const

theorem meas_ch (hs : Measurable s) (hξ : Measurable ξ) (hY : Measurable Y) (hφ : MeasurableSet {x | φ x}) :
    Measurable fun x => P.ch (s x) (ξ x) (Y x) (φ x) := by
  have hd := P.meas_d hs
  have he := P.meas_e hs hY
  have hfr := set_fr hs
  have hb : MeasurableSet {x | P.big (s x) (Y x)} :=
    (hfr.inter (measurableSet_lt measurable_const he)).union (measurableSet_le ((hd.add_const _)) he)
  have ha : MeasurableSet {x | P.L < (s x).a + 1} := ((St.measurable_a.comp hs).add_const 1) (measurableSet_Ioi (a := P.L))
  unfold ch
  refine Measurable.ite (P.set_n hs) measurable_const ?_
  refine (((Measurable.ite hb ((he.div_const _).const_add 2) measurable_const).add
    (Measurable.ite (measurableSet_le measurable_const (hξ.sub hd)) ((hξ.div_const _).const_add 2) measurable_const)).add
    (Measurable.ite ((measurableSet_le hd hξ).inter ha) measurable_const measurable_const)).add
    (Measurable.ite (hfr.inter hφ) measurable_const measurable_const)

theorem meas_pf (hs : Measurable s) (hξ : Measurable ξ) : Measurable fun x => P.pf (s x) (ξ x) := by
  unfold pf
  exact Measurable.ite ((P.set_n hs).union (measurableSet_lt hξ (P.meas_d hs))) measurable_const measurable_const

theorem meas_V (hs : Measurable s) : Measurable fun x => P.V (s x) := by
  have hd := P.meas_d hs
  have ha : Measurable fun x => ((s x).a : ℝ) := measurable_from_nat.comp (St.measurable_a.comp hs)
  have hq : Measurable fun x => P.k0 * √(P.c + P.d (s x)) := ((hd.const_add _).sqrt).const_mul _
  have h1 : Measurable fun x => P.G1 (P.d (s x)) (s x).a := measurable_const.min (hq.add ((ha.const_mul _).div_const _))
  unfold V
  refine Measurable.ite (P.set_n hs) measurable_const ?_
  exact (((h1.const_add 1).add hq).add (Measurable.ite (set_fr hs) measurable_const measurable_const)).add
    (((((St.measurable_p.comp hs).const_mul _).sub hd).exp).const_mul _)

/-- The potential is at least one. -/
theorem one_le_V {P : Par} (h : P.Ok) (s : St) : 1 ≤ P.V s := by
  unfold V
  have := G1_nonneg h (P.d s) s.a; have := G2_nonneg h (P.d s); have := h.f.1; have := mul_pos h.K.1 (Real.exp_pos (P.θ * s.p - P.d s))
  split_ifs <;> linarith

end Par
end CriticalFK.P348
