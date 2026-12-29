import CriticalFK.P2185Law
import CriticalFK.P1680Elim
import Mathlib.Algebra.MvPolynomial.Cardinal

/-! P2187, probability: **the start of a side is new.** The length of the left side of a caller at its start is no integer polynomial of what is known above it: infima of the paths of the strict
ancestors between cuts, source numbers, the length of the rim, and the marks (`start_new`). So the target of a caller is at no marked place which was there before. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2187
open S08 S07 I01 P598 P1645 P1680
open P1153 (path tot)

/-- Names of the known numbers. -/
abbrev Atom := (ℕ × F14.Side × MosaicTime × MosaicTime) ⊕ (ℕ ⊕ (Bool ⊕ MosaicTime))

/-- The known numbers above a caller; x is its source number. -/
def atom (h : ℕ) (m : MosaicMarks) {n : ℕ} (U : P1680.Up n) (x : ℝ) : Atom → ℝ
  | .inl (i,s,t,t') => limLow h m (exW U i) s t t'
  | .inr (.inl i) => exX U i
  | .inr (.inr (.inl b)) => if b then x else U.2.2
  | .inr (.inr (.inr t)) => mosaicTime m t

instance side_countable : Countable F14.Side := Function.Injective.countable (f := fun s : F14.Side => decide (s = .left)) fun a b => by cases a <;> cases b <;> simp

instance poly_countable : Countable (MvPolynomial Atom ℤ) := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine MvPolynomial.cardinalMk_le_max.trans ?_
  simp

/-- The values of the polynomials. -/
def polyVal (h : ℕ) (m : MosaicMarks) {n : ℕ} (U : P1680.Up n) (x : ℝ) (P : MvPolynomial Atom ℤ) : ℝ := MvPolynomial.aeval (atom h m U x) P

theorem poly_meas (hM : LowMeasurable) {X : Type} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {n : ℕ} {m : X → MosaicMarks} {U : X → P1680.Up n} {y : X → ℝ}
    (hm : AEMeasurable m μ) (hU : AEMeasurable U μ) (hy : AEMeasurable y μ) (h : ℕ) (P : MvPolynomial Atom ℤ) : AEMeasurable (fun z => polyVal h (m z) (U z) (y z) P) μ := by
  unfold polyVal
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.aeval_X]
    refine hp.mul ?_
    rcases i with ⟨i,s,t,t'⟩ | i | b | t
    · exact low_meas hM hm ((exW_meas i).comp_aemeasurable hU) h s t t'
    · exact (exX_meas i).comp_aemeasurable hU
    · cases b
      · exact hU.snd.snd
      · exact hy
    · exact (P532.mosaicTime_measurable t).comp_aemeasurable hm

/-- **The left side is new at its start**, one address. -/
theorem start_ae (hJ : P2185.JumpLaw) (hL : ChainLaw) (hM : LowMeasurable) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} [IsProbabilityMeasure p.law]
    (hp : P965.Extraction p) (hm : HasMosaicLimits p) (h : ℕ) (s : Bool) (b : List ℕ) (P : MvPolynomial Atom ℤ) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, 0 < (above (p.limit z.1) s b).2.2 → sideVal (pathAt (p.limit z.1) (S48.sideAddress s b)) .left 0 ≠
      polyVal h z.2 (above (p.limit z.1) s b) ((p.limit z.1).sources (Encodable.encode (S48.sideAddress s b))) P := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hL Ω p hp hm s b
  have fm : SFinite mosaicMarkLaw := by have := P657.seeds_probability; unfold mosaicMarkLaw; infer_instance
  have bad : NullMeasurableSet {z : Ω × MosaicMarks | 0 < (above (p.limit z.1) s b).2.2 ∧ sideVal (pathAt (p.limit z.1) (S48.sideAddress s b)) .left 0 =
      polyVal h z.2 (above (p.limit z.1) s b) ((p.limit z.1).sources (Encodable.encode (S48.sideAddress s b))) P} (p.law.prod mosaicMarkLaw) := by
    have b1 : AEMeasurable (fun z : Ω × MosaicMarks => above (p.limit z.1) s b) (p.law.prod mosaicMarkLaw) := a1.comp_fst
    exact (nullMeasurableSet_lt aemeasurable_const b1.snd.snd).inter
      (nullMeasurableSet_eq_fun (at_meas a3.comp_fst 0 (ix .left)) (poly_meas hM measurable_snd.aemeasurable b1 a2.comp_fst h P))
  have sw : Measure.QuasiMeasurePreserving Prod.swap (mosaicMarkLaw.prod p.law) (p.law.prod mosaicMarkLaw) := ⟨measurable_swap, by rw [Measure.prod_swap]⟩
  have sw' : Measure.QuasiMeasurePreserving Prod.swap (p.law.prod mosaicMarkLaw) (mosaicMarkLaw.prod p.law) := ⟨measurable_swap, by rw [Measure.prod_swap]⟩
  have key := P1644.ae_swap (bad.preimage sw) (.of_forall fun m => ?_)
  · exact (sw'.ae key).mono fun z hz h1 h2 => hz ⟨h1, h2⟩
  have k := P2185.lift hL hp hm s b (B := {y | 0 < y.1.1.2.2 ∧ sideVal y.2 .left 0 = polyVal h m y.1.1 y.1.2 P}) (fun μ _ =>
    (nullMeasurableSet_lt aemeasurable_const measurable_fst.fst.snd.snd.aemeasurable).inter
      (nullMeasurableSet_eq_fun (at_meas measurable_snd.aemeasurable 0 (ix .left)) (poly_meas hM aemeasurable_const measurable_fst.fst.aemeasurable measurable_fst.snd.aemeasurable h P)))
    (.of_forall fun r => ?_)
  · exact k
  · by_cases hl : 0 < r.1.2.2
    · filter_upwards [hJ _ hl {polyVal h m r.1 r.2 P} (measurableSet_singleton _) (measure_singleton _)] with v hv hn
      exact (hv .left).1 hn.2
    · exact .of_forall fun v hv => hl hv.1

/-- **The left side of every caller is new at its start.** -/
theorem start_new (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} [IsProbabilityMeasure p.law]
    (hJ : P2185.JumpLaw) (hp : P965.Extraction p) (hm : HasMosaicLimits p) (h : ℕ) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ∀ (s : Bool) (b : List ℕ), 0 < (above (p.limit z.1) s b).2.2 →
      sideVal (pathAt (p.limit z.1) (S48.sideAddress s b)) .left 0 ∉
        Subring.closure (range (atom h z.2 (above (p.limit z.1) s b) ((p.limit z.1).sources (Encodable.encode (S48.sideAddress s b))))) := by
  have := ae_all_iff.2 fun s => ae_all_iff.2 fun b => ae_all_iff.2 fun P => start_ae hJ (P1679.Gap6_of hT hF P1678.Gap5_of) P1675.Gap2_of hp hm h s b P
  filter_upwards [this] with z hz s b hl hn
  have e : Subring.closure (range (atom h z.2 (above (p.limit z.1) s b) ((p.limit z.1).sources (Encodable.encode (S48.sideAddress s b))))) =
      (MvPolynomial.aeval (R := ℤ) (atom h z.2 (above (p.limit z.1) s b) ((p.limit z.1).sources (Encodable.encode (S48.sideAddress s b))))).range.toSubring := by
    rw [← Algebra.adjoin_range_eq_range_aeval, Algebra.adjoin_int]; rfl
  rw [e] at hn
  obtain ⟨P, hP⟩ := hn
  exact hz s b P hl hP.symm

end CriticalFK.P2187
