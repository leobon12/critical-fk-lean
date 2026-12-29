import CriticalFK.P1830Plan
import CriticalFK.P1828Main
import CriticalFK.P170Nest
import CriticalFK.P170Count

/-! P1839: the formula which reads the blue side of a loop from the label. The most even loop m is unique and its sides have
different areas; the number in the label is the area of its blue side. The blue side of every other loop follows from the parity of the
number of loops which separate it from m. The formula is Borel (`colour_measurable`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1839
open I01 P704 P1830 ST3

/-- The loop L lies in the bounded side of K. -/
def In (K L : Loop) : Prop := L.trace ⊆ S08.sideDomain K false

/-- Area of a side of a loop, for the area of the label. -/
def sideOf (v : Label) (L : Loop) (s : Bool) : ℝ := S08.sideArea (v.1.1.1, L, s)

def present (v : Label) (n : ℕ) : Prop := S07.loopEnumerator v.1.1.2 n ≠ none

def loopNo (v : Label) (n : ℕ) : Loop := P493.enumLoop v.1.1.2 n

/-- The loop number n cuts the area more evenly than all others. -/
def Main (v : Label) (n : ℕ) : Prop := present v n ∧ ∀ k, present v k → loopNo v k ≠ loopNo v n →
  P1828.even (sideOf v (loopNo v k) false) < P1828.even (sideOf v (loopNo v n) false)

/-- The loop number k separates the loop l from the loop number n. -/
def Cut (v : Label) (l : Loop) (n k : ℕ) : Prop := present v k ∧ loopNo v k ≠ l ∧ loopNo v k ≠ loopNo v n ∧
  ¬ (In (loopNo v k) l ↔ In (loopNo v k) (loopNo v n))

/-- The number of the separating loops is even. -/
def EvenCut (v : Label) (l : Loop) (n : ℕ) : Prop := ∃ F : Finset ℕ, Even F.card ∧ ∀ k, k ∈ F ↔ Cut v l n k

/-- The unbounded side of l is blue. -/
def Outside (v : Label) (l : Loop) : Prop := ∃ (n : ℕ) (s : Bool), Main v n ∧ sideOf v (loopNo v n) s = v.2 ∧
  ((l = loopNo v n ∧ s = true) ∨ (l ≠ loopNo v n ∧
    (EvenCut v l n ↔ ((In (loopNo v n) l ↔ s = false) ↔ ¬ In l (loopNo v n)))))

def colour (p : Label × Loop) : Bool := decide (Outside p.1 p.2)

/-! Measurability. -/
section Borel
variable {X : Type*} [MeasurableSpace X]

theorem and' {p q : X → Prop} (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) : MeasurableSet {x | p x ∧ q x} := hp.inter hq
theorem or' {p q : X → Prop} (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) : MeasurableSet {x | p x ∨ q x} := hp.union hq
theorem not' {p : X → Prop} (hp : MeasurableSet {x | p x}) : MeasurableSet {x | ¬ p x} := hp.compl
theorem iff' {p q : X → Prop} (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) : MeasurableSet {x | p x ↔ q x} := by
  have : {x | p x ↔ q x} = {x | (p x ∧ q x) ∨ (¬ p x ∧ ¬ q x)} := by ext x; simp only [mem_ofPred_eq]; tauto
  rw [this]
  exact or' (and' hp hq) (and' (not' hp) (not' hq))

local instance : PolishSpace Loop := loop_polish

theorem in_measurable {K L : X → Loop} (hK : Measurable K) (hL : Measurable L) : MeasurableSet {x | In (K x) (L x)} :=
  (hK.prodMk hL) P170.measurableSet_insidePairs

theorem loops_measurable : Measurable fun v : Label => v.1.1.2 := measurable_fst.fst.snd

theorem no_measurable (n : ℕ) : Measurable fun v : Label => loopNo v n := (P493.measurable_enumLoop n).comp loops_measurable

theorem present_measurable (n : ℕ) : MeasurableSet {v : Label | present v n} :=
  loops_measurable (P493.measurableSet_enum_present n)

theorem side_measurable (n : ℕ) (s : Bool) : Measurable fun v : Label => sideOf v (loopNo v n) s :=
  P170.measurable_sideArea.comp (measurable_fst.fst.fst.prodMk ((no_measurable n).prodMk measurable_const))

theorem main_measurable (n : ℕ) : MeasurableSet {v : Label | Main v n} := by
  have he : Measurable P1828.even := measurable_id.min (measurable_const.sub measurable_id)
  refine and' (present_measurable n) (P493.measurable_all fun k => ?_)
  have h1 : MeasurableSet {v : Label | loopNo v k = loopNo v n} := measurableSet_eq_fun (no_measurable k) (no_measurable n)
  have h2 : MeasurableSet {v : Label | P1828.even (sideOf v (loopNo v k) false) < P1828.even (sideOf v (loopNo v n) false)} :=
    measurableSet_lt (he.comp (side_measurable k false)) (he.comp (side_measurable n false))
  have : {v : Label | present v k → loopNo v k ≠ loopNo v n →
      P1828.even (sideOf v (loopNo v k) false) < P1828.even (sideOf v (loopNo v n) false)} =
      {v | ¬ present v k ∨ (loopNo v k = loopNo v n ∨ P1828.even (sideOf v (loopNo v k) false) < P1828.even (sideOf v (loopNo v n) false))} := by
    ext v; simp only [mem_ofPred_eq]; tauto
  rw [this]
  exact or' (not' (present_measurable k)) (or' h1 h2)

theorem colour_measurable : Measurable colour := by
  have a (n : ℕ) : Measurable fun p : Label × Loop => loopNo p.1 n := (no_measurable n).comp measurable_fst
  have cut (n k : ℕ) : MeasurableSet {p : Label × Loop | Cut p.1 p.2 n k} :=
    and' (measurable_fst (present_measurable k)) (and' (not' (measurableSet_eq_fun (a k) measurable_snd))
      (and' (not' (measurableSet_eq_fun (a k) (a n))) (not' (iff' (in_measurable (a k) measurable_snd) (in_measurable (a k) (a n))))))
  have ev (n : ℕ) : MeasurableSet {p : Label × Loop | EvenCut p.1 p.2 n} :=
    P493.measurable_ex fun F => and' (MeasurableSet.const _) (P493.measurable_all fun k => iff' (MeasurableSet.const _) (cut n k))
  have h : MeasurableSet {p : Label × Loop | Outside p.1 p.2} := by
    refine P493.measurable_ex fun n => P493.measurable_ex fun s => and' (measurable_fst (main_measurable n)) (and'
      (measurableSet_eq_fun ((side_measurable n s).comp measurable_fst) measurable_fst.snd) (or'
        (and' (measurableSet_eq_fun measurable_snd (a n)) (MeasurableSet.const _))
        (and' (not' (measurableSet_eq_fun measurable_snd (a n))) (iff' (ev n) (iff' (iff' (in_measurable (a n) measurable_snd)
          (MeasurableSet.const _)) (not' (in_measurable measurable_snd (a n))))))))
  refine measurable_to_bool ?_
  convert h using 1
  ext p
  simp [colour]

end Borel
end CriticalFK.P1839
