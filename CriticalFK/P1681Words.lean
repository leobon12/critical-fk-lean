import CriticalFK.P1681Prob
import CriticalFK.P1645Defs
import CriticalFK.P1311Coords

/-! P1681: integer words in the side minima and the sources, and the lengths of the rings, as measurable readings of a sample and the marks. A
combination in which a mark cuts a ring, and nothing else reads this mark, does not vanish in the limit. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1681
open I01 S08 P965 P564

inductive Atom where
  | one
  | low (n : S12.Address) (t u : MosaicTime) (s : F14.Side)
  | source (n : S12.Address)
  deriving Countable

def Atom.num (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) : Atom → ℤ
  | .one => 1
  | .low n t u s => P965.low x n (requestStep x P (mosaicRequests h) m n t) (requestStep x P (mosaicRequests h) m n u) s
  | .source n => sourceAt x n

abbrev Word := List (ℤ × Atom)

def evalW (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (w : Word) : ℤ := (w.map fun a => a.1 * a.2.num x P h m).sum

/-- Number of outer bases of the ring which the request number `i` cuts. -/
def ringLen (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (i : ℕ) : ℕ :=
  match (mosaicRequests h)[i]? with
  | some (.central _ _) => palmBlue x
  | some (.chunk n _ _ _) => ((((mosaicTrace x n)[requestStep x P (mosaicRequests h) m n (.beforeJump i)]?).map fun e => P1311.runsOf e.step).getD []).length
  | _ => 0

/-! ## Measurability -/

/-- A chart code which reads one caller. -/
def oneChart (n : S12.Address) : FiniteChartCode := ⟨⟨Encodable.encode ([.terminal n .start] : MosaicRequests), []⟩, [], [], [], []⟩

theorem glue_one {B : Type} [MeasurableSpace B] (n : S12.Address) {f : PalmSample → MosaicMarks → B} (hf : ∀ x, Measurable (f x))
    (hc : ∀ (k : ℕ) (M : ST1.F (ST4.size k)) (t : ST1.Flag (ST4.size k)) (u v : Tape M), callerData M t n u = callerData M t n v →
      f (tapeAt M t u) = f (tapeAt M t v)) : Measurable fun z : PalmSample × MosaicMarks => f z.1 z.2 := by
  refine measurable_glue (sampleCode_measurable (oneChart n)) hf ?_
  rintro ⟨k, ⟨⟨M, a⟩, u⟩, t⟩ ⟨k', ⟨⟨M', a'⟩, u'⟩, t'⟩ he
  simp only [sampleCode, Sigma.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq, Sigma.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  simp only [heq_eq_eq, Prod.mk.injEq] at he
  obtain ⟨rfl, he⟩ := he
  have hd := data_of_tapeData (u := (a, u)) (v := (a', u')) he
  exact hc k M t (a, u) (a', u') (hd (.terminal n .start) (by simp [oneChart, mosaicRequests]))

theorem low_congr {k : ℕ} {M : ST1.F (ST4.size k)} {t : ST1.Flag (ST4.size k)} {u v : Tape M} {n : S12.Address}
    (h : callerData M t n u = callerData M t n v) (l r : ℕ) (s : F14.Side) : P965.low (tapeAt M t u) n l r s = P965.low (tapeAt M t v) n l r s := by
  have h1 : ∀ i, sideLen (tapeAt M t u) n i s = sideLen (tapeAt M t v) n i s := fun i =>
    congrArg (fun o : Option (PeelState (ST1.representative M)) => (o.map fun z : PeelState (ST1.representative M) => (z.frame.sideList s).length).getD 0)
      (mosaicState_congr h i)
  simp only [P965.low, h1]

theorem num_measurable (P : ℝ) (h : ℕ) (a : Atom) : Measurable fun z : PalmSample × MosaicMarks => a.num z.1 P h z.2 := by
  cases a with
  | one => exact measurable_const
  | low n t u s =>
    refine glue_one n (f := fun x m => Atom.num x P h m (.low n t u s)) (fun x => ?_) fun k M t' u' v' he => funext fun m => ?_
    · exact (measurable_of_countable fun q : ℕ × ℕ => (P965.low x n q.1 q.2 s : ℤ)).comp
        ((requestStep_measurable x P (mosaicRequests h) n t).prodMk (requestStep_measurable x P (mosaicRequests h) n u))
    · simp only [Atom.num, requestStep_congr he, low_congr he]
  | source n =>
    refine glue_one n (f := fun x m => Atom.num x P h m (.source n)) (fun x => measurable_const) fun k M t' u' v' he => funext fun m => ?_
    exact congrArg (fun o : Option (FanCaller (ST1.representative M)) => (o.map fun c => (c.sourceIndex : ℤ)).getD 0) (congrArg Prod.fst he)

theorem eval_measurable (P : ℝ) (h : ℕ) (w : Word) : Measurable fun z : PalmSample × MosaicMarks => evalW z.1 P h z.2 w := by
  induction w with
  | nil => exact measurable_const
  | cons a w ih =>
    simp only [evalW, List.map_cons, List.sum_cons]
    exact ((num_measurable P h a.2).const_mul a.1).add ih

theorem ringLen_measurable (P : ℝ) (h i : ℕ) : Measurable fun z : PalmSample × MosaicMarks => ringLen z.1 P h z.2 i := by
  unfold ringLen
  cases hr : (mosaicRequests h)[i]? with
  | none => exact measurable_const
  | some r =>
    cases r with
    | central a b => exact glue_one [] (f := fun x _ => palmBlue x) (fun x => measurable_const) fun k M t u v he => rfl
    | chunk n ε a b =>
      refine glue_one n (f := fun x m => ((((mosaicTrace x n)[requestStep x P (mosaicRequests h) m n (.beforeJump i)]?).map fun e => P1311.runsOf e.step).getD []).length)
        (fun x => ?_) fun k M t u v he => funext fun m => ?_
      · exact (measurable_of_countable fun q : ℕ => ((((mosaicTrace x n)[q]?).map fun e => P1311.runsOf e.step).getD []).length).comp
          (requestStep_measurable x P (mosaicRequests h) n (.beforeJump i))
      · simp only [requestStep_congr he]
        exact congrArg (fun q : List (PeelEvent (ST1.representative M)) =>
          (((q[requestStep (tapeAt M t v) P (mosaicRequests h) m n (.beforeJump i)]?).map
            fun e : PeelEvent (ST1.representative M) => P1311.runsOf e.step).getD []).length) (mosaicTrace_congr he)
    | _ => exact measurable_const

/-! ## What does not read mark number `k` -/

def Avoids (k : ℕ) (t : MosaicTime) : Prop := ∀ lo hi, t ≠ .mark lo hi k

def Atom.Avoids (k : ℕ) : Atom → Prop
  | .low _ t u _ => P1681.Avoids k t ∧ P1681.Avoids k u
  | _ => True

section unread
variable {k : ℕ} {u v : Seeds} (huv : ∀ q : SeedKey, q ≠ (4, [], k) → u q = v q) (r : List ℕ)
include huv

theorem time_unread {t} (ht : Avoids k t) : mosaicTime (u, r) t = mosaicTime (v, r) t := by
  cases t with
  | mark lo hi k' =>
    have : k' ≠ k := fun h => ht lo hi (by rw [h])
    simp only [mosaicTime]
    rw [huv _ fun h => this (by simpa using h)]
  | _ => rfl

theorem step_unread (x : PalmSample) (P : ℝ) (q : MosaicRequests) (n : S12.Address) {t} (ht : Avoids k t) :
    requestStep x P q (u, r) n t = requestStep x P q (v, r) n t := by
  cases t with
  | mark lo hi k' => simp only [requestStep, time_unread huv r ht]
  | _ => rfl

theorem eval_unread (x : PalmSample) (P : ℝ) (h : ℕ) {w : Word} (hw : ∀ a ∈ w, a.2.Avoids k) : evalW x P h (u, r) w = evalW x P h (v, r) w := by
  unfold evalW
  refine congrArg List.sum (List.map_congr_left fun a ha => ?_)
  have := hw a ha
  obtain ⟨e, a⟩ := a
  cases a with
  | low n t t' s => simp only [Atom.num, step_unread huv r x P _ n this.1, step_unread huv r x P _ n this.2]
  | _ => rfl

end unread

/-- The other terms of a combination, in the unit of the scale. -/
def rest (x : PalmSample) (P : ℝ) (h : ℕ) (m : MosaicMarks) (w : Word) (l : List (ℤ × ℕ × MosaicTime)) : ℝ :=
  ((evalW x P h m w : ℝ) + (l.map fun a => (a.1 : ℝ) * mosaicTime m a.2.2 * ringLen x P h m a.2.1).sum) / P

end CriticalFK.P1681
