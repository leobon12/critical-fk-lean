import CriticalFK.P1227World
import CriticalFK.P1227Kids

/-! P1227: joint measurability in the start window (as in P1226), and the children of the noise world as fans of their own worlds. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1227
open S48 P908 P909 P652

theorem measurable_startRim : Measurable fun s : P909.Start => toCoord (startRim (toStart s)) := by
  have e : (fun s : P909.Start => toCoord (startRim (toStart s))) = fun s : P909.Start => if s.1 = true then (([], s.2.1, s.2.2, 0, 1) : Coord) else ([], 0, 1, 0, 1) := by
    funext ⟨b, p⟩
    cases b <;> rfl
  rw [e]
  exact Measurable.ite (measurable_fst (measurableSet_singleton true))
    (measurable_const.prodMk (measurable_snd.fst.prodMk (measurable_snd.snd.prodMk measurable_const))) measurable_const

variable {Ω : Type} [MeasurableSpace Ω] {T : TreeSpace Ω} {f : (LoopDisk × ℝ) → unitInterval → Ω}

theorem measurable_quest_start (hT : IsDiskTree T) (hf : Measurable (Function.uncurry f)) :
    ∀ r, Measurable fun p : P909.Start × World => quest T f (toStart p.1) r p.2
  | [] => by
    have hc : Measurable fun p : P909.Start × World => toCoord (startRim (toStart p.1)) := measurable_startRim.comp measurable_fst
    exact hc.prodMk (measurable_snd.fst.fst.prodMk (measurable_own.comp (hc.prodMk (measurable_aim.comp (hc.prodMk measurable_snd.fst.snd)))))
  | i :: r => by
    have ih := measurable_quest_start hT hf r
    have hn : Measurable fun p : P909.Start × World => f (quest T f (toStart p.1) r p.2).2 (p.2.2 r.reverse) :=
      hf.comp (ih.snd.prodMk ((measurable_pi_apply r.reverse).comp measurable_snd.snd))
    exact (measurable_ahead hT (r.reverse ++ [i]) i).comp (measurable_snd.fst.snd.prodMk (ih.fst.prodMk hn))

theorem measurable_node_start (hT : IsDiskTree T) (hf : Measurable (Function.uncurry f)) (a : List ℕ) :
    Measurable fun p : P909.Start × World => (fan T f (toStart p.1)).node p.2 a :=
  hf.comp ((measurable_quest_start hT hf a.reverse).snd.prodMk ((measurable_pi_apply a).comp measurable_snd.snd))

theorem measurable_kidStart (w : Option (ℝ × ℝ)) (i : ℕ) : Measurable fun v => kidStart w v i := by
  have h := measurable_kid w i
  have h1 : MeasurableSet {v | Inherits w v i} := h.fst (measurableSet_singleton [])
  have h2 : Measurable fun v => decide (Inherits w v i) := by
    have : (fun v => decide (Inherits w v i)) = fun v => if Inherits w v i then true else false := by funext v; by_cases hv : Inherits w v i <;> simp [hv]
    rw [this]; exact Measurable.ite h1 measurable_const measurable_const
  exact h2.prodMk ((measurable_ownC h h.snd.fst).prodMk (measurable_ownC h h.snd.snd.fst))

theorem measurableSet_valid : MeasurableSet {s : P909.Start | Valid s} := by
  have : {s : P909.Start | Valid s} = {s | s.1 = true}ᶜ ∪ ({s | 0 ≤ s.2.1} ∩ ({s | s.2.1 < s.2.2} ∩ {s | s.2.2 ≤ 1})) := by
    ext s; simp only [Valid, mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff]; tauto
  rw [this]
  exact (measurable_fst (measurableSet_singleton true)).compl.union ((measurableSet_le measurable_const (by fun_prop)).inter
    ((measurableSet_lt (by fun_prop) (by fun_prop)).inter (measurableSet_le (by fun_prop) measurable_const)))

theorem kidStart_valid {w : Option (ℝ × ℝ)} {v : S07.CornerPath} {lo hi u : ℝ} (hc : Board (kid w v) lo hi u) (i : ℕ) : Valid (kidStart w v i) :=
  fun h => kid_valid hc i (of_decide_eq_true (p := Inherits w v i) h)

/-! The children of the noise world. -/

/-- Nodes and numbers of the child `i` of the world `q.1`, with the spare list `q.2 i`. -/
def childOf (w : Option (ℝ × ℝ)) (node : List ℕ → Ω) (T : TreeSpace Ω) (m : P660.Marks) (U : ℕ → ℕ → ℝ) (i : ℕ) : (List ℕ → Ω) × P660.Marks :=
  (fun b => node (i :: b), kidMarks (kid w (T.path (node [])) i) (fun k => m [] (k + 1)) (fun b => m (i :: b)) (U i))

theorem child_world (w : Option (ℝ × ℝ)) {z : World} {U : ℕ → ℕ → ℝ} {lo hi u : ℝ} (hc : Board (kid w ((fan T f w).path z [])) lo hi u)
    (hx : Dense' fun k => z.1.2 [] (k + 1)) (hU : ∀ i, Dense' (U i)) (i : ℕ) :
    childOf w ((fan T f w).node z) T z.1.2 U i =
      ((fan T f (toStart (kidStart w ((fan T f w).path z []) i))).node ((read T f w (z, U)).2 i), ((read T f w (z, U)).2 i).1.2) := by
  have hm : ((read T f w (z, U)).2 i).1.2 = kidMarks (kid w ((fan T f w).path z []) i) (fun k => z.1.2 [] (k + 1)) (fun b => z.1.2 (i :: b)) (U i) := rfl
  refine Prod.ext (funext fun b => ?_) hm.symm
  refine node_below T f w (fun h => hc.rate i h) (fun h => hc.lt i h) (fun h => hc.whole i h) ?_ (fun b => rfl) ?_ b
  · by_cases h : (kid w ((fan T f w).path z []) i).1 = []
    · have e1 : ((read T f w (z, U)).2 i).1.1 = T.disk (T.shift (rankM ((fan T f w).path z []) i) ((fan T f w).node z [])) := by
        change (if (kid w ((fan T f w).path z []) i).1 = [] then _ else _) = _; rw [ite_eq_left h]; rfl
      rw [e1]
      change _ = if (kid w ((fan T f w).path z []) i).1 = [i] then _ else _
      rw [ite_eq_right (by rw [h]; simp)]; rfl
    · have h' : (kid w ((fan T f w).path z []) i).1 = [i] := by rw [hc.whole i h]
      have e1 : ((read T f w (z, U)).2 i).1.1 = turn (kidMarks (kid w ((fan T f w).path z []) i) (fun k => z.1.2 [] (k + 1)) (fun b => z.1.2 (i :: b)) (U i) [] 0)
          (T.disk (T.shift (rankM ((fan T f w).path z []) i) ((fan T f w).node z []))) := by
        change (if (kid w ((fan T f w).path z []) i).1 = [] then _ else _) = _; rw [ite_eq_right h]; rfl
      rw [e1, kidMarks_zero]
      change _ = if (kid w ((fan T f w).path z []) i).1 = [i] then _ else _
      rw [ite_eq_left h']; rfl
  · rw [hm]; exact kid_reads hc i z.1.2 hx (hU i)

end CriticalFK.P1227
#print axioms CriticalFK.P1227.child_world
