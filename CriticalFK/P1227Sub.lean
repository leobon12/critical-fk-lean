import CriticalFK.P1227Tell
import CriticalFK.P1227Law

/-! P1227: the relation `P909.Sub` (a sample is the fan below a child) is a measurable set. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1227
open S48 P658 P908 P909 P652

theorem measurableSet_infinite {X : Type} [MeasurableSpace X] {p : X → ℕ → Prop} (hp : ∀ n, MeasurableSet {x | p x n}) :
    MeasurableSet {x | {j | p x j}.Infinite} := by
  have e : {x | {j | p x j}.Infinite} = ⋂ a : ℕ, ⋃ b : ℕ, {x | p x b ∧ a < b} := by
    ext x
    simp only [Set.infinite_iff_exists_gt, mem_iInter, mem_iUnion]
    rfl
  rw [e]
  exact .iInter fun a => .iUnion fun b => (hp b).inter (.const _)

theorem measurable_pick {X : Type} [MeasurableSpace X] {x : X → ℕ → ℝ} (hx : ∀ k, Measurable fun a => x a k) {f : X → ℕ} (hf : Measurable f) :
    Measurable fun a => x a (f a) :=
  P564.measurable_varying (f := fun a n => x a n) hx hf

variable {Ω Z : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem measurableSet_sub (h : IsFan Φ) (i : ℕ) : MeasurableSet {q : Z × (ℕ → (List ℕ → Ω) × P660.Marks) | Sub Φ q.1 i (q.2 i)} := by
  have hn : ∀ b, Measurable fun q : Z × (ℕ → (List ℕ → Ω) × P660.Marks) => Φ.node q.1 b := fun b => (h.2.2.2.2.1 b).comp measurable_fst
  have hm : ∀ b k, Measurable fun q : Z × (ℕ → (List ℕ → Ω) × P660.Marks) => Φ.marks q.1 b k := fun b k =>
    (((measurable_pi_apply k).comp (measurable_pi_apply b)).comp h.2.2.2.2.2.1).comp measurable_fst
  have hc : ∀ b, Measurable fun q : Z × (ℕ → (List ℕ → Ω) × P660.Marks) => (q.2 i).1 b := fun b => by fun_prop
  have hd : ∀ b k, Measurable fun q : Z × (ℕ → (List ℕ → Ω) × P660.Marks) => (q.2 i).2 b k := fun b k => by fun_prop
  have hK : Measurable fun q : Z × (ℕ → (List ℕ → Ω) × P660.Marks) => P909.kid Φ.start (Φ.path q.1 []) i :=
    (measurable_kid Φ.start i).comp (h.1.2.2.1.comp (hn []))
  have hown : ∀ {g : Z × (ℕ → (List ℕ → Ω) × P660.Marks) → ℝ}, Measurable g →
      Measurable fun q => ownC (P909.kid Φ.start (Φ.path q.1 []) i) (g q) := fun hg => measurable_ownC hK hg
  have hlo : Measurable fun q : Z × (ℕ → (List ℕ → Ω) × P660.Marks) => (P909.kid Φ.start (Φ.path q.1 []) i).2.1 := hK.snd.fst
  have hhi : Measurable fun q : Z × (ℕ → (List ℕ → Ω) × P660.Marks) => (P909.kid Φ.start (Φ.path q.1 []) i).2.2.1 := hK.snd.snd.fst
  have hI : MeasurableSet {q : Z × (ℕ → (List ℕ → Ω) × P660.Marks) | Inherits Φ.start (Φ.path q.1 []) i} := hK.fst (MeasurableSet.of_discrete (s := {[]}))
  have hp : ∀ j, MeasurableSet {q : Z × (ℕ → (List ℕ → Ω) × P660.Marks) |
      Φ.marks q.1 [] (j + 1) ∈ Ioo (P909.kid Φ.start (Φ.path q.1 []) i).2.1 (P909.kid Φ.start (Φ.path q.1 []) i).2.2.1} := fun j =>
    (measurableSet_lt hlo (hm [] (j + 1))).inter (measurableSet_lt (hm [] (j + 1)) hhi)
  have hq : ∀ j, MeasurableSet {q : Z × (ℕ → (List ℕ → Ω) × P660.Marks) |
      (q.2 i).2 [] (j + 1) ∈ Ioo (ownC (P909.kid Φ.start (Φ.path q.1 []) i) (P909.kid Φ.start (Φ.path q.1 []) i).2.1)
        (ownC (P909.kid Φ.start (Φ.path q.1 []) i) (P909.kid Φ.start (Φ.path q.1 []) i).2.2.1)} := fun j =>
    (measurableSet_lt (hown hlo) (hd [] (j + 1))).inter (measurableSet_lt (hd [] (j + 1)) (hown hhi))
  have s1 : MeasurableSet {q : Z × (ℕ → (List ℕ → Ω) × P660.Marks) | ∀ b, Φ.node q.1 (i :: b) = (q.2 i).1 b} := by
    simp only [ofPred_forall]
    exact .iInter fun b => measurableSet_eq_fun (hn _) (hc b)
  have s2 : MeasurableSet {q : Z × (ℕ → (List ℕ → Ω) × P660.Marks) | ∀ b ≠ [], ∀ k, Φ.marks q.1 (i :: b) k = (q.2 i).2 b k} := by
    simp only [ofPred_forall]
    exact .iInter fun b => .iInter fun _ => .iInter fun k => measurableSet_eq_fun (hm _ _) (hd _ _)
  have s3 : MeasurableSet {q : Z × (ℕ → (List ℕ → Ω) × P660.Marks) | Φ.marks q.1 [i] 0 = (q.2 i).2 [] 0} := measurableSet_eq_fun (hm _ _) (hd _ _)
  have s4 : MeasurableSet {q : Z × (ℕ → (List ℕ → Ω) × P660.Marks) | ∀ k, Φ.marks q.1 [i] k = (q.2 i).2 [] k} := by
    simp only [ofPred_forall]
    exact .iInter fun k => measurableSet_eq_fun (hm _ _) (hd _ _)
  have s5 : MeasurableSet {q : Z × (ℕ → (List ℕ → Ω) × P660.Marks) | ∀ n,
      ownC (P909.kid Φ.start (Φ.path q.1 []) i) (Φ.marks q.1 [] (slot (fun j => Φ.marks q.1 [] (j + 1) ∈
        Ioo (P909.kid Φ.start (Φ.path q.1 []) i).2.1 (P909.kid Φ.start (Φ.path q.1 []) i).2.2.1) n + 1)) =
      (q.2 i).2 [] (slot (fun j => (q.2 i).2 [] (j + 1) ∈ Ioo (ownC (P909.kid Φ.start (Φ.path q.1 []) i) (P909.kid Φ.start (Φ.path q.1 []) i).2.1)
        (ownC (P909.kid Φ.start (Φ.path q.1 []) i) (P909.kid Φ.start (Φ.path q.1 []) i).2.2.1)) n + 1)} := by
    simp only [ofPred_forall]
    exact .iInter fun n => measurableSet_eq_fun (hown (measurable_pick (hm []) ((measurable_slot hp n).add_const 1)))
      (measurable_pick (hd []) ((measurable_slot hq n).add_const 1))
  have a1 := measurableSet_infinite hp
  have a2 := measurableSet_infinite hq
  convert s1.inter (s2.inter (s3.inter ((hI.union s4).inter (hI.compl.union (a1.inter (a2.inter s5)))))) using 1
  ext q
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (and_congr or_iff_not_imp_left.symm (Iff.trans ?_ imp_iff_not_or))))
  refine imp_congr Iff.rfl (and_congr_right fun b1 => and_congr_right fun b2 => forall_congr' fun n => ?_)
  rw [← slot_eq b1 n, ← slot_eq b2 n]
  exact Iff.rfl

theorem measurableSet_all_sub (h : IsFan Φ) : MeasurableSet {q : Z × (ℕ → (List ℕ → Ω) × P660.Marks) | ∀ i, Sub Φ q.1 i (q.2 i)} := by
  simp only [ofPred_forall]
  exact .iInter fun i => measurableSet_sub h i

end CriticalFK.P1227
