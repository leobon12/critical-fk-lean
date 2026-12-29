import CriticalFK.P38ExpectedCell
import CriticalFK.P38RecursiveLaw

/-! Nonnegative expectation inequalities propagate to every active vertex
of the actual nesting tree. No deterministic-domain null set is applied
directly at a random domain. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P38
open S10

def nodeFunction (f : (V : Window) → ℝ → Fld V → ℝ≥0∞)
    (s : List ℕ) (U : Window) (c : ℝ) (k : Fld U) : ℝ≥0∞ :=
  if ActiveNode U c k s then f (nodeState U c k s).1 (nodeState U c k s).2
    (restrictField (nodeState U c k s).1 k) else 0

theorem measurable_nodeFunction (hF : TwoValuedFamilySpec twoValuedFamily)
    {f : (V : Window) → ℝ → Fld V → ℝ≥0∞}
    (hf : MeasurableLocalFunction f) (s : List ℕ) :
    MeasurableLocalFunction (nodeFunction f s) := by
  intro W
  have hm := measurable_ambientState hF W s
  have hh := (hf W).comp (hm.fst.prodMk (hm.snd.prodMk measurable_snd.snd))
  have hle : MeasurableSet {p : Window × ℝ × Fld W | p.1 ≤ W} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window W)
  have ha := measurableSet_ambientActive hF W s
  have he : Measurable fun p : Window × ℝ × Fld W =>
      if p.1 ≤ W then
        if AmbientActive W p s then
          if (ambientState W p s).1 ≤ W then
            f (ambientState W p s).1 (ambientState W p s).2
              (restrictField (ambientState W p s).1 p.2.2) else 0
        else 0
      else 0 := (hh.ite ha measurable_const).ite hle measurable_const
  convert he using 1
  funext p
  by_cases hp : p.1 ≤ W
  · have hn : (ambientState W p s).1 ≤ W := (ambientState_le W p s).trans hp
    simp only [Function.comp_apply, if_pos hp, if_pos hn, ambientActive_spec hp,
      ambientState_spec hp, nodeFunction,
      P202.restrict_restrict hp
        (node_domain_subset_root p.1 p.2.1 (restrictField p.1 p.2.2) s)]
    rw [ambientState_spec hp]
    rw [ambientState_spec hp] at hn
    split_ifs <;> first | rfl | contradiction
  · simp only [if_neg hp]

theorem nodeFunction_append (f : (V : Window) → ℝ → Fld V → ℝ≥0∞)
    (U : Window) (c : ℝ) (k : Fld U) (s t : List ℕ) :
    nodeFunction f (s ++ t) U c k =
      if ActiveNode U c k t then nodeFunction f s (nodeState U c k t).1
        (nodeState U c k t).2 (restrictField (nodeState U c k t).1 k) else 0 := by
  simp only [nodeFunction, activeNode_append, nodeState_append,
    P202.restrict_restrict (node_domain_subset_root U c k t)
      (node_domain_subset_root (nodeState U c k t).1 (nodeState U c k t).2
        (restrictField (nodeState U c k t).1 k) s), ite_and]
  rw [nodeState_append]

theorem nodeFunction_singleton_append (f : (V : Window) → ℝ → Fld V → ℝ≥0∞)
    (U : Window) (c : ℝ) (k : Fld U) (s : List ℕ) (i : ℕ) :
    nodeFunction f (s ++ [i]) U c k =
      cellFunction (nodeFunction f s) U i (rootLayer U c k, k) := by
  rw [nodeFunction_append, nodeState_singleton, activeNode_singleton]
  rfl

theorem nodeFunction_expectation_le (hF : TwoValuedFamilySpec twoValuedFamily)
    {B : Window} {f g : (V : Window) → ℝ → Fld V → ℝ≥0∞}
    (hf : MeasurableLocalFunction f) (hg : MeasurableLocalFunction g)
    (hfresh : ∀ V : Window, P25.BoundedDisk V → V ≤ B → ∀ c : ℝ,
      (∫⁻ k, f V c k ∂gffLaw V (fun _ => c)) ≤ ∫⁻ k, g V c k ∂gffLaw V (fun _ => c))
    (s : List ℕ) : ∀ U : Window, P25.BoundedDisk U → U ≤ B → ∀ c : ℝ,
    (∫⁻ k, nodeFunction f s U c k ∂gffLaw U (fun _ => c)) ≤
      ∫⁻ k, nodeFunction g s U c k ∂gffLaw U (fun _ => c) := by
  induction s using List.reverseRecOn with
  | nil =>
    intro U hU hUB c
    simpa only [nodeFunction, ActiveNode, if_true, nodeState, P202.restrict_self] using
      hfresh U hU hUB c
  | append_singleton s i ih =>
    intro U hU hUB c
    simp_rw [nodeFunction_singleton_append]
    exact cellFunction_expectation_le hF hU hUB (measurable_nodeFunction hF hf s)
      (measurable_nodeFunction hF hg s) ih c i

#print axioms nodeFunction_expectation_le

end CriticalFK.P38
