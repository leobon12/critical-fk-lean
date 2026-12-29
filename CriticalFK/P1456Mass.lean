import CriticalFK.P1311Law
import CriticalFK.P910Regular
import CriticalFK.P493OutsideArea
import CriticalFK.P488Near
import CriticalFK.P873Node

/-! P1456: the area of a node of the limit fan is the sum of the areas of its children. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1456
open S48 S07 I01

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- What is used of one sample of the fan. -/
structure Whole (Φ : FanSpace T Z) (z : Z) : Prop where
  step : ∀ a, StepGeometry (T.step (Φ.node z a))
  kids : ∀ a j, RegularDisk (T.disk (T.shift j (Φ.node z a)))
  rank : ∀ a, Φ.path z a ∈ P660.RankSet
  given : ∀ a i, T.disk (Φ.node z (a ++ [i])) = Φ.given z a i

theorem whole_ae {Φ : FanSpace T Z} (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, Whole Φ z := by
  have g : ∀ᵐ ω ∂T.law, ∀ j, RegularDisk (T.disk (T.shift j ω)) :=
    P488.shift_ae h.1 (P := fun ω => RegularDisk (T.disk ω)) (h.1.2.2.2.2.2.2.2.mono fun ω h => h.1)
  filter_upwards [P660.fan_good h, P910.ranks_ae h, h.2.2.2.2.2.2.2.1,
    ae_all_iff.2 fun a => ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable ((P660.node_law h a).ae_le g)] with y a1 a2 a3 a4
  exact ⟨fun a => (a1 a).1, a4, a2, a3⟩

theorem size_snoc (Φ : FanSpace T Z) (z : Z) (i : ℕ) : ∀ (a b : List ℕ), Φ.sizeFrom z b (a ++ [i]) =
    Φ.sizeFrom z b a * jumpSize (Φ.path z (b ++ a)) (bySize (Φ.path z (b ++ a)) i)
  | [], b => by simp [FanSpace.sizeFrom]
  | k :: a, b => by
    rw [List.cons_append, FanSpace.sizeFrom, FanSpace.sizeFrom, size_snoc Φ z i a (b ++ [k]), mul_assoc]
    simp

theorem ofReal_total {y : LoopDisk} (h : RegularDisk y) : ENNReal.ofReal y.totalArea = y.area univ := by
  refine ENNReal.ofReal_toReal fun ht => ?_
  have := h.2.2.2.1
  simp [LoopDisk.totalArea, ht] at this

/-- **No area is lost** in one step of the fan. -/
theorem node_mass {Φ : FanSpace T Z} {z : Z} (h : Whole Φ z) (r : ℝ) (a : List ℕ) :
    ENNReal.ofReal ((r * Φ.size z a) ^ 2 * (T.disk (Φ.node z a)).totalArea) =
      ∑' i, ENNReal.ofReal ((r * Φ.size z (a ++ [i])) ^ 2 * (T.disk (Φ.node z (a ++ [i]))).totalArea) := by
  have h1 := P493.area_split_jumps (h.step a) (h.kids a)
  obtain ⟨b1, b2, b3⟩ := P910.bySize_spec (h.step a).2.2.1.1.2.1 (h.rank a)
  have hs : RegularDisk (T.disk (Φ.node z a)) := (h.step a).1
  have h0 : ∀ i, ENNReal.ofReal ((r * Φ.size z (a ++ [i])) ^ 2 * (T.disk (Φ.node z (a ++ [i]))).totalArea) =
      ENNReal.ofReal ((r * Φ.size z a) ^ 2) *
        P493.jumpArea (Φ.path z a) (fun n => T.disk (T.shift n (Φ.node z a))) (bySize (Φ.path z a) i) := fun i => by
    have e1 : (T.disk (Φ.node z (a ++ [i]))).totalArea = (T.disk (T.shift (bySize (Φ.path z a) i) (Φ.node z a))).totalArea := by
      rw [h.given a i, FanSpace.given]; split_ifs <;> rfl
    have e2 : Φ.size z (a ++ [i]) = Φ.size z a * jumpSize (Φ.path z a) (bySize (Φ.path z a) i) := by
      simpa using size_snoc Φ z i a []
    rw [e1, e2, P493.jumpArea, ← ofReal_total (h.kids a _), ← ENNReal.ofReal_mul (sq_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; ring
  simp_rw [h0]
  rw [ENNReal.tsum_mul_left, ENNReal.ofReal_mul (sq_nonneg _), ofReal_total hs]
  congr 1
  refine h1.trans ?_
  refine (b1.tsum_eq ?_).symm
  intro n hn
  by_contra hc
  refine hn ?_
  have : ¬ (jumpEnumeration (Φ.path z a) n).isSome := fun hh => hc (b3 n hh)
  have h3 := P660.jump_zero this
  change ENNReal.ofReal (jumpSize (Φ.path z a) n ^ 2) * _ = 0
  rw [h3]; simp

/-- The area at an address of a tree. -/
def areaAt (t : S12.PrimaryInput) (a : S12.Address) : ℝ≥0∞ := Sum.elim (fun _ => 0) (fun v => v.2.2.2.2.2.1) (t a)

/-- No area is lost in the tree. -/
def Conserves (t : S12.PrimaryInput) : Prop :=
  ∀ a, areaAt t a ≠ ⊤ ∧ areaAt t a = ∑' i, areaAt t (P873.child a i)

theorem sideOf_child (A : List ℕ) (i : ℕ) : P661.sideOf (P873.child A i) = ((P661.sideOf A).1, (P661.sideOf A).2 ++ [i]) := by
  match A with
  | [] => rfl
  | 0 :: a => rfl
  | (j + 1) :: a => rfl

theorem treeLim_conserves {Φ : FanSpace T Z} {q : Bool × ℝ × (Bool → Z)} (h : ∀ s, Whole Φ (q.2.2 s))
    {t : S12.PrimaryInput} (ht : ∀ A, t A = .inr (P661.treeLim Φ q A)) : Conserves t := by
  have e : ∀ A, areaAt t A = ENNReal.ofReal ((q.2.1 * Φ.size (q.2.2 (P661.sideOf A).1) (P661.sideOf A).2) ^ 2 *
      (T.disk (Φ.node (q.2.2 (P661.sideOf A).1) (P661.sideOf A).2)).totalArea) := fun A => by
    simp only [areaAt, ht A, Sum.elim_inr]; rfl
  intro A
  refine ⟨by rw [e]; exact ENNReal.ofReal_ne_top, ?_⟩
  rw [e, node_mass (h _)]
  refine tsum_congr fun i => ?_
  rw [e, sideOf_child]

theorem areaAt_measurable (a : S12.Address) : Measurable fun t => areaAt t a := by
  have : Measurable fun v : S12.PrimaryNode => v.2.2.2.2.2.1 := by fun_prop
  exact (measurable_const.sumElim this).comp (measurable_pi_apply a)

theorem conserves_measurable : MeasurableSet {t | Conserves t} := by
  have : {t | Conserves t} = ⋂ a, ({t | areaAt t a = ⊤}ᶜ ∩ {t | areaAt t a = ∑' i, areaAt t (P873.child a i)}) := by
    ext t; simp [Conserves]
  rw [this]
  exact .iInter fun a => ((areaAt_measurable a) (measurableSet_singleton ⊤)).compl.inter
    (measurableSet_eq_fun (areaAt_measurable a) (Measurable.tsum fun i => areaAt_measurable _))

end CriticalFK.P1456
