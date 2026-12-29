import CriticalFK.P1257Repair
import CriticalFK.P1257Joins
import CriticalFK.P1260Links

/-! P1257: lemmas on the readers of `I01.Coloured` (installed in `I01DefsSegments`), the balanced disk with a boundary of either colour.
`red = false` is literally the present reader. For `red = true` the joined sphere is the one of
`P1257Repair` (cap point blue); only the readers `blue` and `distance` are new:
* `blue t` is the RED corner of the least flag at the trajectory (never the cap point);
* `distance` is the cheapest chain of corners, where a primal edge with no end at the cap costs 1
  (open or CLOSED: a closed edge is no edge of the triangulation), another edge of the triangulation
  OF THE DISK costs `ell`, and every other jump costs more than any path of the disk. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1257
open I01
export I01.Coloured (chainCost chainDist Corner bluePoint capPoint PrimalStep DiskStep jumpCost
  stepCost cornerOf leastFlag redRepresentative redDistance geometryOf drawing colouredExperiment)

/-! ### Chains -/
section Chains
variable {X : Type*}

variable {c : X → X → ℝ}

theorem chainCost_nonneg (h : ∀ x y, 0 ≤ c x y) (l : List X) (x y : X) : 0 ≤ chainCost c x l y := by
  induction l generalizing x with
  | nil => exact h x y
  | cons a l ih => exact add_nonneg (h x a) (ih a)

theorem chain_bdd (h : ∀ x y, 0 ≤ c x y) (x y : X) :
    BddBelow (range fun l : List X => chainCost c x l y) :=
  ⟨0, by rintro _ ⟨l, rfl⟩; exact chainCost_nonneg h l x y⟩

theorem chainCost_append (l l' : List X) (x y z : X) :
    chainCost c x (l ++ y :: l') z = chainCost c x l y + chainCost c y l' z := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => simp only [List.cons_append, chainCost, ih]; ring

theorem chainCost_reverse (h : ∀ x y, c x y = c y x) (l : List X) (x y : X) :
    chainCost c x l y = chainCost c y l.reverse x := by
  induction l generalizing x with
  | nil => exact h x y
  | cons a l ih =>
    rw [List.reverse_cons, chainCost_append, ← ih a]
    change c x a + _ = _ + c a x
    rw [h x a, add_comm]

theorem chainDist_nonneg (h : ∀ x y, 0 ≤ c x y) (x y : X) : 0 ≤ chainDist c x y :=
  le_ciInf fun l => chainCost_nonneg h l x y

theorem chainDist_le (h : ∀ x y, 0 ≤ c x y) (x y : X) : chainDist c x y ≤ c x y :=
  ciInf_le (chain_bdd h x y) []

theorem chainDist_self (h : ∀ x y, 0 ≤ c x y) (h0 : ∀ x, c x x = 0) (x : X) :
    chainDist c x x = 0 :=
  le_antisymm ((chainDist_le h x x).trans (h0 x).le) (chainDist_nonneg h x x)

theorem chainDist_comm (h : ∀ x y, 0 ≤ c x y) (hs : ∀ x y, c x y = c y x) (x y : X) :
    chainDist c x y = chainDist c y x := by
  have key : ∀ x y, chainDist c x y ≤ chainDist c y x := fun x y => le_ciInf fun l => by
    rw [chainCost_reverse hs]; exact ciInf_le (chain_bdd h x y) l.reverse
  exact le_antisymm (key x y) (key y x)

theorem chainDist_triangle (h : ∀ x y, 0 ≤ c x y) (x y z : X) :
    chainDist c x z ≤ chainDist c x y + chainDist c y z := by
  refine le_ciInf_add_ciInf fun l l' => ?_
  rw [← chainCost_append]
  exact ciInf_le (chain_bdd h x z) _

/-- The chain distance is the LARGEST one with the triangle inequality below the costs. -/
theorem le_chainDist {d : X → X → ℝ} (ht : ∀ x y z, d x z ≤ d x y + d y z)
    (hd : ∀ x y, d x y ≤ c x y) (x y : X) : d x y ≤ chainDist c x y := by
  refine le_ciInf fun l => ?_
  induction l generalizing x with
  | nil => exact hd x y
  | cons a l ih => exact (ht x a y).trans (add_le_add (hd x a) (ih a))

end Chains

theorem drawing_false (ell : ℝ) : drawing false ell = segmentGeometry := rfl

theorem colouredExperiment_false (ell ξ : ℝ) :
    colouredExperiment false ell ξ = segmentExperiment ξ := rfl

/-! ### The metric clauses of `JoinReader` -/
section Metric
variable {p : ℕ} {D : S03.Disk p} (J : JoinedDisk p D) (ell : ℝ)

theorem primalStep_comm {x y : Corner J} (h : PrimalStep J x y) : PrimalStep J y x := by
  obtain ⟨d, hx, hy, h1, h2⟩ := h
  refine ⟨ST1.edgeFlip _ d, hy, ?_, h2, h1⟩
  have : ST1.edgeFlip _ (ST1.edgeFlip _ d) = d := by
    obtain ⟨i, b⟩ := d; cases b <;> rfl
  rw [this]; exact hx

theorem jumpCost_ge : max 1 ell ≤ jumpCost J ell := by
  have h : (0:ℝ) ≤ J.index := Nat.cast_nonneg _
  have h1 : (1:ℝ) ≤ max 1 ell := le_max_left _ _
  unfold jumpCost; nlinarith

theorem stepCost_nonneg (x y : Corner J) : 0 ≤ stepCost J ell x y := by
  have h1 : (1:ℝ) ≤ max 1 ell := le_max_left _ _
  have h2 := jumpCost_ge J ell
  unfold stepCost; split_ifs <;> linarith

theorem stepCost_self (x : Corner J) : stepCost J ell x x = 0 := by simp [stepCost]

theorem stepCost_comm (x y : Corner J) : stepCost J ell x y = stepCost J ell y x := by
  have h1 : PrimalStep J x y ↔ PrimalStep J y x := ⟨primalStep_comm J, primalStep_comm J⟩
  unfold stepCost
  simp only [eq_comm (a := x), h1, or_comm (a := DiskStep J x y)]

theorem redDistance_self (u : ℕ) : redDistance J ell u u = 0 :=
  chainDist_self (stepCost_nonneg J ell) (stepCost_self J ell) _

theorem redDistance_comm (u v : ℕ) : redDistance J ell u v = redDistance J ell v u :=
  chainDist_comm (stepCost_nonneg J ell) (stepCost_comm J ell) _ _

theorem redDistance_triangle (u v w : ℕ) :
    redDistance J ell u w ≤ redDistance J ell u v + redDistance J ell v w :=
  chainDist_triangle (stepCost_nonneg J ell) _ _ _

/-- A step along a primal edge without the cap point costs at most one, open or closed. -/
theorem redDistance_primal {u v : ℕ} (h : PrimalStep J (cornerOf J.sample u) (cornerOf J.sample v)) :
    redDistance J ell u v ≤ 1 := by
  refine (chainDist_le (stepCost_nonneg J ell) _ _).trans ?_
  unfold stepCost
  by_cases he : cornerOf J.sample u = cornerOf J.sample v
  · rw [ite_eq_left he]; exact zero_le_one
  · rw [ite_eq_right he, ite_eq_left h]

/-- A step along an edge of the triangulation of the disk costs at most `max 1 ell`. -/
theorem redDistance_disk {u v : ℕ} (h : DiskStep J (cornerOf J.sample u) (cornerOf J.sample v)) :
    redDistance J ell u v ≤ max 1 ell := by
  refine (chainDist_le (stepCost_nonneg J ell) _ _).trans ?_
  have h1 : (1:ℝ) ≤ max 1 ell := le_max_left _ _
  unfold stepCost
  split_ifs with h2 h3 h4
  · linarith
  · exact h1
  · exact le_rfl
  · exact absurd (Or.inl h) h4

end Metric

/-- The whole geometry, bad times and separators do not read `ell`. -/
theorem badTimes_ell (red : Bool) (l l' : ℝ) {q : ℕ} (x : S03.Disk q × (ℕ → Bool))
    (e : S19.Exponents) (c : S19.Buffers) (scale T : ℝ) (k N : ℕ) :
    S19.badTimes (drawing red l q x) e c scale T k N =
      S19.badTimes (drawing red l' q x) e c scale T k N := by
  unfold drawing
  cases joinedAt red x.1 <;> rfl

#print axioms badTimes_ell
#print axioms redDistance_triangle
#print axioms colouredExperiment_false
end CriticalFK.P1257
