import CriticalFK.P1944Tree
import CriticalFK.P1946Track
import CriticalFK.P1943Rim
import CriticalFK.P1975Rim

/-! P1975: what the proof of `P1944.Gap2` uses of one seed: at every address step, rays, forks and crossings; at every birth the rays to all targets. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1975
open P1854 S07
open P1943 (height)

/-- **Two targets u, v before they are separated**: up to a jump of the branch to u over the height of v the branches have the same increments and pieces. -/
def Agree (d : S05.D) (h : Fld dWin) (u v : ℝ) : Prop := ∀ a t, IsJump (branchPath (ray d h u)) (t,a) →
  sidePath (branchPath (ray d h u)) a t < height u v a → height u v a < S48.lowest (branchPath (ray d h u)) a t →
    (∀ s < t, ∀ b, sidePath (branchPath (ray d h v)) b s - sidePath (branchPath (ray d h v)) b 0 =
      sidePath (branchPath (ray d h u)) b s - sidePath (branchPath (ray d h u)) b 0) ∧
    ∀ s < t, ∀ b c, IsJump (branchPath (ray d h v)) (s,b) → jumpComponent (ray d h v) s b = some c →
      ∃ c', jumpComponent (ray d h u) s b = some c' ∧ c'.chart = c.chart ∧ c'.positive = c.positive ∧ IsJump (branchPath (ray d h u)) (s,b)

/-- The branch of the sample jumps over the second target. -/
def Met (w : P650.Smp) (p : ℝ) : Prop := ∃ j, IsJump (P650.path w) j ∧ sidePath (P650.path w) j.2 j.1 < height w.1.2.1 p j.2 ∧
  height w.1.2.1 p j.2 < S48.lowest (P650.path w) j.2 j.1

/-- The branch of the disk d to the position u is a good cut. -/
def Cutting (d : S05.D) (h : Fld dWin) (u : ℝ) : Prop := P228.Start (S44.signedSample 0 (freshMarked d u,h)) (u,1 - u)

/-- The rays from the source to all targets of one birth. -/
structure RaysOK (d : S05.D) (h : Fld dWin) (m : Mark) : Prop where
  start : ∀ j, Cutting (birthDisk d (m 0)) h (m (j+1))
  pair : ∀ i j, i ≠ j → Agree (birthDisk d (m 0)) h (m (i+1)) (m (j+1))

/-- **All that is used of one seed.** -/
structure Nodes (ζ : P1854.Seed) : Prop where
  step : ∀ a, StepFacts (smp ζ.1 ζ.2 a)
  rank : ∀ a, P650.path (smp ζ.1 ζ.2 a) ∈ P660.RankSet
  ray : ∀ a j, (gift ζ.1 ζ.2 a).Left ζ.2.1 j →
    RayFacts ((gift ζ.1 ζ.2 a).start ζ.2.1 a) (gift ζ.1 ζ.2 a).field ((gift ζ.1 ζ.2 a).place ζ.2.1 j) (gift ζ.1 ζ.2 a).size
  fork : ∀ a j, (gift ζ.1 ζ.2 a).Left ζ.2.1 j → j ≠ (gift ζ.1 ζ.2 a).first ζ.2.1 → ForkFacts (smp ζ.1 ζ.2 a) ((gift ζ.1 ζ.2 a).place ζ.2.1 j)
  met : ∀ a j, (gift ζ.1 ζ.2 a).Left ζ.2.1 j → j ≠ (gift ζ.1 ζ.2 a).first ζ.2.1 → Met (smp ζ.1 ζ.2 a) ((gift ζ.1 ζ.2 a).place ζ.2.1 j)
  unit : ∀ a j, ζ.2.1 a j ∈ Ioo (0 : ℝ) 1
  dense : ∀ a u v, 0 ≤ u → u < v → v ≤ 1 → ∃ n, ζ.2.1 a (n+1) ∈ Ioo u v
  rays : ∀ B, RaysOK (gift ζ.1 ζ.2 B).disk (gift ζ.1 ζ.2 B).field (ζ.2.1 B)

end CriticalFK.P1975
