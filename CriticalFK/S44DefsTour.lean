import CriticalFK.S44DefsSigned

/-! S44, definitions 6: the full path by a formula, before the change to capacity time. This is the way to existence and measurability of
`crit`, coordinate by coordinate: every map here is a composition of the Borel maps `line`, `loopLayer` with countable operations.
The scale of the slow time has no meaning: the loop number `n` takes the time `2^{-(n+1)}`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S44

/-- The Riemann map of the filling, normalised at the first rational point inside, with its boundary values. -/
def loopChart (h : HField) (n : ℕ) : ℂ → ℂ := S05.componentChart (filling h n)

/-- The loop `n` from its first contact, once around in the direction `turn h n`, `q ∈ [0,1]`. -/
def loopRun (h : HField) (n : ℕ) (q : ℝ) : ℂ :=
  loopChart h n (S04.circleFrom (S05.primePreimage (loopChart h n) (trunkAt h (contact h n))) (turn h n * q))

def pauseLen (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

/-- Slow time when the trunk time is `u` and the loops with contact `≤ u` (before `u`) are complete. -/
def slowAfter (h : HField) (u : ℝ≥0) : ℝ := u + ∑' n, if Met h n ∧ contact h n ≤ u then pauseLen n else 0
def slowBefore (h : HField) (u : ℝ≥0) : ℝ := u + ∑' n, if Met h n ∧ contact h n < u then pauseLen n else 0

/-- Trunk time at the slow time `r`. -/
def slowTrunk (h : HField) (r : ℝ≥0) : ℝ≥0 := sInf {u | (r : ℝ) ≤ slowAfter h u}

/-- **The full path in slow time.** -/
def slow (h : HField) (r : ℝ≥0) : ℂ :=
  let u := slowTrunk h r
  if H : ∃ n, Met h n ∧ contact h n = u then
    loopRun h (Nat.find H) ((r - slowBefore h u) / pauseLen (Nat.find H))
  else trunkAt h u

/-- Generalized inverse of a time change. -/
def backTime (θ : ℝ≥0 → ℝ≥0) (r : ℝ) : ℝ≥0 := sInf {t | r ≤ θ t}

/-- The tour of the loop `n` in the time `θ`: start and end. -/
def tourStart (h : HField) (θ : ℝ≥0 → ℝ≥0) (n : ℕ) : ℝ≥0 := backTime θ (slowBefore h (contact h n))
def tourEnd (h : HField) (θ : ℝ≥0 → ℝ≥0) (n : ℕ) : ℝ≥0 := backTime θ (slowAfter h (contact h n))

/-- The rational time number `j` is the first one in the tour of `n`. -/
def Names (h : HField) (θ : ℝ≥0 → ℝ≥0) (j n : ℕ) : Prop :=
  Met h n ∧ S05.rationalTime j ∈ Ioo (tourStart h θ n) (tourEnd h θ n) ∧
    ∀ i < j, S05.rationalTime i ∉ Ioo (tourStart h θ n) (tourEnd h θ n)

/-- **The exploration from its two unknowns**: the time change `θ` (capacity time to slow time) and the driver `W`. -/
def tourOf (h : HField) (θ : ℝ≥0 → ℝ≥0) (W : ℝ≥0 → ℝ) : S05.Geometry where
  full t := slow h (θ t)
  trunk := trunkAt h
  driver := W
  force t := W t - if H : ∃ n, Met h n ∧ t ∈ Ioo (tourStart h θ n) (tourEnd h θ n) then
    turn h (Nat.find H) * Real.sqrt (min ((t : ℝ) - tourStart h θ (Nat.find H)) (tourEnd h θ (Nat.find H) - t)) else 0
  clock t := slowTrunk h (θ t)
  complete u := sInf {t | u < slowTrunk h (θ t)}
  excursion j := if H : ∃ n, Names h θ j n then some (tourStart h θ (Nat.find H), tourEnd h θ (Nat.find H)) else none

/-- `θ` is the change to capacity time (hcap = 2t) and `W` the driver. -/
def IsCapacity (h : HField) (θ : ℝ≥0 → ℝ≥0) (W : ℝ≥0 → ℝ) : Prop :=
  Continuous θ ∧ StrictMono θ ∧ θ 0 = 0 ∧ Tendsto θ atTop atTop ∧ Continuous W ∧ W 0 = 0 ∧
    InteractingSLE.IsGeneratingTrace W ⊤ (slow h ∘ θ)

/-! ## Checks -/

theorem pauseLen_pos (n : ℕ) : 0 < pauseLen n := by unfold pauseLen; positivity
example : ∑' n, pauseLen n = 1 := by
  have h := tsum_geometric_two' (1 : ℝ)
  refine Eq.trans (tsum_congr fun n => ?_) h
  simp [pauseLen, pow_succ', div_eq_mul_inv]
example (h : HField) (n : ℕ) : loopRun h n 0 =
    loopChart h n (S05.primePreimage (loopChart h n) (trunkAt h (contact h n))) := by simp [loopRun, S04.circleFrom]
/-- Without loops the full path is the trunk. -/
example (h : HField) (H : ∀ n, ¬ Met h n) (r : ℝ≥0) : slow h r = trunkAt h r := by
  have e : slowTrunk h r = r := by
    simp only [slowTrunk, slowAfter, H, false_and, ite_false, tsum_zero, add_zero, NNReal.coe_le_coe]
    exact csInf_Ici
  simp [slow, H, e]

end CriticalFK.S44
