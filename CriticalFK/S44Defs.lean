import CriticalFK.S05DefsBranch
import CriticalFK.S10DefsLayers

/-! S44, definitions 1: the critical exploration as ONE Borel function `crit` of the zero-boundary field
`h` of the half-plane, marks 0 and ∞. It replaces `S05.branchLaw 4` (principal value driver).

* trunk: the level line of `h` with -λ on its left and λ on its right, weights (-1,-1); it touches both rays;
* loops: the boundaries of the cells of the two-valued set with heights -2λ, 2λ which meet the trunk;
* full path: the trunk, and at its FIRST contact with a loop one tour of this loop;
* a loop with label -2λ lies on the left of the trunk and is run clockwise, a loop with label 2λ lies on the right and is run
  counterclockwise (p. 63, X-MSW-CPI). For the other orientation the full path has no continuous Loewner driver.

`IsTour h g` says this in half-plane capacity time, hcap = 2t, and determines `g` (`TourUnique`). `driver` is the TRUE Loewner driver of
the full path: `S05.tipPrime` and `S05.birthSide` read Loewner maps from it. `force` is explicit: `driver - force` is ± the root of the distance
to the ends of the present excursion, with the sign of the label; so `S05.ZeroGap` holds exactly off the open excursions.
This file does not import S07, so that S07 can use it. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.S44

/-! ## Trunk and loops -/

/-- The trunk: the zero level line of `h`. -/
def line (h : HField) : Curve := graphPath 4 (Word.adjacent (-1) (-1)) h

/-- The trunk in the time `u ∈ [0,∞)`, `u/(1+u)` being the clock of `IGBlueprint.Curve.run`. The scale of `u` has no meaning. -/
def trunkAt (h : HField) (u : ℝ≥0) : ℂ := value ((line h).run ((u : ℝ) / (1 + u)))

/-- The Moebius map `𝔻 → ℍ`, `-1 ↦ 0`, `1 ↦ ∞`; inverse of `S10.discChord (-1) 1`. Two-valued sets are defined in bounded domains only
(`S10.IsDirichletDomain`), therefore the loops are read in the disk. -/
def toHalf (w : ℂ) : ℂ := 2 * Complex.I * (1 + w) / (1 - w)

/-- The signed CLE4 of `h`, in the disk: heights -2λ, 2λ. -/
def loopLayer (h : HField) : S10.Layer :=
  S10.twoValued dWin 0 (2 * S10.heightGap) (2 * S10.heightGap) (pullAdd dWin toHalf (fun _ => 0) h)

/-- The open filling of the loop `n` in `ℍ`. -/
def filling (h : HField) (n : ℕ) : Set ℂ := toHalf '' points (S10.cell dWin (loopLayer h) n)

/-- The loop `n`. -/
def ring (h : HField) (n : ℕ) : Set ℂ := frontier (filling h n)

/-- The loops which the trunk meets. -/
def Met (h : HField) (n : ℕ) : Prop :=
  S10.CellIndex dWin (loopLayer h) n ∧ ∃ u, trunkAt h u ∈ ring h n

/-- First contact, in the time of `trunkAt`. -/
def contact (h : HField) (n : ℕ) : ℝ≥0 := sInf {u | trunkAt h u ∈ ring h n}

/-- 1 for the label 2λ (loop on the right of the trunk), -1 for the label -2λ (on the left). -/
def turn (h : HField) (n : ℕ) : ℤ := if 0 < (loopLayer h).label n then 1 else -1

/-! ## The full path -/

/-- `f` runs on `[a,b]` around `z` with total change of the angle `2π k`. -/
def Winds (f : ℝ≥0 → ℂ) (a b : ℝ≥0) (z : ℂ) (k : ℤ) : Prop :=
  ∃ θ : ℝ≥0 → ℝ, ContinuousOn θ (Icc a b) ∧
    (∀ t ∈ Icc a b, f t ≠ z ∧ f t - z = ‖f t - z‖ * cis (θ t)) ∧ θ b - θ a = 2 * Real.pi * k

/-- The time `t` is inside an open excursion: a loop is being traced. -/
def InTour (g : S05.Geometry) (t : ℝ≥0) : Prop :=
  ∃ j a b, g.excursion j = some (a, b) ∧ t ∈ Ioo a b

/-- On `[a,b]` the full path runs once around the loop `n`: the trunk stands still at the first contact, the direction is
`turn h n`, and the gap `driver - force` is `turn h n` times the square root of the distance to the ends (so it scales like the driver, `P100.Scaled`). -/
structure Tours (h : HField) (g : S05.Geometry) (n : ℕ) (a b : ℝ≥0) : Prop where
  lt : a < b
  still : ∀ t ∈ Icc a b, g.clock t = contact h n
  closed : g.full a = g.full b
  once : InjOn g.full (Ico a b)
  onto : g.full '' Icc a b = ring h n
  winds : ∀ z ∈ filling h n, Winds g.full a b z (turn h n)
  gap : ∀ t ∈ Icc a b, g.force t = g.driver t - turn h n * Real.sqrt (min ((t : ℝ) - a) (b - t))

/-- **`g` is the exploration of the field `h`** (0 to ∞ in `ℍ`). `clock t` is the trunk time at the capacity time `t`; `complete u` is the
last capacity time at which the trunk time is `u`, after the loop hanging there is complete. The index of an excursion is the
number of the first rational time inside it, as in `S05.excursionInterval`. -/
structure IsTour (h : HField) (g : S05.Geometry) : Prop where
  /-- capacity time and true driver -/
  driver : Continuous g.driver ∧ g.driver 0 = 0
  full : Continuous g.full ∧ ∀ t, 0 ≤ (g.full t).im
  trace : InteractingSLE.IsGeneratingTrace g.driver ⊤ g.full
  far : Tendsto (fun t => pt (g.full t)) atTop (𝓝 pole)
  /-- the trunk and its two clocks -/
  trunk : ∀ u, g.trunk u = trunkAt h u
  clock : Continuous g.clock ∧ Monotone g.clock ∧ g.clock 0 = 0 ∧ Tendsto g.clock atTop atTop
  complete : ∀ u, g.complete u = sInf {t | u < g.clock t}
  /-- off the open excursions the path is on the trunk, and there is no other pause of the trunk clock -/
  off : ∀ t, ¬ InTour g t → g.full t = g.trunk (g.clock t) ∧ g.force t = g.driver t
  pause : ∀ s t, s < t → g.clock s = g.clock t →
    ∃ j a b, g.excursion j = some (a, b) ∧ a ≤ s ∧ t ≤ b
  /-- every excursion is a tour of a loop which the trunk meets, and every such loop has exactly one -/
  names : ∀ j a b, g.excursion j = some (a, b) →
    S05.rationalTime j ∈ Ioo a b ∧ ∀ i < j, S05.rationalTime i ∉ Ioo a b
  tours : ∀ j a b, g.excursion j = some (a, b) → ∃ n, Met h n ∧ Tours h g n a b
  all : ∀ n, Met h n → ∃! j, ∃ a b, g.excursion j = some (a, b) ∧ Tours h g n a b

/-! ## The Borel function -/

/-- The four paths are continuous. Demanded of `crit` for EVERY field, so that everything which is read from it at uncountably many times
is Borel (the flags of the sigma-algebra of `S05.Geometry`). -/
def Steady (g : S05.Geometry) : Prop :=
  Continuous g.full ∧ Continuous g.trunk ∧ Continuous g.driver ∧ Continuous g.force

/-- The two clauses for EVERY field: continuous paths, and the full path stays in the closed half-plane. -/
def IsCritMap (G : HField → S05.Geometry) : Prop :=
  Measurable G ∧ (∀ h, Steady (G h) ∧ ∀ t, 0 ≤ ((G h).full t).im) ∧ ∀ᵐ h ∂gffLaw hWin (fun _ => 0), IsTour h (G h)

/-- **The critical exploration.** Existence of such a Borel map is `CritMap_exists`; it is unique up to null sets by `TourUnique`.
Same pattern as `graphPath` and `S10.twoValuedFamily`. -/
def crit : HField → S05.Geometry :=
  if H : ∃ G, IsCritMap G then H.choose else fun _ => S05.emptyGeometry

/-- Its law; replaces `S05.branchLaw 4`. -/
def critLaw : Measure S05.Geometry := (gffLaw hWin (fun _ => 0)).map crit

/-! ## First consequences -/

theorem crit_spec (H : ∃ G, IsCritMap G) : IsCritMap crit := by
  rw [crit, dite_eq_left H]; exact H.choose_spec

theorem steady_empty : Steady S05.emptyGeometry :=
  ⟨continuous_const, continuous_const, continuous_const, continuous_const⟩

/-- Everywhere, without any hypothesis. -/
theorem steady_crit (h : HField) : Steady (crit h) := by
  by_cases H : ∃ G, IsCritMap G
  · exact ((crit_spec H).2.1 h).1
  · rw [crit, dite_eq_right H]; exact steady_empty

/-- Everywhere, without any hypothesis: the full path stays in the closed half-plane. -/
theorem half_crit (h : HField) (t : ℝ≥0) : 0 ≤ ((crit h).full t).im := by
  by_cases H : ∃ G, IsCritMap G
  · exact ((crit_spec H).2.1 h).2 t
  · rw [crit, dite_eq_right H]; exact le_rfl

theorem measurable_crit : Measurable crit := by
  by_cases H : ∃ G, IsCritMap G
  · exact (crit_spec H).1
  · rw [crit, dite_eq_right H]; exact measurable_const

theorem turn_eq (h : HField) (n : ℕ) : turn h n = 1 ∨ turn h n = -1 := by
  unfold turn; split_ifs <;> simp

/-- The gap in the middle of an excursion has the sign of the label. This is what `S05.birthSide` reads: side `true` (left) for
the label -2λ, side `false` (right) for 2λ. -/
theorem Tours.mid {h : HField} {g : S05.Geometry} {n : ℕ} {a b : ℝ≥0} (H : Tours h g n a b) :
    g.driver ((a + b) / 2) - g.force ((a + b) / 2) < 0 ↔ turn h n = -1 := by
  have hab : (a : ℝ) < b := H.lt
  have hm : (a + b) / 2 ∈ Icc a b := by
    constructor <;> rw [← NNReal.coe_le_coe] <;> push_cast <;> linarith
  rw [H.gap _ hm]
  have hpos : 0 < Real.sqrt (min ((((a + b) / 2 : ℝ≥0) : ℝ) - a) (b - ((a + b) / 2 : ℝ≥0))) := by
    rw [Real.sqrt_pos, lt_min_iff]; push_cast; constructor <;> linarith
  rcases turn_eq h n with e | e <;> rw [e]
  · rw [Int.cast_one]
    exact ⟨fun h' => by linarith, fun h' => absurd h' (by norm_num)⟩
  · rw [Int.cast_neg, Int.cast_one]
    exact ⟨fun _ => rfl, fun _ => by linarith⟩

/-- **`S05.ZeroGap` holds exactly when no loop is being traced.** -/
theorem IsTour.zeroGap_iff {h : HField} {g : S05.Geometry} (H : IsTour h g) (t : ℝ≥0) :
    S05.ZeroGap g t ↔ ¬ InTour g t := by
  constructor
  · rintro h0 ⟨j, a, b, hj, ht⟩
    obtain ⟨n, -, hn⟩ := H.tours j a b hj
    have h1 := hn.gap t ⟨ht.1.le, ht.2.le⟩
    have ha : (a : ℝ) < t := ht.1
    have hb : (t : ℝ) < b := ht.2
    have hpos : 0 < Real.sqrt (min ((t : ℝ) - a) (b - t)) := Real.sqrt_pos.2 (lt_min (by linarith) (by linarith))
    unfold S05.ZeroGap at h0
    rcases turn_eq h n with e | e <;> rw [e] at h1 <;> push_cast at h1 <;> linarith
  · intro ht
    exact ((H.off t ht).2).symm

/-- Two loops are not traced at the same time. -/
theorem IsTour.index_unique {h : HField} {g : S05.Geometry} (H : IsTour h g) {i j : ℕ} {a b : ℝ≥0}
    (hi : g.excursion i = some (a, b)) (hj : g.excursion j = some (a, b)) : i = j := by
  rcases lt_trichotomy i j with l | l | l
  · exact absurd (H.names i a b hi).1 ((H.names j a b hj).2 i l)
  · exact l
  · exact absurd (H.names j a b hj).1 ((H.names i a b hi).2 j l)

/-- `toHalf` is the inverse of the chart `S10.discChord (-1) 1`, `z ↦ (z-2i)/(z+2i)`. -/
theorem toHalf_inv {z : ℂ} (hz : z + 2 * Complex.I ≠ 0) :
    toHalf ((z - 2 * Complex.I) / (z + 2 * Complex.I)) = z := by
  have hI := Complex.I_ne_zero
  have e : (1 : ℂ) - (z - 2 * Complex.I) / (z + 2 * Complex.I) = 4 * Complex.I / (z + 2 * Complex.I) := by
    field_simp; ring
  have e' : (1 : ℂ) + (z - 2 * Complex.I) / (z + 2 * Complex.I) = 2 * z / (z + 2 * Complex.I) := by
    field_simp; ring
  unfold toHalf
  rw [e, e']
  field_simp
  ring

example : toHalf (-1) = 0 := by simp [toHalf]
example : toHalf 0 = 2 * Complex.I := by simp [toHalf]
example (h : HField) (H : ¬ ∃ G, IsCritMap G) : crit h = S05.emptyGeometry := by simp [crit, H]

end CriticalFK.S44
