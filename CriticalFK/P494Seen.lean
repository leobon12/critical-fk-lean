import CriticalFK.P494Compare
import CriticalFK.P494Geometry
import CriticalFK.P494Finite
import CriticalFK.P494LimitHalf
import CriticalFK.P494Base

/-! P494: a cut code is near to a pair of disks, from the good event of one cell. No probability here. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P494
open S48 S03

/-- Everything of `PairNear` before the label is chosen. -/
def SeenNear (ε : ℝ) (n : ℕ) (c : P191.CutCode) (q : Seen) : Prop :=
  ResolvedNear ε (codeDisk c false) q.2.1 ∧ ResolvedNear ε (codeDisk c true) q.2.2 ∧
    |(c.1.1 : ℝ) / B n - q.1.1| < ε ∧ |(c.1.2 : ℝ) / B n - q.1.1| < ε ∧
    |(diskVolume c.2.2.1 : ℝ) / (2 * n) - q.1.2| < ε ∧ |(diskVolume c.2.2.2 : ℝ) / (2 * n) - (1 - q.1.2)| < ε ∧ WordNear ε c.2.1

theorem pairNear_of {ε : ℝ} {n : ℕ} {c : P191.CutCode} {z : PairSample} {u : ℝ} (h : SeenNear ε n c (view (z, u))) : PairNear ε n c z :=
  ⟨u, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2⟩

/-- Numbers: volumes and total area of the first disk from the area of the second. -/
theorem numbers {a t θ e A₁ A₂ x y r X : ℝ} (ha : 0 < a) (hta : a ≤ t) (hθ : 0 < θ) (hθa : θ ≤ a ^ 2 / 2) (hθe : θ * (2 / a ^ 4 + 4 / a ^ 2) ≤ e)
    (h1 : 0 < A₁) (h2 : 0 < A₂) (hS : t ^ 2 * (A₁ + A₂) = 1) (hr0 : 0 ≤ r) (hr : r ≤ 2 * θ) (hx : r + x + y = 1)
    (hy : |y - t ^ 2 * A₂| ≤ θ * (t ^ 2 * A₂ + 1)) (hX0 : 0 < X) (hX : |1 / X - t ^ 2| ≤ θ) :
    |y - (1 - t ^ 2 * A₁)| ≤ 2 * θ ∧ |x - t ^ 2 * A₁| ≤ 4 * θ ∧ X * (1 - y) ≤ A₁ + e := by
  have ht : 0 < t := ha.trans_le hta
  have p1 : 0 < t ^ 2 * A₁ := by positivity
  have p2 : 0 < t ^ 2 * A₂ := by positivity
  have s : t ^ 2 * A₁ + t ^ 2 * A₂ = 1 := by linarith
  have hy' : |y - t ^ 2 * A₂| ≤ 2 * θ := hy.trans (by nlinarith)
  obtain ⟨y1, y2⟩ := abs_le.1 hy'
  refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  have t2 : a ^ 2 ≤ t ^ 2 := by gcongr
  have hX1 : t ^ 2 / 2 ≤ 1 / X := by linarith [(abs_le.1 hX).1]
  have hX2 : X ≤ 2 / a ^ 2 := by
    have h3 : a ^ 2 / 2 ≤ 1 / X := by linarith
    rw [le_div_iff₀ hX0] at h3
    rw [le_div_iff₀ (by positivity)]; linarith
  have hX3 : X * t ^ 2 ≤ 1 + θ * X := by
    have h3 : t ^ 2 - θ ≤ 1 / X := by linarith [(abs_le.1 hX).1]
    rw [le_div_iff₀ hX0] at h3; linarith
  have hA : A₁ ≤ 1 / a ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    calc A₁ * a ^ 2 ≤ A₁ * t ^ 2 := by gcongr
      _ ≤ 1 := by linarith
  calc X * (1 - y) ≤ X * (t ^ 2 * A₁ + 2 * θ) := by gcongr; linarith
    _ = (X * t ^ 2) * A₁ + 2 * θ * X := by ring
    _ ≤ (1 + θ * X) * A₁ + 2 * θ * X := by gcongr
    _ = A₁ + θ * (X * A₁ + 2 * X) := by ring
    _ ≤ A₁ + θ * (2 / a ^ 2 * (1 / a ^ 2) + 2 * (2 / a ^ 2)) := by gcongr
    _ = A₁ + θ * (2 / a ^ 4 + 4 / a ^ 2) := by field_simp; ring
    _ ≤ A₁ + e := by gcongr

theorem scale_total {y : LoopDisk × LoopDisk} (h1 : 0 < y.1.totalArea) (h2 : 0 < y.2.totalArea) :
    scaleOf y ^ 2 * (y.1.totalArea + y.2.totalArea) = 1 := by
  have h : 0 < y.1.totalArea + y.2.totalArea := by positivity
  rw [scaleOf, div_pow, one_pow, Real.sq_sqrt h.le]; field_simp

theorem seen_close {a b : ℝ} (ha : 0 < a) (hab : a < b) {ε : ℝ} (hε : 0 < ε) : ∃ ε₀ > 0, ∀ ε₁, 0 < ε₁ → ε₁ ≤ ε₀ → ∃ δ > 0, ∀ᶠ n : ℕ in atTop,
    ∀ (k l : ℕ) (w : RingWord k l) (D E : S08.Filling) (t : ℝ) (y : LoopDisk × LoopDisk) (R : Set ℂ),
      D.1 = k → E.1 = l → k + l + vol D + vol E = 2 * n → t ∈ Icc a b → |(k : ℝ) / B n - t| ≤ δ → |(l : ℝ) / B n - t| ≤ δ →
      t = scaleOf y → 0 < y.1.totalArea → 0 < y.2.totalArea → R ⊆ Metric.closedBall 0 1 → Metric.diam R < ε₁ → NearOff ε₁ R D y.1 →
      ResolvedNear ε E y.2 → |vol E * areaUnit l - y.2.totalArea| ≤ δ → WordNear ε w →
        SeenNear ε n (codeOf k l w D E) ((t, t ^ 2 * y.1.totalArea), y) := by
  obtain ⟨ε₀, h0, hg⟩ := resolved_of_off hε
  refine ⟨ε₀, h0, fun ε₁ p1 q1 => ?_⟩
  have hK : 0 < 2 / a ^ 4 + 4 / a ^ 2 := by positivity
  set θ := min (min (ε / 8) (a ^ 2 / 2)) (ε₁ / (2 / a ^ 4 + 4 / a ^ 2)) with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : θ ≤ ε / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have θ2 : θ ≤ a ^ 2 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have θ3 : θ * (2 / a ^ 4 + 4 / a ^ 2) ≤ ε₁ := (le_div_iff₀ hK).1 (min_le_right _ _)
  obtain ⟨δ₁, d1, h1⟩ := unit_close ha hab θ0
  obtain ⟨δ₂, d2, h2⟩ := volume_close ha hab θ0
  refine ⟨min (min δ₁ δ₂) (min (ε / 2) 1), by positivity, ?_⟩
  filter_upwards [h1, h2, ring_close (b + 1) θ0 (by linarith), eventually_gt_atTop 0] with n h1 h2 h3 hn k l w D E t y R hD hE hV ht hk hl hy y1 y2 R1 R2 R3 r2 hA hw
  have e1 : min (min δ₁ δ₂) (min (ε / 2) 1) ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have e2 : min (min δ₁ δ₂) (min (ε / 2) 1) ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have e3 : min (min δ₁ δ₂) (min (ε / 2) 1) ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have e4 : min (min δ₁ δ₂) (min (ε / 2) 1) ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨u0, u1⟩ := h1 k t ht (hk.trans e1)
  obtain ⟨-, v1⟩ := h2 l (vol E) t _ ht (hl.trans e2) y2.le (hA.trans e2)
  have r1 := h3 k (by linarith [(abs_le.1 hk).2, ht.2])
  have r1' := h3 l (by linarith [(abs_le.1 hl).2, ht.2])
  have hS : t ^ 2 * (y.1.totalArea + y.2.totalArea) = 1 := by rw [hy]; exact scale_total y1 y2
  have hV' : (k : ℝ) + l + vol D + vol E = 2 * n := by exact_mod_cast hV
  have hx : (((k : ℝ) + l) / (2 * n)) + vol D / (2 * n) + vol E / (2 * n) = 1 := by
    rw [← add_div, ← add_div, hV', div_self (by positivity)]
  obtain ⟨n1, n2, n3⟩ := numbers (r := ((k : ℝ) + l) / (2 * n)) ha ht.1 θ0 θ2 θ3 y1 y2 hS (by positivity)
    (by rw [add_div]; linarith) hx v1 (X := 2 * n * areaUnit k) (by positivity) u1
  have cD : codeDisk (codeOf k l w D E) false = D := asDisk_spec hD
  have cE : codeDisk (codeOf k l w D E) true = E := asDisk_spec hE
  have vD : diskVolume (codeOf k l w D E).2.2.1 = vol D := by rw [← congrArg vol cD]; rfl
  have vE : diskVolume (codeOf k l w D E).2.2.2 = vol E := by rw [← congrArg vol cE]; rfl
  have fin : y.1.area univ ≠ ⊤ := fun h => by
    have : y.1.totalArea = 0 := by rw [LoopDisk.totalArea, h]; rfl
    linarith
  refine ⟨?_, by rw [cE]; exact r2, hk.trans_lt (by linarith), hl.trans_lt (by linarith), ?_, ?_, hw⟩
  · rw [cD]
    refine hg ε₁ p1 q1 D y.1 R R1 R2 R3 ?_ fin
    have t1 : ((diskVolume D.2 + D.1 : ℕ) : ℝ) * areaUnit D.1 ≤ y.1.totalArea + ε₁ := by
      refine le_trans ?_ n3
      have c1 : ((diskVolume D.2 + D.1 : ℕ) : ℝ) = vol D + k := by
        have h' : (D.1 : ℝ) = k := by rw [hD]
        rw [Nat.cast_add, h']; rfl
      have c2 : 2 * (n : ℝ) * areaUnit k * (1 - vol E / (2 * n)) = (2 * n - vol E) * areaUnit k := by field_simp
      rw [c1, c2, hD]
      have : (vol D : ℝ) + k ≤ 2 * n - vol E := by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
      gcongr
    calc _ ≤ ENNReal.ofReal (y.1.totalArea + ε₁) := ENNReal.ofReal_le_ofReal t1
      _ = _ := by rw [ENNReal.ofReal_add y1.le p1.le, LoopDisk.totalArea, ENNReal.ofReal_toReal fin]
  · rw [vD]; exact n2.trans_lt (by linarith)
  · rw [vE]; exact n1.trans_lt (by linarith)

end CriticalFK.P494
