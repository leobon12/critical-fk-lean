import CriticalFK.S03StatementsAnalytic
import CriticalFK.S03StatementsCombinatorics
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! The exact disk recursion (3.3) at complex fugacity: both sides are continuous on the
closed disk of radius `X`, holomorphic inside, and agree on the real segment. -/
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ENNReal
namespace CriticalFK.P83
open CriticalFK.S03

lemma X_pos : 0 < X := by unfold X; positivity

/-- Continuous on the closed disk, holomorphic inside, bounded by `M`. -/
structure Good (u : ℂ → ℂ) (M : ℝ) : Prop where
  cont : ContinuousOn u (Metric.closedBall 0 X)
  diff : DifferentiableOn ℂ u (Metric.ball 0 X)
  bound : ∀ z ∈ Metric.closedBall (0:ℂ) X, ‖u z‖ ≤ M

lemma Good.nonneg {u M} (h : Good u M) : 0 ≤ M :=
  (norm_nonneg _).trans (h.bound 0 (by simp [X_pos.le]))

lemma Good.mul {u w : ℂ → ℂ} {M N} (h : Good u M) (k : Good w N) :
    Good (fun z => u z * w z) (M*N) :=
  ⟨h.cont.mul k.cont, h.diff.mul k.diff, fun z hz => by
    rw [norm_mul]; exact mul_le_mul (h.bound z hz) (k.bound z hz) (norm_nonneg _) h.nonneg⟩

lemma Good.tsum {ι : Type*} {u : ι → ℂ → ℂ} {M : ι → ℝ} (h : ∀ i, Good (u i) (M i))
    (hM : Summable M) : Good (fun z => ∑' i, u i z) (∑' i, M i) :=
  ⟨continuousOn_tsum (fun i => (h i).cont) hM (fun i z hz => (h i).bound z hz),
    Complex.differentiableOn_tsum_of_summable_norm hM (fun i => (h i).diff) Metric.isOpen_ball
      (fun i z hz => (h i).bound z (Metric.ball_subset_closedBall hz)),
    fun z hz => tsum_of_norm_bounded hM.hasSum (fun i => (h i).bound z hz)⟩

lemma Good.sum {ι : Type*} (s : Finset ι) {u : ι → ℂ → ℂ} {M : ι → ℝ}
    (h : ∀ i, Good (u i) (M i)) :
    Good (fun z => ∑ i ∈ s, u i z) (∑ i ∈ s, M i) :=
  ⟨continuousOn_finsetSum s (fun i _ => (h i).cont),
    DifferentiableOn.fun_sum (fun i _ => (h i).diff),
    fun z hz => (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (h i).bound z hz)⟩

lemma good_mono (c : ℂ) (n : ℕ) : Good (fun z => c * z^n) (‖c‖ * X^n) :=
  ⟨by fun_prop, by fun_prop, fun z hz => by
    rw [norm_mul, norm_pow]
    have : ‖z‖ ≤ X := by simpa using hz
    gcongr⟩

/-- Two good functions which agree on the real segment agree on the closed disk. -/
lemma Good.eq_of_real {u w : ℂ → ℂ} {M N} (h : Good u M) (k : Good w N)
    (e : ∀ x : ℝ, 0 ≤ x → x ≤ X → u x = w x) :
    ∀ z ∈ Metric.closedBall (0:ℂ) X, u z = w z := by
  have hb : EqOn u w (Metric.ball 0 X) := by
    apply AnalyticOnNhd.eqOn_of_preconnected_of_frequently_eq (z₀ := 0)
      (h.diff.analyticOnNhd Metric.isOpen_ball) (k.diff.analyticOnNhd Metric.isOpen_ball)
      (convex_ball _ _).isPreconnected (by simp [X_pos])
    have ht : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
      · exact (Complex.continuous_ofReal.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        simpa using ne_of_gt hx
    apply ht.frequently
    apply Eventually.frequently
    filter_upwards [Ioo_mem_nhdsGT X_pos] with x hx
    exact e x hx.1.le hx.2.le
  have hc : closure (Metric.ball (0:ℂ) X) = Metric.closedBall 0 X :=
    closure_ball _ X_pos.ne'
  intro z hz
  exact (hb.of_subset_closure h.cont k.cont Metric.ball_subset_closedBall hc.ge) hz

/-- Disk series at complex fugacity. -/
def cdisk (p : ℕ) (z : ℂ) : ℂ := ∑' D : Disk p, (2:ℂ)^diskLoops D * z^diskVolume D

/-- Outer ring series at complex fugacity. -/
def cring (j : ℕ) (z : ℂ) : ℂ :=
  ∑' l : ℕ, (2 * (Nat.choose (j+1+l-1) l : ℂ)) * z^(j+1+l) * cdisk l z

lemma weight_toReal {p : ℕ} (x : ℝ) (hx : 0 ≤ x) (D : Disk p) :
    (diskWeight x D).toReal = 2^diskLoops D * x^diskVolume D := by
  simp [diskWeight, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx]

lemma weight_ne_top {p : ℕ} (x : ℝ) (D : Disk p) : diskWeight x D ≠ ⊤ := by
  unfold diskWeight
  exact ENNReal.mul_ne_top (by simp) (by simp)

lemma F_eq (p : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    F p x = ∑' D : Disk p, (2:ℝ)^diskLoops D * x^diskVolume D := by
  unfold F diskPartition
  rw [ENNReal.tsum_toReal_eq (fun D => weight_ne_top x D)]
  exact tsum_congr fun D => weight_toReal x hx D

lemma cdisk_real (p : ℕ) (x : ℝ) (hx : 0 ≤ x) : cdisk p x = (F p x : ℂ) := by
  rw [F_eq p x hx, Complex.ofReal_tsum]
  exact tsum_congr fun D => by push_cast; rfl

variable (hfin : ∀ p : ℕ, 0 < diskPartition p X ∧ diskPartition p X ≠ ⊤)
include hfin

lemma summable_weight (p : ℕ) :
    Summable (fun D : Disk p => (2:ℝ)^diskLoops D * X^diskVolume D) := by
  have := ENNReal.summable_toReal (hfin p).2
  exact this.congr fun D => weight_toReal X X_pos.le D

lemma good_cdisk (p : ℕ) : Good (cdisk p) (F p X) := by
  rw [F_eq p X X_pos.le]
  apply Good.tsum (fun D => ?_) (summable_weight hfin p)
  simpa using good_mono ((2:ℂ)^diskLoops D) (diskVolume D)

omit hfin in
lemma partition_mono (p : ℕ) {x : ℝ} (hx : x ≤ X) :
    diskPartition p x ≤ diskPartition p X :=
  ENNReal.tsum_le_tsum fun D => by unfold diskWeight; gcongr

lemma F_pos (p : ℕ) : 0 < F p X := ENNReal.toReal_pos (hfin p).1.ne' (hfin p).2

lemma ring_ne_top (h33 : E3_3) (j : ℕ) : gasketWeight (j+1) X ≠ ⊤ := by
  intro h
  have h1 := h33.1 1 le_rfl X X_pos.le
  have h2 : gasketWeight (j+1) X * diskPartition (1+j-1) X ≤ diskPartition 1 X := by
    rw [h1]
    exact (ENNReal.le_tsum (f := fun j => gasketWeight (j+1) X * diskPartition (1+j-1) X) j).trans
      le_add_self
  rw [h, ENNReal.top_mul (hfin _).1.ne'] at h2
  exact (hfin 1).2 (top_le_iff.mp h2)

omit hfin in
lemma gasket_eq (j : ℕ) (x : ℝ) : gasketWeight (j+1) x =
    ∑' l : ℕ, 2 * ((Nat.choose (j+1+l-1) l : ℝ≥0∞) * ENNReal.ofReal x ^ (j+1+l) *
      diskPartition l x) := by
  rw [ENNReal.tsum_mul_left]; simp [gasketWeight]

lemma ring_term_ne_top (j l : ℕ) {x : ℝ} (hx : x ≤ X) :
    2 * ((Nat.choose (j+1+l-1) l : ℝ≥0∞) * ENNReal.ofReal x ^ (j+1+l) * diskPartition l x) ≠ ⊤ := by
  have := ((partition_mono l hx).trans_lt (hfin l).2.lt_top).ne
  finiteness

omit hfin in
lemma ring_term_toReal (j l : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (2 * ((Nat.choose (j+1+l-1) l : ℝ≥0∞) * ENNReal.ofReal x ^ (j+1+l) * diskPartition l x)).toReal
      = 2 * (Nat.choose (j+1+l-1) l : ℝ) * x^(j+1+l) * F l x := by
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat, F]
  ring

lemma g_eq (j : ℕ) {x : ℝ} (hx : 0 ≤ x) (hX : x ≤ X) :
    g (j+1) x = ∑' l : ℕ, 2 * (Nat.choose (j+1+l-1) l : ℝ) * x^(j+1+l) * F l x := by
  unfold g
  rw [gasket_eq, ENNReal.tsum_toReal_eq (fun l => ring_term_ne_top hfin j l hX)]
  exact tsum_congr fun l => ring_term_toReal j l hx

lemma cring_real (j : ℕ) {x : ℝ} (hx : 0 ≤ x) (hX : x ≤ X) :
    cring j x = (g (j+1) x : ℂ) := by
  rw [g_eq hfin j hx hX, Complex.ofReal_tsum]
  exact tsum_congr fun l => by rw [cdisk_real l x hx]; push_cast; rfl

lemma good_cring (h33 : E3_3) (j : ℕ) : Good (cring j) (g (j+1) X) := by
  rw [g_eq hfin j X_pos.le le_rfl]
  apply Good.tsum (fun l => ?_)
  · have := ENNReal.summable_toReal (by rw [← gasket_eq]; exact ring_ne_top hfin h33 j)
    exact this.congr fun l => ring_term_toReal j l X_pos.le
  · simpa using (good_mono (2 * (Nat.choose (j+1+l-1) l : ℂ)) (j+1+l)).mul (good_cdisk hfin l)

lemma face_summable (h33 : E3_3) {p : ℕ} (hp : 1 ≤ p) :
    Summable (fun j : ℕ => g (j+1) X * F (p+j-1) X) := by
  have h : (∑' j : ℕ, gasketWeight (j+1) X * diskPartition (p+j-1) X) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (hfin p).2
    rw [h33.1 p hp X X_pos.le]
    exact le_add_self
  exact (ENNReal.summable_toReal h).congr fun j => by simp [g, F, ENNReal.toReal_mul]

/-- The exact recursion (3.3) for every complex fugacity of modulus at most `X`. -/
theorem complex_recursion (h33 : E3_3) {p : ℕ} (hp : 1 ≤ p) {z : ℂ} (hz : ‖z‖ ≤ X) :
    cdisk p z = (∑ i ∈ Finset.range (p-1), cdisk i z * cdisk (p-2-i) z) +
      ∑' j : ℕ, cring j z * cdisk (p+j-1) z := by
  have h1 : Good (fun z => ∑ i ∈ Finset.range (p-1), cdisk i z * cdisk (p-2-i) z) _ :=
    Good.sum (Finset.range (p-1)) (fun i => (good_cdisk hfin i).mul (good_cdisk hfin (p-2-i)))
  have h2 := Good.tsum (fun j => (good_cring hfin h33 j).mul (good_cdisk hfin (p+j-1)))
    (face_summable hfin h33 hp)
  have h3 : Good (fun z => (∑ i ∈ Finset.range (p-1), cdisk i z * cdisk (p-2-i) z) +
      ∑' j : ℕ, cring j z * cdisk (p+j-1) z) _ :=
    ⟨h1.cont.add h2.cont, h1.diff.add h2.diff, fun z hz =>
      (norm_add_le _ _).trans (add_le_add (h1.bound z hz) (h2.bound z hz))⟩
  refine (good_cdisk hfin p).eq_of_real h3 (fun x hx hX => ?_) z (by simpa using hz)
  simp only [cdisk_real _ x hx, cring_real hfin _ hx hX]
  rw [h33.2 p hp x hx hX, Complex.ofReal_add, Complex.ofReal_tsum]
  push_cast
  rfl

end CriticalFK.P83
