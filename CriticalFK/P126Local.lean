import CriticalFK.P126Good
import CriticalFK.P126Real

/-! Under a law of the class `LocGFF`, the chosen local version reads near every point the lengths of a
good whole-plane field `k` which agrees with the given field there. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P126
open CriticalFK.S06 MoT.Anc MoT.S03S2

theorem length_diag {D : ℂ → ℂ → ℝ≥0∞} {p : ℝ → ℂ} {a b : ℝ} {c : ℂ} (h0 : D c c = 0) (hp : ∀ t ∈ Icc a b, p t = c) :
    length D p a b = 0 := by
  refine le_antisymm (iSup_le fun n => iSup_le fun t => iSup_le fun ht => iSup_le fun h1 => iSup_le fun hn => ?_) bot_le
  have hm : ∀ i, i ≤ n → t i ∈ Icc a b := fun i hi => ⟨h1 ▸ ht (Nat.zero_le i), hn ▸ ht hi⟩
  refine le_of_eq (Finset.sum_eq_zero fun i hi => ?_)
  rw [hp _ (hm i (Finset.mem_range.1 hi).le), hp _ (hm (i + 1) (Finset.mem_range.1 hi)), h0]

/-- The piece of a path between two times, as a path on `[0,1]`. -/
theorem exists_piece {p : ℝ → ℂ} {a b : ℝ} (hab : a < b) (hp : ContinuousOn p (Icc a b)) :
    ∃ q : C(ℝ, ℂ), ∀ s ∈ Icc (0 : ℝ) 1, a + s * (b - a) ∈ Icc a b ∧ q s = p (a + s * (b - a)) := by
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, a + s * (b - a) ∈ Icc a b := fun s hs => by
    have := sub_pos.2 hab
    constructor <;> nlinarith [hs.1, hs.2]
  have hc : ContinuousOn (fun s : ℝ => p (a + s * (b - a))) (Icc 0 1) := hp.comp (by fun_prop) hm
  exact ⟨⟨fun s => p (a + (projIcc 0 1 zero_le_one s : ℝ) * (b - a)),
    (continuousOn_iff_continuous_domRestrict.1 hc).comp continuous_projIcc⟩, fun s hs => ⟨hm s hs, by
      show p (a + (projIcc 0 1 zero_le_one s : ℝ) * (b - a)) = _
      rw [projIcc_of_mem _ hs]⟩⟩

/-- Equality of the lengths of the paths on `[0,1]` gives it between any two times. -/
theorem all_of_01 {D D' : ℂ → ℂ → ℝ≥0∞} {O : Set ℂ} (h0 : ∀ x ∈ O, D' x x = 0)
    (H : ∀ q : InteriorPath O, length D q.1 0 1 = length D' q.1 0 1) {p : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hp : ContinuousOn p (Icc a b)) (hpO : ∀ t ∈ Icc a b, p t ∈ O) : length D p a b = length D' p a b := by
  rcases hab.eq_or_lt with rfl | hab
  · have hx := hpO a (by simp)
    have e : length D (fun _ => p a) 0 1 = length D' (fun _ => p a) 0 1 := H ⟨ContinuousMap.const ℝ (p a), fun _ _ => hx⟩
    rw [length_diag (D := D') (c := p a) (h0 _ hx) fun _ _ => rfl] at e
    have h1 : D (p a) (p a) = 0 := le_antisymm ((le_length D (fun _ => p a) zero_le_one).trans e.le) bot_le
    have hc : ∀ t ∈ Icc a a, p t = p a := fun t ht => by rw [le_antisymm ht.2 ht.1]
    rw [length_diag h1 hc, length_diag (h0 _ hx) hc]
  · obtain ⟨q, hq⟩ := exists_piece hab hp
    have e := H ⟨q, fun s hs => by rw [(hq s hs).2]; exact hpO _ (hq s hs).1⟩
    rw [← length_affine _ p hab, ← length_affine _ p hab]
    refine Eq.trans (length_congr fun s hs t ht _ => ?_) (e.trans (length_congr fun s hs t ht _ => ?_))
    · rw [(hq s hs).2, (hq t ht).2]
    · rw [(hq s hs).2, (hq t ht).2]

theorem mt_self (k : DistC) (x : ℂ) : mt k x x = 0 := (isTri_mt (proxy k)).self x (mem_univ x)

/-- On the ball `ball c r` the field `x` is the field `k`, and the local version measures paths as `k` does. -/
structure Chart {U : Window} (x : Fld U) (c : ℂ) (r : ℝ) (k : DistC) : Prop where
  sub : Metric.closedBall c r ⊆ points U
  eq : restrictField (ballW c r) x = restrictTo (ballW c r) k
  len : ∀ (p : ℝ → ℂ) (a b : ℝ), a ≤ b → ContinuousOn p (Icc a b) → (∀ t ∈ Icc a b, p t ∈ Metric.ball c r) →
    length (localProxy U x) p a b = length (mt k) p a b

/-- Every point has a chart by a field with the property `Pk`. -/
def Loc (Pk : DistC → Prop) (U : Window) (x : Fld U) : Prop :=
  ∀ z ∈ points U, ∃ (c : ℂ) (r : ℝ) (k : DistC), z ∈ Metric.ball c r ∧ Pk k ∧ Chart x c r k

/-- A property of almost every field "whole-plane field + continuous function". -/
def AS (Pk : DistC → Prop) : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
  (X : Ω → DistC), IsGFFPlusCont X P → ∀ᵐ ω ∂P, Pk (X ω)

theorem AS.and {A B : DistC → Prop} (hA : AS A) (hB : AS B) : AS fun k => A k ∧ B k :=
  fun Ω _ P _ X hX => (hA Ω P X hX).and (hB Ω P X hX)

theorem loc_ae (hV : LocalVersion localProxy) {G : Fun} (hG : AS (GP G)) {Pk : DistC → Prop} (hP : AS Pk) {U : Window}
    {μ : Measure (Fld U)} (H : LocGFF U μ) : ∀ᵐ x ∂μ, Loc (fun k => GP G k ∧ Pk k) U x := by
  have H' := H
  obtain ⟨z, r, h1, h2, h3⟩ := H'
  have key : ∀ i n : ℕ, ∀ᵐ x ∂μ, ∃ k, (GP G k ∧ Pk k) ∧ Chart x (z i) (r i - 1 / ((n : ℝ) + 1)) k := by
    intro i n
    set r' := r i - 1 / ((n : ℝ) + 1) with hr'
    have hr : r' < r i := by have : 0 < 1 / ((n : ℝ) + 1) := by positivity
                             linarith
    have hWU : ballW (z i) (r i) ≤ U := Metric.ball_subset_closedBall.trans (h1 i)
    have hWW : ballW (z i) r' ≤ ballW (z i) (r i) := Metric.ball_subset_ball hr.le
    have a1 := hV.2.2 U (ballW (z i) r') (hWW.trans hWU) μ H
    have a2 := ae_of_ae_map (Lib.N2_3R.measurable_restrictField hWU).aemeasurable
      (ae_of_real hr (h3 i) (A := fun y => ∃ k, (GP G k ∧ Pk k) ∧ y = restrictTo (ballW (z i) r') k ∧
        ∀ u ∈ ballW (z i) r', ∀ v ∈ ballW (z i) r', localProxy (ballW (z i) r') y u v =
          (proxy k).internal (ballW (z i) r') u v) fun Ω _ P _ X hX => by
        filter_upwards [hG Ω P X hX, hP Ω P X hX, (hV.1 (ballW (z i) r')).2 P X hX] with ω b1 b2 b3
        exact ⟨X ω, ⟨b1, b2⟩, rfl, b3⟩)
    filter_upwards [a1, a2] with x b1 ⟨k, hk, b2, b3⟩
    rw [rest_rest hWW hWU] at b2 b3
    refine ⟨k, hk, (Metric.closedBall_subset_closedBall hr.le).trans (h1 i), b2, fun p a b hab hp hpS => ?_⟩
    refine all_of_01 (O := points (ballW (z i) r')) (fun u _ => mt_self k u) (fun q => ?_) hab hp hpS
    rw [b1 q]
    refine Eq.trans ?_ (length_internal _ hk.1.isLength (ballW (z i) r').isOpen zero_le_one q.1.continuous.continuousOn q.2)
    exact length_congr fun s hs t ht _ => b3 _ (q.2 s hs) _ (q.2 t ht)
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key i)] with x hx w hw
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h2 hw)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 (Metric.mem_ball.1 hi))
  obtain ⟨k, hk, hc⟩ := hx i n
  exact ⟨_, _, k, Metric.mem_ball.2 (by linarith), hk, hc⟩

end CriticalFK.P126
