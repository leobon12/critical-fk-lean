import CriticalFK.P1661
import CriticalFK.P909Root
import CriticalFK.P907Life
import CriticalFK.P1062Clock
import CriticalFK.P966Sweeps
import CriticalFK.P1694Eval

/-! P1560: the paths of a compact set have a bounded number of large jumps before a fixed time. Hence a
peeling word has few large steps, uniformly over the splits which are not pinched. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1560
open F14 S08 GMCTilings
open P967 (routePath)

/-- Near one path: every large difference over a cell of a grid contains a point of one fixed finite set. -/
theorem few_local (w₀ : S12.SidePath) (T : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ᶠ w in 𝓝 w₀, ∀ (m : ℝ≥0) (I : Finset ℕ),
      (∀ i ∈ I, ((i + 1 : ℕ) : ℝ≥0) * m ≤ T ∧ δ ≤ dist (w ((i : ℝ≥0) * m)) (w (((i + 1 : ℕ) : ℝ≥0) * m))) →
        I.card ≤ N := by
  obtain ⟨F, hF⟩ := w₀.exists_partition (T + 1) (ε := δ / 4) (by positivity)
  refine ⟨F.card, ?_⟩
  have h := CadlagPath.tendsto_iff_forall_timeChange.1 (tendsto_id (α := S12.SidePath) (x := 𝓝 w₀))
    (min 1 (δ / 4)) (by positivity) (T + 1)
  filter_upwards [h] with w ⟨l, h1, h2⟩ m I hI
  have back : ∀ s ≤ T, l.symm s ≤ T + 1 := fun s hs => by
    have h3 := (abs_le.1 (h1 (l.symm s))).1
    rw [l.apply_symm_apply] at h3
    have h4 : (s : ℝ) ≤ T := by exact_mod_cast hs
    have h5 := min_le_left (1 : ℝ) (δ / 4)
    have h6 : ((l.symm s : ℝ≥0) : ℝ) ≤ T + 1 := by linarith
    exact_mod_cast h6
  have near : ∀ s ≤ T, dist (w s) (w₀ (l.symm s)) ≤ δ / 4 := fun s hs => by
    have h3 := h2 (l.symm s) (back s hs)
    rw [l.apply_symm_apply] at h3
    exact h3.trans (min_le_right _ _)
  have key : ∀ i ∈ I, ∃ f ∈ F, (i : ℝ≥0) * m < l f ∧ l f ≤ ((i + 1 : ℕ) : ℝ≥0) * m := by
    intro i hi
    obtain ⟨h3, h4⟩ := hI i hi
    have hle : (i : ℝ≥0) * m ≤ ((i + 1 : ℕ) : ℝ≥0) * m := by gcongr; omega
    by_contra hcon
    push Not at hcon
    have h5 := hF (l.symm ((i : ℝ≥0) * m)) (l.symm (((i + 1 : ℕ) : ℝ≥0) * m)) (back _ (hle.trans h3)) (back _ h3)
      fun f hf => by
        rw [l.le_symm_apply, l.le_symm_apply]
        refine ⟨fun h => h.trans hle, fun h => ?_⟩
        by_contra h6
        exact absurd h (not_le.2 (hcon f hf (not_le.1 h6)))
    have h6 := near _ (hle.trans h3)
    have h7 := near _ h3
    have h8 := dist_triangle4_right (w ((i : ℝ≥0) * m)) (w (((i + 1 : ℕ) : ℝ≥0) * m))
      (w₀ (l.symm ((i : ℝ≥0) * m))) (w₀ (l.symm (((i + 1 : ℕ) : ℝ≥0) * m)))
    linarith
  choose! f hf1 hf2 hf3 using key
  refine Finset.card_le_card_of_injOn f hf1 fun i hi i' hi' he => ?_
  have aux : ∀ a ∈ I, ∀ b ∈ I, f a = f b → ¬ a < b := fun a ha b hb hab hlt => by
    have h3 := hf3 a ha
    have h4 := hf2 b hb
    rw [hab] at h3
    have h5 : ((a + 1 : ℕ) : ℝ≥0) * m ≤ (b : ℝ≥0) * m := by gcongr; omega
    exact absurd (h4.trans_le (h3.trans h5)) (lt_irrefl _)
  exact le_antisymm (not_lt.1 (aux i' hi' i hi he.symm)) (not_lt.1 (aux i hi i' hi' he))

/-- The same for all paths of a compact set. -/
theorem few_jumps {S : Set S12.SidePath} (hS : IsCompact S) (T : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ w ∈ S, ∀ (m : ℝ≥0) (I : Finset ℕ),
      (∀ i ∈ I, ((i + 1 : ℕ) : ℝ≥0) * m ≤ T ∧ δ ≤ dist (w ((i : ℝ≥0) * m)) (w (((i + 1 : ℕ) : ℝ≥0) * m))) →
        I.card ≤ N := by
  choose N hN using fun w₀ => few_local w₀ T hδ
  obtain ⟨t, -, ht⟩ := hS.elim_nhds_subcover _ fun w _ => hN w
  refine ⟨t.sup N, fun w hw m I hI => ?_⟩
  obtain ⟨w₀, h1, h2⟩ := mem_iUnion₂.1 (ht hw)
  exact (h2 m I hI).trans (Finset.le_sup (f := N) h1)

/-- Places of the steps whose detached disk has perimeter at least θ. -/
def bigSteps (θ : ℝ) (w : List Step) : Finset ℕ :=
  (Finset.range w.length).filter fun i => ∃ a, w[i]? = some a ∧ θ ≤ a.child

theorem route_at {P : ℝ} (hP : 1 < P) (b : SideLengths) (w : List Step) (n : ℕ) :
    routePath P (b,w) ((n : ℝ≥0) * P163.clockMesh P) =
      WithLp.toLp 2 ![(((runLengths b (w.take n)).getD b).left : ℝ) / P,
        (((runLengths b (w.take n)).getD b).right : ℝ) / P] := by
  have h := P163.clockMesh_pos hP
  unfold routePath
  rw [P661.sidesPath_apply hP, mul_div_cancel_right₀ _ h.ne', Nat.floor_natCast]

/-- The side sum is a Lipschitz function of the point. -/
theorem dist_ge (a b c d : ℝ) :
    |(a + b) - (c + d)| ≤ 2 * dist (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![c, d]) := by
  have h : ∀ i : Fin 2, |(![a, b] : Fin 2 → ℝ) i - (![c, d] : Fin 2 → ℝ) i| ≤
      dist (WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![c, d]) := fun i => by
    rw [dist_eq_norm]
    exact PiLp.norm_apply_le (WithLp.toLp 2 ![a, b] - WithLp.toLp 2 ![c, d] : EuclideanSpace ℝ (Fin 2)) i
  have h0 := h 0
  have h1 := h 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  calc |(a + b) - (c + d)| = |(a - c) + (b - d)| := by congr 1; ring
    _ ≤ |a - c| + |b - d| := abs_add_le _ _
    _ ≤ _ := by linarith

/-- A step with a large disk and no unbalanced ring changes the side sum by a large amount. -/
theorem step_jump {b c : SideLengths} {a : Step} (h : lengthStep b a = some c) {θ : ℝ} (hθ : 12 ≤ θ)
    (ha : θ ≤ a.child) {K : ℕ} (hK : (K : ℝ) ≤ θ) (ho : ¬ P909.Odd K (1/2) a) :
    θ / 2 ≤ |(b.perimeter : ℝ) - c.perimeter| := by
  have hp := P480.step_perimeter h
  cases a with
  | bridge s j =>
    have h1 : (c.perimeter : ℝ) + j + 2 = b.perimeter := by exact_mod_cast hp.2
    simp only [Step.child] at ha
    refine le_trans ?_ (le_abs_self _)
    linarith
  | face s runs =>
    have h1 : (c.perimeter : ℝ) + 2 = b.perimeter + runs.length := by exact_mod_cast hp.2.2
    simp only [Step.child] at ha
    have h2 : K ≤ runs.sum := by exact_mod_cast hK.trans ha
    have h3 : ¬ RingDiscrepancy runs (1/2) := fun h => ho ⟨Or.inr h2, h⟩
    unfold RingDiscrepancy at h3
    push Not at h3
    have h4 := (abs_le.1 (h3 runs.length le_rfl)).2
    have h5 : (0 : ℝ) < runs.length := by exact_mod_cast hp.1
    rw [List.take_length, div_self h5.ne', sub_le_iff_le_add, div_le_iff₀ h5] at h4
    rw [abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith

/-- The clock at a comparable or smaller perimeter. -/
theorem clock_le {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ P : ℝ in atTop, ∀ p : ℕ, 2 ≤ p → (p : ℝ) ≤ δ * P →
    F05.peelingTime p ≤ 4 * δ * F05.peelingTime P := by
  have hc := tendsto_nat_ceil_atTop (α := ℝ)
  filter_upwards [hc.eventually (P907.clock_small hδ), eventually_ge_atTop 3] with P h1 h2 p hp hpk
  have h3 := Nat.le_ceil P
  have h4 := Nat.ceil_lt_add_one (by linarith : 0 ≤ P)
  refine (h1 p hp (hpk.trans (by gcongr))).trans ?_
  have hl : 0 < Real.log P := Real.log_pos (by linarith)
  have h5 : F05.peelingTime (⌈P⌉₊ : ℝ) ≤ 2 * F05.peelingTime P := by
    unfold F05.peelingTime
    calc Real.pi ^ 2 / 2 * (⌈P⌉₊ : ℝ) / Real.log ⌈P⌉₊ ≤ Real.pi ^ 2 / 2 * (2 * P) / Real.log P := by
          gcongr; linarith
      _ = _ := by ring
  nlinarith

end CriticalFK.P1560
