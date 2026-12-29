import CriticalFK.P122Tilt
import CriticalFK.S06StatementsBoundary

/-! The deterministic transfer: too many visits at some boundary point `z` give, at the first
excess, a mesh centre of that scale with a survived path, an endpoint in the enlarged band and as
many visits to it. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical

namespace CriticalFK.P122
open CriticalFK.P95 CriticalFK.S04 CriticalFK.S06

/-- What is used of the grid event: the barrier, regular averages at the integer scales, and the
oscillation test at the mesh centres. -/
structure Good (y C : ℝ) (h : PlaneField) : Prop where
  barrier : h ∈ barrier y
  cont : ∀ n : ℕ, Continuous fun x : ℝ => semicircleAverage h n x
  osc : ∀ n : ℕ, ∀ x ∈ meshCenters n, oscillation 10 (n + 4) x h ≤ C + (X h n x + y) / 3

lemma scale_pos (n : ℕ) : 0 < scale n := Real.exp_pos _

lemma scale_eq (n : ℕ) : scale n = Real.exp (-(((n + 4 : ℕ)) : ℝ)) := by
  unfold scale; push_cast; rfl

lemma scale_le (n : ℕ) : scale n ≤ 1 / 4 := by
  have h1 : scale n ≤ Real.exp (-4) := Real.exp_le_exp.2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h2 : (4 : ℝ) ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
  refine h1.trans ?_
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) h2

lemma scale_anti {m n : ℕ} (h : m ≤ n) : scale n ≤ scale m := by
  have : (m : ℝ) ≤ n := by exact_mod_cast h
  exact Real.exp_le_exp.2 (by linarith)

lemma mesh_near (n : ℕ) (z : ℝ) : mesh n z ≤ z ∧ z < mesh n z + scale n := by
  have hs := scale_pos n
  have h1 := Int.floor_le (z / scale n)
  have h2 := Int.lt_floor_add_one (z / scale n)
  rw [le_div_iff₀ hs] at h1
  rw [div_lt_iff₀ hs] at h2
  unfold mesh
  constructor <;> nlinarith

lemma mesh_mem (n : ℕ) {z : ℝ} (hz : z ∈ testInterval) : mesh n z ∈ meshCenters n := by
  obtain ⟨h1, h2⟩ := mesh_near n z
  have h3 := scale_le n
  have hz1 := hz.1
  have hz2 := hz.2
  refine ⟨⌊z / scale n⌋, by unfold mesh; ring, ?_, ?_⟩ <;> linarith

lemma center_enlarged {n : ℕ} {x : ℝ} (hx : x ∈ meshCenters n) : x ∈ enlargedInterval := by
  obtain ⟨j, -, h⟩ := hx; exact h

lemma le_oscillation {y C : ℝ} {h : PlaneField} (H : Good y C h) {n : ℕ} {q u : ℝ}
    (hu : u ∈ enlargedInterval) (hd : |u - q| ≤ 10 * scale n) :
    |semicircleAverage h ((n + 4 : ℕ) : ℝ) u - semicircleAverage h ((n + 4 : ℕ) : ℝ) q| ≤
      oscillation 10 (n + 4) q h := by
  rw [abs_le] at hd
  rw [scale_eq] at hd
  refine le_csSup ?_ ⟨u, ⟨hu, by linarith [hd.1], by linarith [hd.2]⟩, rfl⟩
  refine IsCompact.bddAbove (IsCompact.image ?_ ?_)
  · exact isCompact_Icc.inter isCompact_Icc
  · exact ((H.cont (n + 4)).sub continuous_const).abs

lemma X_nonneg {y C : ℝ} {h : PlaneField} (H : Good y C h) (n : ℕ) {x : ℝ}
    (hx : x ∈ enlargedInterval) : 0 ≤ X h n x + y := by
  have := H.barrier (n + 4) (by omega) x hx
  unfold X
  push_cast at this
  linarith

lemma X_sub (h : PlaneField) (n : ℕ) (u q : ℝ) :
    X h n u - X h n q = semicircleAverage h ((n + 4 : ℕ) : ℝ) q -
      semicircleAverage h ((n + 4 : ℕ) : ℝ) u := by
  unfold X; push_cast; ring

/-- One counted level, carried from `z` to a nearby point `p`. -/
lemma transfer_level {y C : ℝ} {h : PlaneField} (H : Good y C h) {n : ℕ} {z p J : ℝ}
    (hz : z ∈ testInterval) (hp : p ∈ enlargedInterval) (hd : |p - z| ≤ scale n)
    (hJ : X h n z + y ≤ J) : X h n p + y ≤ 2 * J + 3 * C := by
  obtain ⟨h1, h2⟩ := mesh_near n z
  have hs := scale_pos n
  have hq := mesh_mem n hz
  have hz' : z ∈ enlargedInterval := ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have o := H.osc n _ hq
  have a1 := le_oscillation H (n := n) (q := mesh n z) hz' (by rw [abs_le]; constructor <;> linarith)
  have a2 := le_oscillation H (n := n) (q := mesh n z) hp (by
    rw [abs_le] at hd ⊢; constructor <;> linarith [hd.1, hd.2])
  have e1 := X_sub h n z (mesh n z)
  have e2 := X_sub h n p (mesh n z)
  rw [abs_le] at a1 a2
  linarith [a1.1, a1.2, a2.1, a2.2]

/-- **First excess.** -/
theorem first_excess {y C : ℝ} {h : PlaneField} (H : Good y C h) {z J a : ℝ}
    (ha : 2 * J + 3 * C ≤ a) (hz : z ∈ testInterval) (k : ℕ) (hk : (k : ℝ≥0∞) < visitCount h z y J) :
    ∃ n : ℕ, ∃ p ∈ meshCenters (n + 1), (∀ i : ℕ, 1 ≤ i → i ≤ n + 5 →
        0 ≤ 2 * (i : ℝ) - path p h i + y) ∧
      2 * ((n + 5 : ℕ) : ℝ) - path p h (n + 5) + y ≤ a ∧
      k ≤ cnt a (n + 1) (heights y (path p h)) := by
  let f : ℕ → Prop := fun n => X h (n + 1) z + y ∈ Icc 0 J
  let v : ℕ → ℕ := fun N => ((Finset.range N).filter f).card
  have hex : ∃ N, k < v N := by
    by_contra hc
    push Not at hc
    refine absurd hk (not_lt.2 ?_)
    unfold visitCount
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    have h2 : ∑ n ∈ Finset.range N, (if f n then (1 : ℝ≥0∞) else 0) = (v N : ℝ≥0∞) := by
      simp only [v, Finset.card_filter]; push_cast; rfl
    refine (le_of_eq h2).trans ?_
    exact_mod_cast hc N
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
    have := Nat.find_spec hex
    rw [h0] at this
    simp [v] at this
  have hlast : k < v (n + 1) := hn ▸ Nat.find_spec hex
  have hprev : v n ≤ k := not_lt.1 (Nat.find_min hex (by omega))
  have hsucc : v (n + 1) = v n + if f n then 1 else 0 := by
    simp only [v, Finset.card_filter, Finset.sum_range_succ]
  have hfn : f n := by
    by_contra hf
    rw [ite_eq_right hf] at hsucc
    omega
  have hp := mesh_mem (n + 1) hz
  have hpe := center_enlarged hp
  obtain ⟨m1, m2⟩ := mesh_near (n + 1) z
  have hsurv : ∀ i : ℕ, 1 ≤ i → 0 ≤ 2 * (i : ℝ) - path (mesh (n + 1) z) h i + y := fun i hi => by
    have := H.barrier i hi _ hpe
    unfold path; linarith
  have hcount : ∀ i ≤ n, f i → heights y (path (mesh (n + 1) z) h) i ≤ a := by
    intro i hi hfi
    have hs := scale_anti (show i + 1 ≤ n + 1 by omega)
    have hd : |mesh (n + 1) z - z| ≤ scale (i + 1) := by
      have := scale_pos (i + 1)
      rw [abs_le]
      constructor <;> linarith
    refine le_trans (le_trans (le_of_eq ?_) (transfer_level H hz hpe hd hfi.2)) ha
    unfold heights path X
    push_cast
    ring_nf
  refine ⟨n, mesh (n + 1) z, hp, fun i hi _ => hsurv i hi, hcount n le_rfl hfn, ?_⟩
  refine hlast.le.trans (Finset.card_le_card fun i hi => ?_)
  rw [Finset.mem_filter, Finset.mem_range] at hi ⊢
  exact ⟨hi.1, fun j _ => hsurv (j + 5) (by omega), hcount i (by omega) hi.2⟩

end CriticalFK.P122
