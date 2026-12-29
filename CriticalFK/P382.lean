import CriticalFK.S18StatementsVisits
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! P382: the interval lemma U9.5d and the scalar contradiction U9.5e, without hypotheses. -/

noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal Classical
namespace CriticalFK.P382

/-- Double counting: the closed intervals through one point lie in a window of length `2B`. -/
theorem depth_bound {n M : ℕ} {B b : ℝ} {l r : Fin n → ℝ} {occ : Fin n → Set ℝ}
    (hB : 0 < B) (hb : 0 < b)
    (h : ∀ i, l i ≤ r i ∧ r i - l i ≤ B ∧ MeasurableSet (occ i) ∧
      occ i ⊆ Icc (l i) (r i) ∧ ENNReal.ofReal b ≤ volume (occ i))
    (hM : ∀ t : ℝ, (Finset.univ.filter (fun i => t ∈ occ i)).card ≤ M) (t : ℝ) :
    ((Finset.univ.filter (fun i => t ∈ Icc (l i) (r i))).card : ℝ) * b ≤ 2 * M * B := by
  set S := Finset.univ.filter (fun i => t ∈ Icc (l i) (r i)) with hS
  have hsub : ∀ i ∈ S, occ i ⊆ Icc (t - B) (t + B) := by
    intro i hi x hx
    have h1 : t ∈ Icc (l i) (r i) := by simpa [hS] using hi
    have h2 := (h i).2.2.2.1 hx
    have h3 := (h i).2.1
    exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1, h2.2]⟩
  have key : (S.card : ℝ≥0∞) * ENNReal.ofReal b ≤ M * ENNReal.ofReal (2 * B) := by
    calc (S.card : ℝ≥0∞) * ENNReal.ofReal b = ∑ _i ∈ S, ENNReal.ofReal b := by simp
      _ ≤ ∑ i ∈ S, volume (occ i) := Finset.sum_le_sum fun i _ => (h i).2.2.2.2
      _ = ∑ i ∈ S, ∫⁻ x in Icc (t - B) (t + B), (occ i).indicator 1 x := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [lintegral_indicator_one (h i).2.2.1, Measure.restrict_apply (h i).2.2.1,
            inter_eq_left.2 (hsub i hi)]
      _ = ∫⁻ x in Icc (t - B) (t + B), ∑ i ∈ S, (occ i).indicator 1 x :=
          (lintegral_finsetSum _ fun i _ => measurable_one.indicator (h i).2.2.1).symm
      _ ≤ ∫⁻ _x in Icc (t - B) (t + B), (M : ℝ≥0∞) := by
          refine lintegral_mono fun x => ?_
          have e : ∑ i ∈ S, (occ i).indicator (1 : ℝ → ℝ≥0∞) x
              = ((S.filter (fun i => x ∈ occ i)).card : ℝ≥0∞) := by
            simp [Set.indicator_apply]
          rw [e]
          refine Nat.cast_le.2 (le_trans (Finset.card_le_card ?_) (hM x))
          exact Finset.filter_subset_filter _ (Finset.subset_univ S)
      _ = M * ENNReal.ofReal (2 * B) := by
          rw [setLIntegral_const, Real.volume_Icc]; congr 2; ring
  have h2 := ENNReal.toReal_mono (by finiteness) key
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hb.le,
    ENNReal.toReal_ofReal (by positivity)] at h2
  simp only [ENNReal.toReal_natCast] at h2
  linarith

/-- Greedy coloring in the order of the left end points. -/
theorem greedy {ι : Type*} [Fintype ι] (l r : ι → ℝ) (Q : ℕ) (hQ : 0 < Q)
    (h : ∀ t : ℝ, (Finset.univ.filter (fun i => t ∈ Icc (l i) (r i))).card < Q)
    (s : Finset ι) : ∃ c : ι → Fin Q, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → c i = c j →
      Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j)) := by
  induction s using Finset.induction_on_max_value l with
  | empty => exact ⟨fun _ => ⟨0, hQ⟩, by simp⟩
  | insert a s ha hmax ih =>
    obtain ⟨c, hc⟩ := ih
    obtain ⟨q, hq⟩ : ∃ q : Fin Q,
        q ∉ (Finset.univ.filter (fun i => l a ∈ Icc (l i) (r i))).image c := by
      by_contra hcon
      push Not at hcon
      have h1 := Finset.card_le_card (fun q _ => hcon q : (Finset.univ : Finset (Fin Q)) ⊆ _)
      have h2 := h1.trans Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_fin] at h2
      exact absurd (h (l a)) (not_lt.2 h2)
    have new : ∀ j ∈ s, c j = q → Disjoint (Ioo (l a) (r a)) (Ioo (l j) (r j)) := by
      intro j hj hjq
      rw [Set.disjoint_left]
      intro x hx hy
      exact hq (Finset.mem_image.2 ⟨j, by
        simpa using ⟨hmax j hj, (hx.1.trans hy.2).le⟩, hjq⟩)
    refine ⟨Function.update c a q, ?_⟩
    intro i hi j hj hij hcol
    rcases Finset.mem_insert.1 hi with rfl | hi' <;> rcases Finset.mem_insert.1 hj with rfl | hj'
    · exact absurd rfl hij
    · rw [Function.update_self, Function.update_of_ne hij.symm] at hcol
      exact new j hj' hcol.symm
    · rw [Function.update_self, Function.update_of_ne hij] at hcol
      exact (new i hi' hcol).symm
    · have hia : i ≠ a := fun e => ha (e ▸ hi')
      have hja : j ≠ a := fun e => ha (e ▸ hj')
      rw [Function.update_of_ne hia, Function.update_of_ne hja] at hcol
      exact hc i hi' j hj' hij hcol

/-- U9.5d, pp.169–170. -/
theorem U9_5d_of : CriticalFK.S18.U9_5d := by
  intro n M B b l r occ hB hb h hM
  have hd := depth_bound hB hb h hM
  refine ⟨hd, ⌊2 * M * B / b⌋₊ + 1, ?_⟩
  obtain ⟨c, hc⟩ := greedy l r (⌊2 * M * B / b⌋₊ + 1) (Nat.succ_pos _)
    (fun t => Nat.lt_succ_of_le (Nat.le_floor ((le_div_iff₀ hb).2 (hd t)))) Finset.univ
  refine ⟨c, ?_, fun i j => hc i (Finset.mem_univ i) j (Finset.mem_univ j)⟩
  push_cast
  linarith [Nat.floor_le (show (0 : ℝ) ≤ 2 * M * B / b by positivity)]

/-- U9.5e, p.170. -/
theorem U9_5e_of : CriticalFK.S18.U9_5e := by
  intro c₀ Λ C₂ η A p hc hΛ hC hA hp _ hη' ε hε hev
  have hlim : Tendsto (fun N => Λ * C₂ * η * (p + ε N)) atTop (𝓝 (Λ * C₂ * η * (p + 0))) :=
    (hε.const_add p).const_mul _
  have hle : c₀ * p ≤ Λ * C₂ * η * (p + 0) := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [hev, eventually_gt_atTop 0] with N hN hN0
    have hN0' : (0 : ℝ) < N := by exact_mod_cast hN0
    refine le_of_mul_le_mul_right ?_ (mul_pos hA hN0')
    calc c₀ * p * (A * N) = c₀ * A * p * N := by ring
      _ ≤ _ := hN
      _ = _ := by ring
  rw [lt_div_iff₀ (by positivity)] at hη'
  nlinarith [mul_pos hc hp, mul_lt_mul_of_pos_right hη' hp]

end CriticalFK.P382
