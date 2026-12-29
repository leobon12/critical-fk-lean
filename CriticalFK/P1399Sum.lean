import CriticalFK.P1399Core
import CriticalFK.P1399Kl
import CriticalFK.P395Conflicts

/-! P1399: a sum of logarithms over one separated list, split into three lists without conflict
between rings and blocks. -/
noncomputable section
open MeasureTheory Set
open scoped ENNReal Classical BigOperators
namespace CriticalFK.P1399
open I01 F14 S08

theorem lg_split (S : Finset ℤ) (a : ℤ → ℝ≥0∞) (col : ℤ → Fin 3) {K : ℝ} (hK : 0 ≤ K)
    (G : Finset ℤ → ℝ≥0∞)
    (hG : ∀ J ⊆ S, (∀ i ∈ J, ∀ j ∈ J, col i = col j) → ∏ i ∈ J, a i ≤ G J) :
    ∑ i ∈ S, lg (a i) ≤
      3 * (ENNReal.ofReal K + ENNReal.ofReal (Real.exp (-K)) * ∑ J ∈ S.powerset, G J) := by
  have key : ∀ k : Fin 3, ∑ i ∈ S.filter (fun i => col i = k), lg (a i) ≤
      ENNReal.ofReal K + ENNReal.ofReal (Real.exp (-K)) * ∑ J ∈ S.powerset, G J := by
    intro k
    refine (sum_lg _ a hK).trans (add_le_add le_rfl (mul_le_mul_right ?_ _))
    rw [Finset.prod_one_add]
    refine (Finset.sum_le_sum fun J hJ => ?_).trans
      (Finset.sum_le_sum_of_subset (Finset.powerset_mono.2 (Finset.filter_subset _ S)))
    have hJ' := Finset.mem_powerset.1 hJ
    exact hG J (hJ'.trans (Finset.filter_subset _ S)) fun i hi j hj =>
      (Finset.mem_filter.1 (hJ' hi)).2.trans (Finset.mem_filter.1 (hJ' hj)).2.symm
  rw [← Finset.sum_fiberwise S col]
  refine (Finset.sum_le_sum fun k _ => key k).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

theorem colour (S : Finset ℤ) (bl : ℤ → ℕ → Prop) (u : ℤ → ℕ)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ k, bl i k → bl j k → False) :
    ∃ col : ℤ → Fin 3, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → col i = col j → ¬ bl j (u i) := by
  let q : S ≃ Fin S.card := S.equivFin
  let next : Fin S.card → Option (Fin S.card) := fun i =>
    if h : ∃ j, j ≠ i ∧ bl (q.symm j).1 (u (q.symm i).1) then some h.choose else none
  have hself : ∀ i, next i ≠ some i := fun i h => by
    simp only [next] at h
    split_ifs at h with h1
    exact h1.choose_spec.1 (Option.some.inj h)
  obtain ⟨c, hc⟩ := P395.U10_4_conflicts_of _ next hself
  refine ⟨fun i => if h : i ∈ S then c (q ⟨i, h⟩) else 0, fun i hi j hj hij hcol hb => ?_⟩
  simp only [dite_eq_left hi, dite_eq_left hj] at hcol
  have hne : q ⟨j, hj⟩ ≠ q ⟨i, hi⟩ := fun h => hij (congrArg Subtype.val (q.injective h)).symm
  have h1 : ∃ k, k ≠ q ⟨i, hi⟩ ∧ bl (q.symm k).1 (u (q.symm (q ⟨i, hi⟩)).1) :=
    ⟨q ⟨j, hj⟩, hne, by simpa using hb⟩
  have h2 : h1.choose = q ⟨j, hj⟩ := by
    have h3 := h1.choose_spec
    by_contra h4
    refine hd _ (q.symm h1.choose).2 j hj (fun h5 => h4 ?_) _ h3.2 (by simpa using hb)
    rw [← q.apply_symm_apply h1.choose]
    exact congrArg q (Subtype.ext h5)
  exact hc _ _ (by simp only [next, dite_eq_left h1, h2]) hcol

variable (e : PassageCase) (r P : ℤ → ℝ)

/-- The ratio of a good level, and zero otherwise. -/
def tilt (F : ℤ → P577.MainContents → ℝ≥0∞) (T : SegmentTrace) (t : ℕ) (i : ℤ) : ℝ≥0∞ :=
  if Good e (r i) (P i) T t then F i (contents e (r i) (P i) T t) else 0

theorem level_sum (hf : e.kind = .positive → e.half.forward = false)
    (hD : 0 ≤ e.regime.D ∧ 10 * e.regime.D < e.regime.exterior)
    (S : Finset ℤ) (F : ℤ → P577.MainContents → ℝ≥0∞)
    (hs : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Sep e r P i j ∨ Sep e r P j i) {K : ℝ} (hK : 0 ≤ K)
    (T : SegmentTrace) (t : ℕ) :
    ∑ i ∈ S, lg (tilt e r P F T t i) ≤ 3 * (ENNReal.ofReal K + ENNReal.ofReal (Real.exp (-K)) *
      ∑ J ∈ S.powerset, gain e r P J F T t) := by
  obtain ⟨col, hcol⟩ := colour S (fun i => InBlk e (r i) t) (fun i => (apOf e (r i) T t).step)
    fun i hi j hj hij k h h' => sep_blk e r P (hs i hi j hj hij) t k h h'
  refine lg_split S _ col hK _ fun J hJ hJc => ?_
  by_cases hg : ∀ i ∈ J, Good e (r i) (P i) T t
  · refine le_of_eq ?_
    have hA : Adm e r P J T t := ⟨hg, fun hk i hi j hj hb => by
      by_cases hij : i = j
      · subst hij
        obtain ⟨-, -, h3, -⟩ := seam_facts e (r i) (P i) (hg i hi) hk (hf hk) hD
        unfold InBlk at hb
        omega
      · exact hcol i (hJ hi) j (hJ hj) hij (hJc i hi j hj) hb⟩
    rw [gain, ite_eq_left hA]
    exact Finset.prod_congr rfl fun i hi => ite_eq_left (hg i hi)
  · push Not at hg
    obtain ⟨i, hi, h⟩ := hg
    rw [Finset.prod_eq_zero hi (ite_eq_right h)]
    exact zero_le

end CriticalFK.P1399
