import CriticalFK.P165Path
import CriticalFK.P165Walk
import CriticalFK.S07DefsCauchy

/-! Gluing time changes, and values and left limits of a redirected path. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S08 F14 P165

/-- Follow `l` before `τ` and `k` afterwards. -/
def glueFun (l k : ℝ≥0 ≃o ℝ≥0) (τ t : ℝ≥0) : ℝ≥0 := if t < τ then l t else l τ + k (t - τ)

lemma glue_strict (l k : ℝ≥0 ≃o ℝ≥0) (τ : ℝ≥0) : StrictMono (glueFun l k τ) := by
  intro s t hst
  unfold glueFun
  by_cases h2 : t < τ
  · rw [ite_eq_left (hst.trans h2), ite_eq_left h2]; exact l.strictMono hst
  · rw [ite_eq_right h2]
    by_cases h1 : s < τ
    · rw [ite_eq_left h1]; exact (l.strictMono h1).trans_le (le_add_of_nonneg_right zero_le)
    · rw [ite_eq_right h1]
      have : s - τ < t - τ := (tsub_lt_tsub_iff_right (not_lt.1 h1)).2 hst
      exact add_lt_add_of_le_of_lt le_rfl (k.strictMono this)

lemma glue_surj (l k : ℝ≥0 ≃o ℝ≥0) (τ : ℝ≥0) : Function.Surjective (glueFun l k τ) := by
  intro y
  by_cases h : y < l τ
  · refine ⟨l.symm y, ?_⟩
    have : l.symm y < τ := (l.symm_apply_lt).2 h
    simp [glueFun, this]
  · refine ⟨τ + k.symm (y - l τ), ?_⟩
    unfold glueFun
    rw [ite_eq_right (by simp), add_tsub_cancel_left, k.apply_symm_apply]
    exact add_tsub_cancel_of_le (not_lt.1 h)

def glue (l k : ℝ≥0 ≃o ℝ≥0) (τ : ℝ≥0) : ℝ≥0 ≃o ℝ≥0 :=
  (glue_strict l k τ).orderIsoOfSurjective _ (glue_surj l k τ)

lemma glue_lt (l k : ℝ≥0 ≃o ℝ≥0) {τ t : ℝ≥0} (h : t < τ) : glue l k τ t = l t := ite_eq_left h
lemma glue_ge (l k : ℝ≥0 ≃o ℝ≥0) {τ t : ℝ≥0} (h : τ ≤ t) : glue l k τ t = l τ + k (t - τ) :=
  ite_eq_right (not_lt.2 h)

variable {v vc : S07.CornerPath} {a : Side} {u : ℝ} {τ : ℝ≥0}

lemma redirect_before (hτ : swallowingTime v (continuumSide a) u = τ) {t : ℝ≥0} (h : t < τ) :
    (redirectCorner v vc a u).2.val t = redirectSplit (v.2.val t) a u := by
  rw [redirect_values]
  simp only [redirectedValues, hτ, ENNReal.coe_lt_coe, h, ite_true]

lemma redirect_later (hτ : swallowingTime v (continuumSide a) u = τ) {t : ℝ≥0} (h : τ ≤ t) :
    (redirectCorner v vc a u).2.val t = vc.2.val (t - τ) := by
  rw [redirect_values]
  simp only [redirectedValues, hτ, ENNReal.coe_lt_coe, not_lt.2 h, ite_false, ENNReal.toNNReal_coe]

/-- Translation of a side by the redirection. -/
def moved (a e : Side) (u : ℝ) : ℝ := if e = a then -u else u

lemma split_side (z : ℝ × ℝ) (a e : Side) (u : ℝ) :
    S07.coordinate (continuumSide e) (redirectSplit z a u) =
      S07.coordinate (continuumSide e) z + moved a e u := by
  cases a <;> cases e <;> simp [redirectSplit, S07.coordinate, continuumSide, moved, sub_eq_add_neg]

lemma side_before (hτ : swallowingTime v (continuumSide a) u = τ) (e : Side) {t : ℝ≥0} (h : t < τ) :
    S07.sidePath (redirectCorner v vc a u) (continuumSide e) t =
      S07.sidePath v (continuumSide e) t + moved a e u := by
  unfold S07.sidePath; rw [redirect_before hτ h, split_side]

lemma side_later (hτ : swallowingTime v (continuumSide a) u = τ) (e : S07.Side) {t : ℝ≥0}
    (h : τ ≤ t) : S07.sidePath (redirectCorner v vc a u) e t = S07.sidePath vc e (t - τ) := by
  unfold S07.sidePath; rw [redirect_later hτ h]

lemma left_eq {f : ℝ≥0 → ℝ} {t : ℝ≥0} (ht : 0 < t) {L : ℝ} (h : Tendsto f (𝓝[<] t) (𝓝 L)) :
    Function.leftLim f t = L := by
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  exact leftLim_eq_of_tendsto h

lemma left_before (hτ : swallowingTime v (continuumSide a) u = τ) (e : Side) {t : ℝ≥0}
    (h0 : 0 < t) (h : t ≤ τ) :
    S07.sideLeft (redirectCorner v vc a u) (continuumSide e) t =
      S07.sideLeft v (continuumSide e) t + moved a e u := by
  refine left_eq h0 ?_
  have h1 : Tendsto (fun s => S07.sidePath v (continuumSide e) s + moved a e u) (𝓝[<] t)
      (𝓝 (S07.sideLeft v (continuumSide e) t + moved a e u)) :=
    ((side_cadlag v _).tendsto_nhdsLT_leftLim t).add_const _
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (side_before hτ e (lt_of_lt_of_le hs h)).symm

lemma left_later (hτ : swallowingTime v (continuumSide a) u = τ) (e : S07.Side) {r : ℝ≥0}
    (h0 : 0 < r) :
    S07.sideLeft (redirectCorner v vc a u) e (τ + r) = S07.sideLeft vc e r := by
  refine left_eq (by positivity) ?_
  have h1 := (side_cadlag vc e).tendsto_nhdsLT_leftLim r
  have h2 : Tendsto (fun s : ℝ≥0 => s - τ) (𝓝[<] (τ + r)) (𝓝[<] r) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ≥0 => s - τ) (𝓝 (τ + r)) (𝓝 (τ + r - τ)) :=
        (continuous_id.sub continuous_const).tendsto _
      rw [add_tsub_cancel_left] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s < τ + r := hs
      rcases le_total τ s with h | h
      · exact (tsub_lt_iff_left h).2 hs'
      · simp only [mem_Iio, tsub_eq_zero_of_le h]; exact h0
  refine (h1.comp h2).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show τ < τ + r from
    lt_add_of_pos_right _ h0))] with s hs
  exact (side_later hτ e (le_of_lt hs)).symm

end CriticalFK.P166
