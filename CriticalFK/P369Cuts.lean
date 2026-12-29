import CriticalFK.P369Budgets

noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P369
open S17

/-- Equal blocks, clipped at the last vertex; every edge is charged once. -/
def cut (m L i : ℕ) : ℕ := min (i * (L / m + 1)) L

lemma cut_mono (m L : ℕ) : Monotone (cut m L) :=
  fun _ _ h => min_le_min_right _ (Nat.mul_le_mul_right _ h)

@[simp] lemma cut_zero (m L : ℕ) : cut m L 0 = 0 := by simp [cut]
@[simp] lemma cut_last {m : ℕ} (hm : 0 < m) (L : ℕ) : cut m L m = L := by
  exact min_eq_right (Nat.lt_mul_div_succ L hm).le
lemma cut_le (m L i : ℕ) : cut m L i ≤ L := min_le_right _ _

lemma cut_increment (m L i : ℕ) : cut m L (i + 1) - cut m L i ≤ L / m + 1 := by
  apply Nat.sub_le_iff_le_add.mpr
  unfold cut
  by_cases h : i * (L / m + 1) ≤ L
  · rw [min_eq_left h]
    exact (min_le_left _ _).trans_eq (by ring)
  · rw [min_eq_right (not_le.mp h).le]
    exact (min_le_right _ _).trans (Nat.le_add_left _ _)


lemma cut_increment_mul {m L : ℕ} (h : m ≤ L) (i : ℕ) :
    m * (cut m L (i + 1) - cut m L i) ≤ 2 * L := by
  calc
    _ ≤ m * (L / m + 1) := Nat.mul_le_mul_left _ (cut_increment m L i)
    _ = m * (L / m) + m := by ring
    _ ≤ L + L := Nat.add_le_add (Nat.mul_div_le L m) h
    _ = 2 * L := by omega

lemma cut_sum {m : ℕ} (hm : 0 < m) (L : ℕ) :
    ∑ i ∈ Finset.range m, (cut m L (i + 1) - cut m L i) = L := by
  simpa only [cut_zero, cut_last hm, Nat.sub_zero] using Finset.sum_range_tsub (cut_mono m L) m

lemma cost_part {Ω O W} {E : PassageData Ω O W} (hE : E.WalkLaws)
    {ω : Ω} {j : ℕ} {w : W j} (hw : E.available ω j w)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ E.edges ω j w) :
    E.cost ω j (E.part j w a b) = ENNReal.ofReal (((b - a : ℕ) : ℝ) / E.denominator j) := by
  simp only [PassageData.cost, (hE ω j w hw).2.2.1 a b hab hb |>.2.1]

lemma cost_cuts_sum {Ω O W} {E : PassageData Ω O W} (hE : E.WalkLaws)
    (hpos : E.PositiveUnits) {ω : Ω} {j : ℕ} {w : W j}
    (hw : E.available ω j w) {m : ℕ} (hm : 0 < m) :
    ∑ i ∈ Finset.range m, E.cost ω j
      (E.part j w (cut m (E.edges ω j w) i) (cut m (E.edges ω j w) (i + 1))) =
      E.cost ω j w := by
  simp only [cost_part hE hw (cut_mono _ _ (Nat.le_succ _)) (cut_le _ _ _)]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (Nat.cast_nonneg _) (hpos j).le)]
  rw [← Finset.sum_div, ← Nat.cast_sum, cut_sum hm]
  rfl

lemma cost_cut_bound {Ω O W} {E : PassageData Ω O W} (hE : E.WalkLaws)
    (hpos : E.PositiveUnits) {ω : Ω} {j : ℕ} {w : W j}
    (hw : E.available ω j w) {m : ℕ} (hm : 0 < m) (hL : m ≤ E.edges ω j w)
    (i : ℕ) : E.cost ω j
      (E.part j w (cut m (E.edges ω j w) i) (cut m (E.edges ω j w) (i + 1))) ≤
      ENNReal.ofReal (2 / (m : ℝ)) * E.cost ω j w := by
  rw [cost_part hE hw (cut_mono _ _ (Nat.le_succ _)) (cut_le _ _ _),
    PassageData.cost, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hn : (m : ℝ) * ((cut m (E.edges ω j w) (i + 1) - cut m (E.edges ω j w) i : ℕ) : ℝ)
      ≤ 2 * (E.edges ω j w : ℝ) := by exact_mod_cast cut_increment_mul hL i
  calc
    _ ≤ ((2 * (E.edges ω j w : ℝ)) / m) / E.denominator j :=
      div_le_div_of_nonneg_right ((le_div_iff₀ hm').mpr (by simpa [mul_comm] using hn)) (hpos j).le
    _ = _ := by ring

/-- Fatou's inequality for two extended nonnegative sequences. -/
lemma add_liminf_le (F G : ℕ → ℝ≥0∞) :
    liminf F atTop + liminf G atTop ≤ liminf (fun n => F n + G n) atTop := by
  let S : Set ℝ≥0∞ := {a | ∀ᶠ n in atTop, a ≤ F n}
  let T : Set ℝ≥0∞ := {a | ∀ᶠ n in atTop, a ≤ G n}
  have hS : S.Nonempty := ⟨0, Eventually.of_forall fun _ => bot_le⟩
  have hT : T.Nonempty := ⟨0, Eventually.of_forall fun _ => bot_le⟩
  change sSup S + sSup T ≤ liminf (fun n => F n + G n) atTop
  rw [ENNReal.sSup_add hS]
  refine iSup_le fun x => iSup_le fun hx => ?_
  rw [ENNReal.add_sSup hT]
  refine iSup_le fun y => iSup_le fun hy => ?_
  exact Filter.le_liminf_of_le (by isBoundedDefault)
    ((hx.and hy).mono fun _ hi => add_le_add hi.1 hi.2)

lemma sum_liminf_le (f : ℕ → ℕ → ℝ≥0∞) (m : ℕ) :
    ∑ i ∈ Finset.range m, liminf (f i) atTop ≤
      liminf (fun n => ∑ i ∈ Finset.range m, f i n) atTop := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp only [Finset.sum_range_succ]
    exact (add_le_add ih le_rfl).trans (add_liminf_le
      (fun n => ∑ i ∈ Finset.range m, f i n) (f m))

end CriticalFK.P369
