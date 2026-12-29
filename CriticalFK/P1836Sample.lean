import CriticalFK.P1836Match
import CriticalFK.P1836Weights
import CriticalFK.P1758Good

/-! P1836: one sample. The normalized weights of the partners converge to s^5 exp(-s-1/s), s = e^h ℓ; so do the weights of the loops above
every level (`Matched.above`), and the chances, once the inverse total converges (`chances_of`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1836
open I01 P704 P1830 ST3 S09

/-- Continuous cut-off: 0 up to the diameter 1/(m+1), 1 from 2/(m+1) on. -/
def cut (m : ℕ) (d : ℝ) : ℝ := min 1 (max 0 (((m : ℝ) + 1) * d - 1))

theorem cut_continuous (m : ℕ) : Continuous (cut m) := by unfold cut; fun_prop
theorem cut_nonneg (m : ℕ) (d : ℝ) : 0 ≤ cut m d := le_min zero_le_one (le_max_left _ _)
theorem cut_le (m : ℕ) (d : ℝ) : cut m d ≤ 1 := min_le_left _ _

theorem cut_zero {m : ℕ} {d : ℝ} (h : d ≤ 1 / ((m : ℝ) + 1)) : cut m d = 0 := by
  have h1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have h2 : ((m : ℝ) + 1) * d ≤ 1 := by rw [le_div_iff₀ h1] at h; linarith
  rw [cut, max_eq_left (by linarith), min_eq_right zero_le_one]

theorem cut_mono {d : ℝ} (hd : 0 ≤ d) {m n : ℕ} (h : m ≤ n) : cut m d ≤ cut n d := by
  have h1 : (m : ℝ) ≤ n := by exact_mod_cast h
  exact min_le_min le_rfl (max_le_max le_rfl (by nlinarith))

theorem cut_limit {d : ℝ} (hd : 0 < d) : Tendsto (fun m => cut m d) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * d - 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ ((tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).atTop_mul_const hd)
  filter_upwards [h1.eventually_ge_atTop 1] with m hm
  rw [cut, max_eq_right (by linarith), min_eq_left hm]

/-- The whole weight of the loops of b above the level m, and of all loops. -/
def above (P : ℝ) (m : ℕ) (b : Bare) : ℝ := ∑ c : Loops b, heftAt P b c * cut m (ringAt b c).diameter
def totalAt (P : ℝ) (b : Bare) : ℝ := ∑ c : Loops b, heftAt P b c

theorem above_bounds {P : ℝ} (hP : 0 ≤ P) (m : ℕ) (b : Bare) : 0 ≤ above P m b ∧ above P m b ≤ totalAt P b :=
  ⟨Finset.sum_nonneg fun _ _ => mul_nonneg (heft_nonneg hP _ _) (cut_nonneg _ _),
    Finset.sum_le_sum fun _ _ => mul_le_of_le_one_right (heft_nonneg hP _ _) (cut_le _ _)⟩

/-! The label. -/

variable (ℓ : ST2.State × Loop → ℝ) (v : Label)

/-- The weight of the loop i of the label. -/
def heftOf (i : Occurrence v.1.1.2) : ℝ := P1816.shape.weight (Real.exp v.1.2 * ℓ (v.1.1.1,occurrenceLoop i))

/-- The weight of the loops of the label above the level m. -/
def aboveOf (m : ℕ) : ℝ := ∑' i : Occurrence v.1.1.2, heftOf ℓ v i * cut m (occurrenceLoop i).diameter

/-- The chance of the loop l of the label v. -/
def chanceOf (p : Label × Loop) : ℝ := (P1758.loopWeight P1816.shape ℓ p.1.1 p.2 / P1758.total P1816.shape ℓ p.1.1).toReal

variable {ℓ v} (hpos : ∀ i : Occurrence v.1.1.2, 0 < ℓ (v.1.1.1,occurrenceLoop i))
include hpos

theorem heftOf_pos (i : Occurrence v.1.1.2) : 0 < heftOf ℓ v i := P1758.weight_pos _ (mul_pos (Real.exp_pos _) (hpos i))

omit hpos in
theorem above_summable (m : ℕ) : Summable fun i : Occurrence v.1.1.2 => heftOf ℓ v i * cut m (occurrenceLoop i).diameter := by
  have hF := finite_large_occurrences v.1.1.2 (1 / ((m : ℝ) + 1)) (by positivity)
  refine summable_of_ne_finset_zero (s := hF.toFinset) fun i hi => ?_
  rw [Set.Finite.mem_toFinset] at hi
  rw [cut_zero (not_lt.1 hi), mul_zero]

theorem aboveOf_mono : Monotone (aboveOf ℓ v) := fun _ _ h => (above_summable _).tsum_le_tsum
  (fun i => mul_le_mul_of_nonneg_left (cut_mono Metric.diam_nonneg h) (heftOf_pos hpos i).le) (above_summable _)

theorem aboveOf_pos (i : Occurrence v.1.1.2) : ∃ m, 0 < aboveOf ℓ v m := by
  obtain ⟨m, hm⟩ := ((cut_limit i.val.1.property).eventually (lt_mem_nhds zero_lt_one)).exists
  refine ⟨m, (mul_pos (heftOf_pos hpos i) hm).trans_le ?_⟩
  exact (above_summable m).le_tsum i fun k _ => mul_nonneg (heftOf_pos hpos k).le (cut_nonneg _ _)

omit hpos in
theorem total_eq (hℓ : Measurable ℓ) (X : P1758.Place) : P1758.total P1816.shape ℓ X =
    ∑' i : Occurrence X.1.2, ENNReal.ofReal (P1816.shape.weight (Real.exp X.2 * ℓ (X.1.1,occurrenceLoop i))) := by
  have m1 : Measurable fun l : Loop => ℓ (X.1.1,l) := hℓ.comp measurable_prodMk_left
  have hm : Measurable fun l : Loop => ENNReal.ofReal (P1816.shape.weight (Real.exp X.2 * ℓ (X.1.1,l))) :=
    ((P1758.weight_measurable P1816.shape).comp (m1.const_mul _)).ennreal_ofReal
  have h1 := P1758.counting_int (Γ := X.1.2) hm
  exact h1

/-- If the weights above the levels converge to s, then s is the whole weight. -/
theorem total_of_limit (hℓ : Measurable ℓ) {s : ℝ} (hs : Tendsto (aboveOf ℓ v) atTop (𝓝 s)) :
    P1758.total P1816.shape ℓ v.1 = ENNReal.ofReal s ∧ HasSum (heftOf ℓ v) s := by
  have h0 (i) := (heftOf_pos hpos i).le
  have hsum (F : Finset (Occurrence v.1.1.2)) : ∑ i ∈ F, heftOf ℓ v i ≤ s := by
    have h1 : Tendsto (fun m => ∑ i ∈ F, heftOf ℓ v i * cut m (occurrenceLoop i).diameter) atTop (𝓝 (∑ i ∈ F, heftOf ℓ v i * 1)) :=
      tendsto_finsetSum F fun i _ => (cut_limit i.val.1.property).const_mul _
    simp only [mul_one] at h1
    exact le_of_tendsto_of_tendsto' h1 hs fun m =>
      (above_summable m).sum_le_tsum F fun k _ => mul_nonneg (h0 k) (cut_nonneg _ _)
  have hS : Summable (heftOf ℓ v) := summable_of_sum_le h0 hsum
  have e : ∑' i, heftOf ℓ v i = s := by
    refine le_antisymm (hS.tsum_le_of_sum_le hsum) (le_of_tendsto' hs fun m => ?_)
    exact (above_summable m).tsum_le_tsum (fun i => mul_le_of_le_one_right (h0 i) (cut_le _ _)) hS
  refine ⟨?_, e ▸ hS.hasSum⟩
  rw [total_eq hℓ, ← e, ENNReal.ofReal_tsum_of_nonneg h0 hS]
  rfl

theorem chanceOf_eq (hℓ : Measurable ℓ) {s : ℝ} (h0 : 0 < s) (hs : Tendsto (aboveOf ℓ v) atTop (𝓝 s)) (i : Occurrence v.1.1.2) :
    chanceOf ℓ (v,occurrenceLoop i) = heftOf ℓ v i / s := by
  rw [chanceOf, (total_of_limit hpos hℓ hs).1, ENNReal.toReal_div, ENNReal.toReal_ofReal h0.le]
  exact congrArg (· / s) (ENNReal.toReal_ofReal (heftOf_pos hpos i).le)

theorem isChance_of (hℓ : Measurable ℓ) {s : ℝ} (h0 : 0 < s) (hs : Tendsto (aboveOf ℓ v) atTop (𝓝 s)) : IsChance v (chanceOf ℓ) := by
  have h1 := (total_of_limit hpos hℓ hs).2.div_const s
  rw [div_self h0.ne'] at h1
  exact h1.congr_fun fun i => chanceOf_eq hpos hℓ h0 hs i

/-! The finite maps. -/

/-- What is used about one sequence of finite maps: matched loops, the unit, and no large loop off the window. -/
structure Tracks (ℓ : ST2.State × Loop → ℝ) (P : ℕ → ℝ) (b : ℕ → Bare) (v : Label) : Prop where
  loops : LoopsTo b v.1.1.2 fun i => ℓ (v.1.1.1,occurrenceLoop i)
  scale : Tendsto P atTop atTop
  unit : Tendsto (fun j => S03.B (ST4.size (b j).1) / P j) atTop (𝓝 (Real.exp v.1.2))
  window : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ i : Loops (b j), ε * P j ≤ S03.bluePerimeter (ST1.representative (b j).2.1) i →
    S03.centralWindow (S03.bluePerimeter (ST1.representative (b j).2.1) i) (S03.redPerimeter (ST1.representative (b j).2.1) i)

variable {P : ℕ → ℝ} {b : ℕ → Bare} (h : Tracks ℓ P b v) {e : ∀ j, Occurrence v.1.1.2 → Loops (b j)}
  (he : Matched b v.1.1.2 (fun i => ℓ (v.1.1.1,occurrenceLoop i)) e)
include h he

/-- The weight of a partner. -/
theorem partner_weight (i : Occurrence v.1.1.2) : Tendsto (fun j => heftAt (P j) (b j) (e j i)) atTop (𝓝 (heftOf ℓ v i)) := by
  have hs : 0 < Real.exp v.1.2 * ℓ (v.1.1.1,occurrenceLoop i) := mul_pos (Real.exp_pos _) (hpos i)
  have hB : ∀ᶠ j in atTop, S03.B (ST4.size (b j).1) ≠ 0 :=
    (h.unit.eventually_ne (Real.exp_pos _).ne').mono fun j hj h0 => hj (by rw [h0, zero_div])
  have conv {k : ℕ → ℕ} (hk : Tendsto (fun j => (k j : ℝ) / S03.B (ST4.size (b j).1)) atTop (𝓝 (ℓ (v.1.1.1,occurrenceLoop i)))) :
      Tendsto (fun j => (k j : ℝ) / P j) atTop (𝓝 (Real.exp v.1.2 * ℓ (v.1.1.1,occurrenceLoop i))) := by
    refine (h.unit.mul hk).congr' ?_
    filter_upwards [hB] with j hj
    field_simp
  have hk := conv (he.blue i)
  refine heft_limit h.scale hs hk (conv (he.red i)) ?_
  filter_upwards [h.window _ (half_pos hs), hk.eventually (lt_mem_nhds (half_lt_self hs)), h.scale.eventually_gt_atTop 0] with j a1 a2 a3
  exact a1 _ ((lt_div_iff₀ a3).1 a2).le

/-- The weights above a level converge. -/
theorem above_limit (m : ℕ) : Tendsto (fun j => above (P j) m (b j)) atTop (𝓝 (aboveOf ℓ v m)) := by
  refine he.sums (Φ := fun j c => heftAt (P j) (b j) c * cut m (ringAt (b j) c).diameter)
    (φ := fun i => heftOf ℓ v i * cut m (occurrenceLoop i).diameter) (fun i => ?_) (δ := 1 / ((m : ℝ) + 1)) (by positivity)
    (fun j c hc => by simp only [cut_zero hc, mul_zero]) fun i hi => ?_
  · exact (partner_weight hpos h he i).mul (((cut_continuous m).comp P140.loop_diameter_continuous).tendsto _ |>.comp (he.near i))
  · have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    simp only [cut_zero (hi.trans (half_le_self this.le)), mul_zero]

/-- **Chances of the loops of one sample.** -/
theorem chances_of (hinj : Function.Injective (occurrenceLoop (Γ := v.1.1.2))) (hℓ : Measurable ℓ) (hP : ∀ j, 1 < P j) {s : ℝ} (h0 : 0 < s)
    (hs : Tendsto (aboveOf ℓ v) atTop (𝓝 s)) (ht : Tendsto (fun j => (totalAt (P j) (b j))⁻¹) atTop (𝓝 s⁻¹)) :
    ChancesTo P b v (chanceOf ℓ) := by
  intro i r hr c hc
  obtain ⟨η, hη, hu⟩ := he.unique hinj i
  have h1 := (tendsto_iff_dist_tendsto_zero.1 hc).eventually (gt_mem_nhds hη)
  have h2 := ((partner_weight hpos h he i).mul ht).comp hr.tendsto_atTop
  rw [chanceOf_eq hpos hℓ h0 hs i, div_eq_mul_inv]
  refine h2.congr' ?_
  filter_upwards [h1, hr.tendsto_atTop.eventually hu] with j a1 a2
  rw [a2 _ a1, chance_share (hP _), div_eq_mul_inv]
  rfl

end CriticalFK.P1836
