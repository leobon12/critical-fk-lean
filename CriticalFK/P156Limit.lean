import CriticalFK.P156Comp
import CriticalFK.P156Family

/-! The compensation formula for powers of jumps, by monotone limits. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P156
open F04 S07

variable {P : Measure CadlagPath} {Q : Measure LifetimePath} {z : ℝ × ℝ} {a : Side} {σ p : ℝ}
  {ε C : ℝ} {F G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}

lemma tsum_tendsto {ι : Type*} {f : ℕ → ι → ℝ≥0∞} {g : ι → ℝ≥0∞} (hm : ∀ i, Monotone fun n => f n i)
    (hl : ∀ i, Tendsto (fun n => f n i) atTop (𝓝 (g i))) :
    Tendsto (fun n => ∑' i, f n i) atTop (𝓝 (∑' i, g i)) := by
  have hmon : Monotone fun n => ∑' i, f n i := fun i j hij => ENNReal.tsum_le_tsum fun k => hm k hij
  have he : ∑' i, g i = ⨆ n, ∑' i, f n i := by
    have e : g = fun i => ⨆ n, f n i := funext fun i => (iSup_eq_of_tendsto (hm i) (hl i)).symm
    simp only [ENNReal.tsum_eq_iSup_sum]
    rw [iSup_comm]
    refine iSup_congr fun s => ?_
    rw [e]
    exact ENNReal.finsetSum_iSup_of_monotone hm
  rw [he]; exact tendsto_atTop_iSup hmon

lemma Test.js_tsum (h : Test a ε C F G) (T : ℝ≥0) (w : CadlagPath) :
    ENNReal.ofReal (js F T w h.pos) = ∑' s : ℝ≥0, if 0 < s ∧ s ≤ T then
      ENNReal.ofReal (F (Function.leftLim w.val s, w.val s)) else 0 := by
  unfold js
  rw [ENNReal.ofReal_sum_of_nonneg fun s _ => (h.F0 _ _).1]
  rw [tsum_eq_sum (s := (bigTimes_finite w T (half_pos h.pos)).toFinset)]
  · refine Finset.sum_congr rfl fun s hs => ?_
    have hs := (Set.Finite.mem_toFinset _).1 hs
    rw [ite_eq_left ⟨hs.1, hs.2.1⟩]
  · intro s hs
    by_cases hT : 0 < s ∧ s ≤ T
    · rw [ite_eq_left hT]
      have hd : ¬ ε / 2 ≤ dist (Function.leftLim w.val s) (w.val s) := fun hd =>
        hs ((Set.Finite.mem_toFinset _).2 ⟨hT.1, hT.2, hd⟩)
      have hn : |coordinate a (w.val s - Function.leftLim w.val s)| < ε :=
        (coordinate_le_dist a _ _).trans_lt (by linarith [h.pos, not_le.1 hd])
      rw [h.eq, h.near _ _ hn, zero_mul, ENNReal.ofReal_zero]
    · exact ite_eq_right hT

/-- Sum of the powers of the jumps on side `a` with sign `σ`. -/
def Js (a : Side) (σ p : ℝ) (w : CadlagPath) : ℝ≥0∞ :=
  ∑' s : ℝ≥0, if 0 < s then ENNReal.ofReal (fo a σ p (Function.leftLim w.val s, w.val s)) else 0

lemma js_lim (hp : 0 < p) (hσ : |σ| = 1) (a : Side) (w : CadlagPath) :
    (Monotone fun m : ℕ => ENNReal.ofReal (js (Fm a σ p m) ((m + 1 : ℕ) : ℝ≥0) w
      (test_family hp hσ a m).pos)) ∧
    Tendsto (fun m : ℕ => ENNReal.ofReal (js (Fm a σ p m) ((m + 1 : ℕ) : ℝ≥0) w
      (test_family hp hσ a m).pos)) atTop (𝓝 (Js a σ p w)) := by
  simp only [(test_family hp hσ a _).js_tsum]
  have hm : ∀ s : ℝ≥0, Monotone fun m : ℕ => if 0 < s ∧ s ≤ ((m + 1 : ℕ) : ℝ≥0) then
      ENNReal.ofReal (Fm a σ p m (Function.leftLim w.val s, w.val s)) else 0 := fun s i j hij => by
    by_cases h : 0 < s ∧ s ≤ ((i + 1 : ℕ) : ℝ≥0)
    · simp only [h, and_self, ite_true]
      rw [ite_eq_left ⟨trivial, h.2.trans (Nat.cast_le.2 (by omega))⟩]
      exact ENNReal.ofReal_le_ofReal (Fm_mono hp _ hij)
    · simp only [h, ite_false]; exact zero_le
  refine ⟨fun i j hij => ENNReal.tsum_le_tsum fun s => hm s hij, tsum_tendsto hm fun s => ?_⟩
  split_ifs with h
  · obtain ⟨n, hn⟩ := exists_nat_ge s
    refine ((ENNReal.continuous_ofReal.tendsto _).comp (Fm_tendsto _)).congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hmn
    rw [ite_eq_left ⟨h, hn.trans (Nat.cast_le.2 (by omega))⟩]; rfl
  · refine tendsto_const_nhds.congr fun m => ?_
    rw [ite_eq_right fun h' => h h'.1]

lemma measurable_Js (hp : 0 < p) (hσ : |σ| = 1) (a : Side) :
    Measurable fun v : LifetimePath => Js a σ p v.2 :=
  measurable_of_tendsto_metrizable
    (fun m : ℕ => (test_family hp hσ a m).measurable_js (T := ((m + 1 : ℕ) : ℝ≥0)) (by positivity))
    (tendsto_pi_nhds.2 fun v => (js_lim hp hσ a v.2).2)

lemma measurable_Kf (hp : 0 < p) (hσ : |σ| = 1) (a : Side) : Measurable (Kf a σ p) :=
  measurable_of_tendsto_metrizable
    (fun m : ℕ => ((test_family hp hσ a m).measurable_KG).ennreal_ofReal)
    (tendsto_pi_nhds.2 fun x => KG_tendsto hp hσ x)

/-- **Compensation formula** for the powers of the jumps. -/
theorem comp_power (hP : IsCauchyPairLaw P) (hz : z ∈ positiveQuadrant)
    (hQ : F04.IsCornerTransform P z Q) (hp : 0 < p) (hσ : |σ| = 1) (a : Side) :
    ∫⁻ v, Js a σ p v.2 ∂Q = ENNReal.ofReal ((z.1 + z.2) ^ 2) *
      ∫⁻ w, ∫⁻ s in Ioi (0 : ℝ), (if (w, s.toNNReal) ∈ Al z then
        Kf a σ p (z + w.val s.toNNReal) else 0) ∂volume ∂P := by
  have hT : ∀ m : ℕ, 0 < ((m + 1 : ℕ) : ℝ≥0) := fun m => by positivity
  have h1 : Tendsto (fun m : ℕ => ∫⁻ v, ENNReal.ofReal (js (Fm a σ p m) ((m + 1 : ℕ) : ℝ≥0) v.2
      (test_family hp hσ a m).pos) ∂Q) atTop (𝓝 (∫⁻ v, Js a σ p v.2 ∂Q)) :=
    lintegral_tendsto_of_tendsto_of_monotone
      (fun m => ((test_family hp hσ a m).measurable_js (hT m)).aemeasurable)
      (.of_forall fun v => (js_lim hp hσ a v.2).1) (.of_forall fun v => (js_lim hp hσ a v.2).2)
  refine tendsto_nhds_unique h1 ?_
  simp only [comp_test hP hz hQ (test_family hp hσ a _) (hT _)]
  refine ENNReal.Tendsto.const_mul ?_ (.inr ENNReal.ofReal_ne_top)
  set g : ℕ → CadlagPath → ℝ → ℝ≥0∞ := fun m w s => (Ioc (0 : ℝ) ((m + 1 : ℕ) : ℝ≥0)).indicator
    (fun s => if (w, s.toNNReal) ∈ Al z then
      ENNReal.ofReal (KG a (Gm a σ p m) (z + w.val s.toNNReal)) else 0) s with hg
  have mg : ∀ m, Measurable (Function.uncurry (g m)) := fun m => by
    have := (measurable_al z ((test_family hp hσ a m).measurable_KG)).comp
      (measurable_fst.prodMk (measurable_real_toNNReal.comp measurable_snd) :
        Measurable fun p : CadlagPath × ℝ => (p.1, p.2.toNNReal))
    exact this.indicator (measurable_snd measurableSet_Ioc)
  have hmon : ∀ w s, Monotone fun m => g m w s := fun w s i j hij => by
    simp only [hg, indicator]
    by_cases hs : s ∈ Ioc (0 : ℝ) ((i + 1 : ℕ) : ℝ≥0)
    · have hs' : s ∈ Ioc (0 : ℝ) ((j + 1 : ℕ) : ℝ≥0) := ⟨hs.1, hs.2.trans (by
        push_cast; exact add_le_add_left (Nat.cast_le.2 hij) 1)⟩
      rw [ite_eq_left hs, ite_eq_left hs']
      split_ifs
      · exact KG_mono hp hσ _ hij
      · exact le_rfl
    · rw [ite_eq_right hs]; exact zero_le
  have hlim : ∀ w, ∀ s ∈ Ioi (0 : ℝ), Tendsto (fun m => g m w s) atTop
      (𝓝 (if (w, s.toNNReal) ∈ Al z then Kf a σ p (z + w.val s.toNNReal) else 0)) := fun w s hs => by
    obtain ⟨n, hn⟩ := exists_nat_ge s
    have hh : Tendsto (fun m => if (w, s.toNNReal) ∈ Al z then
      ENNReal.ofReal (KG a (Gm a σ p m) (z + w.val s.toNNReal)) else 0) atTop
      (𝓝 (if (w, s.toNNReal) ∈ Al z then Kf a σ p (z + w.val s.toNNReal) else 0)) := by
      split_ifs
      · exact KG_tendsto hp hσ _
      · exact tendsto_const_nhds
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop n] with m hm
    simp only [hg]
    rw [indicator_of_mem (show s ∈ Ioc (0 : ℝ) ((m + 1 : ℕ) : ℝ≥0) from ⟨hs, hn.trans (by
      have : (n : ℝ) ≤ m := Nat.cast_le.2 hm
      push_cast; linarith)⟩)]
  have e : ∀ m : ℕ, occ P z ((m + 1 : ℕ) : ℝ≥0) (KG a (Gm a σ p m)) =
      ∫⁻ w, ∫⁻ s in Ioi (0 : ℝ), g m w s ∂volume ∂P := fun m => by
    refine lintegral_congr fun w => ?_
    simp only [hg]
    rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.2 Ioc_subset_Ioi_self]
  simp only [e]
  refine lintegral_tendsto_of_tendsto_of_monotone (fun m => (mg m).lintegral_prod_right'.aemeasurable)
    (.of_forall fun w i j hij => lintegral_mono fun s => hmon w s hij) (.of_forall fun w => ?_)
  refine lintegral_tendsto_of_tendsto_of_monotone
    (fun m => ((mg m).comp measurable_prodMk_left).aemeasurable) (.of_forall fun s => hmon w s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using hlim w s hs

end CriticalFK.P156
