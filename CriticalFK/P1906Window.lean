import CriticalFK.P1906Slab
import CriticalFK.P1906Near
import CriticalFK.P1637Pair

/-! P1906: **the free pair on a window of sizes** (`FreeWindow`): all free pairs are placed on one space; there the trees converge, and the size of the sphere over n converges to the total area. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1906
open I01 S48 P594 P534 H23
open P1637 (Core coreTree coreLaw)

/-- The size of the sphere on the scale of n is the sum of the areas of the two root disks. -/
theorem size_sum {x : ℕ → PalmSample} {t : S12.PrimaryInput} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ a, Tendsto (fun j => treeAt j (x j) a) atTop (𝓝 (t a)))
    (hcut : ∀ j, ∃ pair, embeddedCut (markedLoop (x j)) = some pair)
    (hsplit : ∀ j, diskSize [] (x j) + diskSize [0] (x j) + (palmBlue (x j) + palmRed (x j)) = sphereSize (x j))
    (hwin : ∀ j, palmRed (x j) ≤ 2 * palmBlue (x j)) (ht : nodeArea (t []) + nodeArea (t [0]) = ENNReal.ofReal A) :
    Tendsto (fun j => ((x j).1 : ℝ) / j) atTop (𝓝 A) := by
  have hP : Tendsto unitScale atTop atTop := P534.unitScale_tendsto
  obtain ⟨F, s, hF, hle⟩ := blue_bounded tendsto_id (h []) hcut
  set u : ℕ → ℝ := fun j => pairAreaUnit (unitScale j) with hu
  have u0 : ∀ j, 0 ≤ u j := fun j => P1161.unit_nonneg _
  have hring : Tendsto (fun j => u j * ((palmBlue (x j) + palmRed (x j) : ℕ) : ℝ)) atTop (𝓝 0) := by
    have h1 := ((P1161.unit_small.comp hP).mul hF).const_mul 3
    rw [zero_mul, mul_zero] at h1
    refine squeeze_zero' (.of_forall fun j => mul_nonneg (u0 j) (Nat.cast_nonneg _)) ?_ h1
    filter_upwards [hle] with j hj
    have h2 : ((palmBlue (x j) + palmRed (x j) : ℕ) : ℝ) ≤ 3 * palmBlue (x j) := by
      exact_mod_cast (by have := hwin j; omega : palmBlue (x j) + palmRed (x j) ≤ 3 * palmBlue (x j))
    have h4 : (palmBlue (x j) : ℝ) ≤ F j * unitScale j := (div_le_iff₀ (unitScale_pos _)).1 hj
    calc _ ≤ u j * (3 * (F j * unitScale j)) := mul_le_mul_of_nonneg_left (by linarith) (u0 j)
      _ = _ := by simp only [Function.comp, hu]; ring
  have hdisk : ∀ a, Tendsto (fun j => ENNReal.ofReal (u j * (diskSize a (x j) : ℝ))) atTop (𝓝 (nodeArea (t a))) := fun a =>
    ((continuous_nodeArea.tendsto _).comp (h a)).congr fun j => finite_nodeArea _ _ _ _
  have h1 := (hdisk []).add (hdisk [0])
  rw [ht] at h1
  have h2 : Tendsto (fun j => u j * (diskSize [] (x j) : ℝ) + u j * (diskSize [0] (x j) : ℝ)) atTop (𝓝 A) := by
    have h3 := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp h1
    rw [ENNReal.toReal_ofReal hA] at h3
    refine h3.congr fun j => ?_
    have a1 : 0 ≤ u j * (diskSize [] (x j) : ℝ) := mul_nonneg (u0 j) (Nat.cast_nonneg _)
    have a2 : 0 ≤ u j * (diskSize [0] (x j) : ℝ) := mul_nonneg (u0 j) (Nat.cast_nonneg _)
    simp only [Function.comp]
    rw [← ENNReal.ofReal_add a1 a2, ENNReal.toReal_ofReal (add_nonneg a1 a2)]
  have h3 : Tendsto (fun j => u j * (2 * (((x j).1 : ℝ) + 1))) atTop (𝓝 A) := by
    have h4 := h2.add hring
    rw [add_zero] at h4
    refine h4.congr fun j => ?_
    have h5 := hsplit j
    unfold sphereSize at h5
    have h6 : ((diskSize [] (x j) : ℝ) + diskSize [0] (x j)) + ((palmBlue (x j) + palmRed (x j) : ℕ) : ℝ) = 2 * (((x j).1 : ℝ) + 1) := by exact_mod_cast h5
    rw [← h6]; ring
  have h4 : Tendsto (fun j => (((x j).1 : ℝ) + 1) / ((j : ℝ) + 1)) atTop (𝓝 A) := by
    have h5 := h3.div unit_one one_ne_zero
    rw [div_one] at h5
    refine h5.congr' ?_
    filter_upwards [unit_one.eventually (lt_mem_nhds zero_lt_one)] with j hj
    have hj' : (0:ℝ) < u j * (2 * ((j : ℝ) + 1)) := hj
    have u1 : u j ≠ 0 := fun h0 => by rw [h0, zero_mul] at hj'; exact lt_irrefl _ hj'
    have j1 : (j : ℝ) + 1 ≠ 0 := by positivity
    show u j * (2 * (((x j).1 : ℝ) + 1)) / (u j * (2 * ((j : ℝ) + 1))) = _
    field_simp
  have h5 : Tendsto (fun j : ℕ => ((j : ℝ) + 1) / j) atTop (𝓝 1) := by
    have h6 := (tendsto_const_nhds (x := (1:ℝ))).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [add_zero] at h6
    refine h6.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with j hj
    have : (j : ℝ) ≠ 0 := by positivity
    field_simp
  have h6 := (h4.mul h5).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [mul_one, sub_zero] at h6
  refine h6.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  have : (j : ℝ) ≠ 0 := by positivity
  have j1 : (j : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The window is read off from the limit of size over n, unless it lies on the boundary. -/
theorem window_limit {x : ℕ → PalmSample} {A δ : ℝ} (h : Tendsto (fun j => ((x j).1 : ℝ) / j) atTop (𝓝 A)) (h1 : A ≠ 1) (h2 : A ≠ 1 + δ) :
    ∀ᶠ j in atTop, (x j ∈ window j δ ↔ 1 ≤ A ∧ A ≤ 1 + δ) := by
  have a1 : ∀ᶠ j in atTop, (j ≤ (x j).1 ↔ 1 ≤ A) := by
    rcases lt_or_gt_of_ne h1 with hA | hA
    · filter_upwards [h.eventually (gt_mem_nhds hA), eventually_gt_atTop 0] with j k1 k2
      refine iff_of_false (fun k => ?_) (not_le.2 hA)
      rw [div_lt_one (by positivity)] at k1
      exact absurd (by exact_mod_cast k1 : (x j).1 < j) (not_lt.2 k)
    · filter_upwards [h.eventually (lt_mem_nhds hA), eventually_gt_atTop 0] with j k1 k2
      refine iff_of_true ?_ hA.le
      rw [one_lt_div (by positivity)] at k1
      exact_mod_cast k1.le
  have a2 : ∀ᶠ j in atTop, (((x j).1 : ℝ) ≤ (1 + δ) * j ↔ A ≤ 1 + δ) := by
    rcases lt_or_gt_of_ne h2 with hA | hA
    · filter_upwards [h.eventually (gt_mem_nhds hA), eventually_gt_atTop 0] with j k1 k2
      exact iff_of_true ((div_lt_iff₀ (by positivity)).1 k1).le hA.le
    · filter_upwards [h.eventually (lt_mem_nhds hA), eventually_gt_atTop 0] with j k1 k2
      exact iff_of_false (not_le.2 ((lt_div_iff₀ (by positivity)).1 k1)) (not_le.2 hA)
  filter_upwards [a1, a2] with j b1 b2 using and_congr b1 b2

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- The two root areas of the tree of a pair. -/
theorem core_area {Φ : FanSpace T Z} (h0 : Φ.start = none) (q : Core Z) :
    nodeArea (coreTree Φ q []) + nodeArea (coreTree Φ q [0]) = ENNReal.ofReal (q.2.1 ^ 2 * bare Φ q.2.2) := by
  have e : ∀ s : Bool, nodeArea (.inr (P661.nodeLim Φ 0 q.2.1 true (q.2.2 s) [])) = ENNReal.ofReal (q.2.1 ^ 2 * (Φ.rooted (q.2.2 s) []).totalArea) := fun s => by
    rw [root_total h0]
    show ENNReal.ofReal ((q.2.1 * 1) ^ 2 * (T.disk (Φ.node (q.2.2 s) [])).totalArea) = _
    rw [mul_one]
  have hn : ∀ s : Bool, 0 ≤ q.2.1 ^ 2 * (Φ.rooted (q.2.2 s) []).totalArea := fun s => mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg
  rw [show nodeArea (coreTree Φ q []) = _ from e false, show nodeArea (coreTree Φ q [0]) = _ from e true, ← ENNReal.ofReal_add (hn _) (hn _), ← mul_add]
  rfl

/-- No fixed positive total area has positive probability. -/
theorem area_diffuse {Φ : FanSpace T Z} (h : IsFan Φ) (h0 : Φ.start = none) {c : ℝ} (hc : 0 < c) : ∀ᵐ q ∂coreLaw Φ, q.2.1 ^ 2 * bare Φ q.2.2 ≠ c := by
  have h3 : IsProbabilityMeasure Φ.law := h.2.2.2.1
  have s1 := P1699.fairBit_prob
  have s2 := P1361.mixedLength_prob
  have s3 : IsProbabilityMeasure (rest Φ) := by unfold rest; infer_instance
  have hd := P661.mixedLength_diffuse
  have m : Measurable fun q : Core Z => q.2.1 ^ 2 * bare Φ q.2.2 := (measurable_snd.fst.pow_const 2).mul ((bare_measurable h h0).comp measurable_snd.snd)
  have ms : MeasurableSet {q : Core Z | q.2.1 ^ 2 * bare Φ q.2.2 ≠ c} := (m (measurableSet_singleton c)).compl
  rw [← (join_law h).map_eq]
  refine (ae_map_iff (join_law h).measurable.aemeasurable ms).2 ?_
  refine (Measure.ae_prod_iff_ae_ae ((join_law h).measurable ms)).2 (ae_of_all _ fun y => ?_)
  have hf : {u : ℝ | u ^ 2 * bare Φ y.2 = c}.Finite := by
    refine (Set.toFinite {√(c / bare Φ y.2), -√(c / bare Φ y.2)}).subset fun u hu => ?_
    have hu' : u ^ 2 * bare Φ y.2 = c := hu
    have hb : bare Φ y.2 ≠ 0 := fun h' => by rw [h', mul_zero] at hu'; exact hc.ne hu'
    have h4 : u ^ 2 = c / bare Φ y.2 := by rw [← hu']; field_simp
    rw [← h4, Real.sqrt_sq_eq_abs]
    rcases abs_choice u with k | k <;> simp [k]
  have h5 : ∀ᵐ u ∂mixedLength, u ∉ {u : ℝ | u ^ 2 * bare Φ y.2 = c} := measure_eq_zero_iff_ae_notMem.1 (hf.measure_zero _)
  exact h5

/-- **The free pair on a window.** -/
theorem free_window (hM : CriticalFK.S48.FanMesh) : FreeWindow := by
  intro Ω Z _ _ _ _ T Φ h h0 δ hδ G hG h1
  obtain ⟨m', hm0, hmm, hX⟩ := P1698.fine_measurable hM h h0
  obtain ⟨Y, i1, i2, law, x, q, β, E, H, a1, a2, a3, a4, a5, a6⟩ := P1698.placed_all h h0 hm0 hmm hX (B := fun _ _ _ => True)
    (fun _ _ _ _ _ _ => trivial) (fun ε _ => .of_forall fun P => by simp) unitScale_pos P534.unitScale_tendsto
  let R : P661.Raw Z Y := ⟨law, unitScale, x, fun y => (β y, q y), fun y side => P660.shutOf (E y side), H⟩
  have hq : Measurable R.q := a4.prodMk a3
  have hl : law.map R.q = coreLaw Φ := a5
  have good := P1637.both_sides (R := R) h hq hl (P661.side_good P661.fanNodes h)
  have hc : ∀ᵐ y ∂law, 0 < (R.q y).2.1 ∧ R.Conv Φ y := by
    filter_upwards [a6, good] with y ⟨b1, _, _, b2, b3, _⟩ h2
    exact ⟨b1, P661.conv_of h0 P534.unitScale_tendsto ⟨b2, fun ε hε => (b3 ε hε).1, fun ε hε => (b3 ε hε).2⟩ b1 fun s => (h2 s).1⟩
  have hfacts : ∀ᵐ y ∂law, ∀ j, (∃ pair, embeddedCut (markedLoop (x j y)) = some pair) ∧
      diskSize [] (x j y) + diskSize [0] (x j y) + (palmBlue (x j y) + palmRed (x j y)) = sphereSize (x j y) ∧ palmRed (x j y) ≤ 2 * palmBlue (x j y) := by
    refine ae_all_iff.2 fun j => ?_
    have hj : ∀ᵐ w ∂law.map (x j), (∃ pair, embeddedCut (markedLoop w) = some pair) ∧
      diskSize [] w + diskSize [0] w + (palmBlue w + palmRed w) = sphereSize w ∧ palmRed w ≤ 2 * palmBlue w := by
      rw [(a2 j).2]
      filter_upwards [P1161.sphere_split (unitScale j), P1161.window_perimeters (unitScale j), P505.pairLaw_cut P505.ring_law (unitScale j)] with w c1 c2 c3
      exact ⟨c3, c1, c2⟩
    exact ae_of_ae_map (a2 j).1.aemeasurable hj
  have hdiff : ∀ {c : ℝ}, 0 < c → ∀ᵐ y ∂law, (R.q y).2.1 ^ 2 * bare Φ (R.q y).2.2 ≠ c := fun hc => ae_of_ae_map hq.aemeasurable (hl.symm ▸ area_diffuse h h0 hc)
  have mG : Measurable fun t => (G (eraseRoot t) : ℝ≥0∞) := (hG.comp eraseRoot_continuous).measurable.coe_nnreal_ennreal
  have mw : ∀ n, MeasurableSet (window n δ) := fun n => by
    have ms : MeasurableSet {m : ℕ | n ≤ m ∧ (m : ℝ) ≤ (1 + δ) * n} := .of_discrete
    exact (P191.measurable_sigma_out (fun w : PalmSample => w.1) fun _ => measurable_const) ms
  have mI : ∀ n, Measurable ((window n δ).indicator fun w => (G (eraseRoot (treeAt n w)) : ℝ≥0∞)) := fun n => (mG.comp (treeAt_measurable n)).indicator (mw n)
  have left : ∀ n, ∫⁻ w in window n δ, G (eraseRoot (treeAt n w)) ∂pairLaw (unitScale n) = ∫⁻ y, (window n δ).indicator (fun w => (G (eraseRoot (treeAt n w)) : ℝ≥0∞)) (x n y) ∂law := fun n => by
    rw [← lintegral_indicator (mw n), ← (a2 n).2, lintegral_map (mI n) (a2 n).1]
  have mc : AEMeasurable (fun q => (G (eraseRoot (coreTree Φ q)) : ℝ≥0∞)) (coreLaw Φ) := mG.comp_aemeasurable (P1854.tree_meas h)
  have right : ∫⁻ q in slab Φ δ, G (eraseRoot (coreTree Φ q)) ∂coreLaw Φ = ∫⁻ y, (slab Φ δ).indicator (fun q => (G (eraseRoot (coreTree Φ q)) : ℝ≥0∞)) (R.q y) ∂law := by
    rw [← lintegral_indicator (slab_measurable h h0 δ), ← hl, lintegral_map' (by rw [hl]; exact mc.indicator (slab_measurable h h0 δ)) hq.aemeasurable]
  simp only [left, right]
  refine tendsto_lintegral_of_dominated_convergence (fun _ => 1) (fun n => (mI n).comp (a2 n).1) (fun n => ae_of_all _ fun y => ?_) (by simp) ?_
  · by_cases hw : x n y ∈ window n δ
    · simp only [indicator_of_mem hw]; exact_mod_cast h1 _
    · simp only [indicator_of_notMem hw]; exact zero_le
  · filter_upwards [hc, hfacts, hdiff one_pos, hdiff (show (0:ℝ) < 1 + δ by linarith)] with y ⟨c1, c2⟩ c3 c4 c5
    have t1 : ∀ a, Tendsto (fun j => treeAt j (x j y) a) atTop (𝓝 (coreTree Φ (R.q y) a)) := c2
    have hA0 : 0 ≤ (R.q y).2.1 ^ 2 * bare Φ (R.q y).2.2 := mul_nonneg (sq_nonneg _) (add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have s1 := size_sum hA0 t1 (fun j => (c3 j).1) (fun j => (c3 j).2.1) (fun j => (c3 j).2.2) (core_area h0 _)
    have s2 := window_limit s1 c4 c5
    have t2 : Tendsto (fun j => (G (eraseRoot (treeAt j (x j y))) : ℝ≥0∞)) atTop (𝓝 (G (eraseRoot (coreTree Φ (R.q y))))) :=
      ENNReal.tendsto_coe.2 (((hG.comp eraseRoot_continuous).tendsto _).comp (tendsto_pi_nhds.2 t1))
    by_cases hs : R.q y ∈ slab Φ δ
    · rw [indicator_of_mem hs]
      refine t2.congr' ?_
      filter_upwards [s2] with j hj
      rw [indicator_of_mem (hj.2 hs)]
    · rw [indicator_of_notMem hs]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [s2] with j hj
      rw [indicator_of_notMem fun h' => hs (hj.1 h')]

end CriticalFK.P1906
#print axioms CriticalFK.P1906.free_window
