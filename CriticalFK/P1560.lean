import CriticalFK.P1560Children
import CriticalFK.P1664Final
import CriticalFK.P1295Plan

/-! P1560: `P1295.Gap4`, few macroscopic children of the first caller of a query of the payload. The
disks of the actual block are dominated by critical disks with fresh seeds (`P1664.Gap4_of`); their
perimeters are bounded, because the joint records converge in law. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1560
open I01
open P1295 (nodePerim finitePayload)

/-- A continuous coordinate is bounded along a weakly convergent sequence, up to small mass. -/
theorem weak_bounded {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : ℕ → Measure X} {ν : Measure X} (h : S03.WeakLimit μ ν) {g : X → ℝ} (hg : Continuous g)
    {η : ℝ≥0∞} (hη : 0 < η) : ∃ K : ℕ, ∀ᶠ j in atTop, μ j {x | (K : ℝ) < g x} ≤ η := by
  wlog hfin : η ≠ ⊤ generalizing η
  · obtain ⟨K, hK⟩ := this (η := 1) one_pos ENNReal.one_ne_top
    exact ⟨K, hK.mono fun j h => h.trans (by rw [not_not.1 hfin]; exact le_top)⟩
  obtain ⟨h1, h2, h3⟩ := h
  let f : ℕ → BoundedContinuousFunction X ℝ := fun n =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min 1 (max 0 (g x - n)))
      (continuous_const.min (continuous_const.max (hg.sub continuous_const))) 1
      (fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min zero_le_one (le_max_left _ _))]
        exact min_le_left _ _)
  have hf : ∀ n x, f n x = min 1 (max 0 (g x - n)) := fun _ _ => rfl
  have h0 : ∀ n x, 0 ≤ f n x := fun n x => le_min zero_le_one (le_max_left _ _)
  have hlim : Tendsto (fun n => ∫ x, f n x ∂ν) atTop (𝓝 (∫ _, (0:ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
      (fun n => (f n).continuous.aestronglyMeasurable) (integrable_const 1) ?_ ?_
    · exact fun n => ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (h0 n x)]; exact min_le_left _ _
    · refine ae_of_all _ fun x => ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (g x)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have : (N : ℝ) ≤ n := by exact_mod_cast hn
      rw [hf, max_eq_left (by linarith), min_eq_right zero_le_one]
  rw [integral_zero] at hlim
  have he : 0 < η.toReal := ENNReal.toReal_pos hη.ne' hfin
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const he).exists
  refine ⟨n + 1, ?_⟩
  filter_upwards [(h3 (f n)).eventually_lt_const hn] with j hj
  have := h1 j
  have hm : MeasurableSet {x | ((n + 1 : ℕ) : ℝ) < g x} := (isOpen_lt continuous_const hg).measurableSet
  refine (ENNReal.toReal_le_toReal (measure_ne_top _ _) hfin).1 (le_trans ?_ hj.le)
  calc (μ j {x | ((n + 1 : ℕ) : ℝ) < g x}).toReal
      = ∫ x, {x | ((n + 1 : ℕ) : ℝ) < g x}.indicator (fun _ => (1:ℝ)) x ∂μ j := by
        rw [integral_indicator hm, setIntegral_const, smul_eq_mul, mul_one]; rfl
    _ ≤ _ := by
        refine integral_mono ((integrable_const 1).indicator hm) ((f n).integrable _) fun x => ?_
        by_cases hx : x ∈ {x | ((n + 1 : ℕ) : ℝ) < g x}
        · rw [indicator_of_mem hx, hf]
          have hx' : ((n + 1 : ℕ) : ℝ) < g x := hx
          push_cast at hx'
          exact le_min le_rfl (le_max_of_le_right (by linarith))
        · rw [indicator_of_notMem hx]; exact h0 n x

theorem large_measurable (P unit δ : ℝ) (k N : ℕ) :
    MeasurableSet {X : S48.FanInput | ∃ i ≥ N, δ ≤ nodePerim (P967.diskTree X.1 X.2 P unit k [i])} := by
  have h (i : ℕ) : MeasurableSet {X : S48.FanInput | δ ≤ nodePerim (P967.diskTree X.1 X.2 P unit k [i])} :=
    measurableSet_le measurable_const (P1295.continuous_nodePerim.measurable.comp
      ((measurable_pi_apply [i]).comp (P967.diskTree_measurable P unit k)))
  have e : {X : S48.FanInput | ∃ i ≥ N, δ ≤ nodePerim (P967.diskTree X.1 X.2 P unit k [i])} =
      ⋃ i, ⋃ _ : i ≥ N, {X | δ ≤ nodePerim (P967.diskTree X.1 X.2 P unit k [i])} := by ext; simp
  rw [e]
  exact .iUnion fun i => .iUnion fun _ => h i

/-- The payload tree of disk i and query k is the tree of the disk with its local seeds. -/
theorem payload_tree {c : FiniteChartCode} {b : Fin c.blocks} (a : BlockAtom c b) (u : BlockSeeds) (P : ℝ)
    (r : LocalReading c b) (i k : ℕ) : payloadTree (blockPayload a u P r) i k =
      P967.diskTree (blockDiskAt a i).1 (u i) P (pairAreaUnit P) k := by
  have key : ∀ m : ℕ, m.unpair.1 = i → m.unpair.2 = k → (blockPayload a u P r).2 m =
      P967.diskTree (blockDiskAt a i).1 (u i) P (pairAreaUnit P) k := by
    rintro m rfl rfl
    unfold blockPayload P967.diskTree
    dsimp only
    split <;> rename_i h <;> rw [h]
  exact key _ (by simp) (by simp)

theorem childTight {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders}
    {L : BlockLimits Ω} (hp : IsBlockExtraction p F L) (c : FiniteChartCode) (b : Fin c.blocks)
    (bound : ℕ) : P1295.ChildTight p F c b bound := by
  intro i q δ hδ η hη
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  have hη4 : 0 < η / 2 / 2 := ENNReal.half_pos hη2.ne'
  have hP : ∀ j, 0 < p.scale j := fun j => (hp.1.1.2.1 j).1
  have hm := fun j => P551.finiteJointAt_measurable P505.FiniteFanRealization_of P967.readout_borel
    P967.cut_borel p hp.1 F hp.2.1.1 c j
  have := (P1290.nice_joint c).bo
  -- the perimeter of the disk
  let g : BlockJoint c → ℝ := fun x => ((x.2.1 b).2.1 i).2.2.1 3
  have hg : Continuous g := by fun_prop
  obtain ⟨K, hK⟩ := weak_bounded (hp.2.2.2.2.2 c bound).2.2.2.1 hg hη2
  obtain ⟨C, hC, h2⟩ := P1664.Gap4_of Ω p hp.1 c bound b i K (η/2/2) hη4
  have hθ : 0 < η / 2 / 2 / (C+1) := ENNReal.div_pos hη4.ne' (by finiteness)
  obtain ⟨N, h1⟩ := query_children p.scale hP hp.1.1.1 K (q+1) hδ hθ
  refine ⟨N, ?_⟩
  filter_upwards [h1, h2, hK] with j g1 g2 g0
  have g3 := g2 _ (large_measurable (p.scale j) (pairAreaUnit (p.scale j)) δ (q+1) N) _ g1
  have g4 : C * (η / 2 / 2 / (C+1)) ≤ η / 2 / 2 := by
    calc _ ≤ (C+1) * (η / 2 / 2 / (C+1)) := by gcongr; exact le_self_add
      _ = _ := ENNReal.mul_div_cancel (by positivity) (by finiteness)
  have g5 := g3.trans ((add_le_add le_rfl g4).trans (ENNReal.add_halves (η/2)).le)
  have g6 : finiteChartMeasure p c bound j {z | (K : ℝ) < g (finiteJointAt p F c j z)} ≤ η / 2 := by
    change (finiteChartMeasure p c bound j).map (finiteJointAt p F c j) {x | (K : ℝ) < g x} ≤ _ at g0
    rwa [Measure.map_apply (hm j) (isOpen_lt continuous_const hg).measurableSet] at g0
  refine (measure_mono (t := _ ∪ _) fun z hz => ?_).trans ((measure_union_le _ _).trans
    ((add_le_add g6 g5).trans (ENNReal.add_halves η).le))
  by_cases hs : ((blockDiskAt (actualBlockAtom c b (p.finite j z.1) (p.scale j) z.2) i).1.1 : ℝ) /
      p.scale j ≤ K
  · refine Or.inr ⟨(div_le_iff₀ (hP j)).1 hs, ?_⟩
    obtain ⟨k, hk, hle⟩ := hz
    refine ⟨k, hk, ?_⟩
    unfold finitePayload actualBlockPair at hle
    rwa [payload_tree] at hle
  · exact Or.inl (not_le.1 hs)

theorem Gap4_of : CriticalFK.P1295.Gap4 :=
  fun _ _ _ _ _ _ hp c _ b bound => childTight hp c b bound

end CriticalFK.P1560
#print axioms CriticalFK.P1560.Gap4_of
