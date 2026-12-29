import CriticalFK.P1870Window
import CriticalFK.P35Barrier

/-! P1870: the path with Lebesgue height and position of its maximum is the increasing limit of the slab laws (a bridge
between two Lebesgue points below K, two tails below K). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1870
open MoT MoT.S04L1 MoT.S24N8A MoT.Pf.S24_N7 CriticalFK.P35

/-- The weight of the two end points. -/
def wt (K : ℝ) (T : ℝ≥0) (x y : ℝ) : ℝ≥0∞ := ENNReal.ofReal (K - x) * ENNReal.ofReal (K - y) * heat (2 * T) (y - x)

/-- The slab average between two end points, on the set A of middle pieces. -/
def slabOn (K : ℝ) (T : ℝ≥0) (A : Set MoT.HalfPath) (G : C(ℝ, ℝ) → ℝ≥0∞) (x y : ℝ) : ℝ≥0∞ :=
  ∫⁻ w, A.indicator (mix K T G) (brid (2 * T) x y w) ∂MoT.wiener

theorem measurable_slabOn (K : ℝ) (T : ℝ≥0) {A : Set MoT.HalfPath} (hA : MeasurableSet A) {G : C(ℝ, ℝ) → ℝ≥0∞} (hG : Measurable G) :
    Measurable fun p : ℝ × ℝ => slabOn K T A G p.1 p.2 := by
  have h : Measurable fun q : (ℝ × ℝ) × MoT.HalfPath => ((q.1.1, q.2), q.1.2) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  have g : Measurable fun q : (ℝ × ℝ) × MoT.HalfPath => A.indicator (mix K T G) (brid (2 * T) q.1.1 q.1.2 q.2) :=
    ((measurable_mix K T hG).indicator hA).comp ((measurable_brid (2 * T)).comp h)
  exact g.lintegral_prod_right'

/-- The path below B: bridges below B. -/
theorem below_eq (B : ℝ) {T : ℝ≥0} (hT : 0 < T) {G : C(ℝ, ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ X, G X ∂pathOn (Iio B) = 2 * ∫⁻ x : ℝ, ∫⁻ y : ℝ, wt B T x y * slabOn B T (low B T) G x y := by
  have hT2 : 0 < 2 * T := by positivity
  rw [window_eq B T hG]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [wiener_bridge hT2 x (measurable_win B T hG) (win_stop B T G), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun y => ?_
  have e : ∫⁻ w, win B T G (brid (2 * T) x y w) ∂MoT.wiener = ENNReal.ofReal (B - y) * slabOn B T (low B T) G x y := by
    unfold slabOn
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun w => ?_
    unfold win
    by_cases h : brid (2 * T) x y w ∈ low B T
    · rw [indicator_of_mem h, indicator_of_mem h, brid_end hT2]
    · rw [indicator_of_notMem h, indicator_of_notMem h, mul_zero]
  rw [e]; unfold wt; ring

/-- One tail: the lower barrier with its weight is less than the higher barrier with its weight. -/
theorem tail_mono {c K B : ℝ} (h1 : c < K) (h2 : K ≤ B) {F : MoT.HalfPath → ℝ≥0∞} (hF : Measurable F) :
    ENNReal.ofReal (K - c) * ∫⁻ w, F (tail K c w) ∂V3 ≤ ENNReal.ofReal (B - c) * ∫⁻ w, F (tail B c w) ∂V3 := by
  rcases h2.eq_or_lt with rfl | h2
  · exact le_rfl
  obtain ⟨-, -, -, hp, -, -, -, he⟩ := tail_barrier c K B h1 h2
  have e (L : ℝ) : ∫⁻ w, F (tail L c w) ∂V3 = ∫⁻ x, F x ∂S16.tailLaw L c := by
    rw [tailLaw_eq, lintegral_map hF (measurable_tailMap L c)]; rfl
  have hBc : 0 < B - c := by linarith
  have h3 : ENNReal.ofReal ((K - c) / (B - c)) * ∫⁻ x, F x ∂S16.tailLaw K c ≤ ∫⁻ x, F x ∂S16.tailLaw B c := by
    rw [← smul_eq_mul, ← lintegral_smul_measure, ← he]
    exact setLIntegral_le_lintegral _ _
  have h4 : ENNReal.ofReal (K - c) = ENNReal.ofReal (B - c) * ENNReal.ofReal ((K - c) / (B - c)) := by
    rw [← ENNReal.ofReal_mul hBc.le, mul_div_cancel₀ _ hBc.ne']
  rw [e, e, h4, mul_assoc]
  exact mul_le_mul_right h3 _

/-- Both tails. -/
theorem mix_mono {K B : ℝ} (h : K ≤ B) (T : ℝ≥0) {G : C(ℝ, ℝ) → ℝ≥0∞} (hG : Measurable G) {x : MoT.HalfPath}
    (h0 : x 0 < K) (h1 : x (2 * T) < K) :
    ENNReal.ofReal (K - x 0) * ENNReal.ofReal (K - x (2 * T)) * mix K T G x ≤
      ENNReal.ofReal (B - x 0) * ENNReal.ofReal (B - x (2 * T)) * mix B T G x := by
  have mt (L c : ℝ) : Measurable (tail L c) := measurable_tailMap L c
  have mg : Measurable fun q : MoT.HalfPath × MoT.HalfPath => G (glue T (q.1, x, q.2)) :=
    hG.comp ((measurable_glue T).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd)))
  have mS (L L' : ℝ) : Measurable fun z : (Fin 3 → MoT.HalfPath) × (Fin 3 → MoT.HalfPath) =>
      G (glue T (tail L (x 0) z.1, x, tail L' (x (2 * T)) z.2)) :=
    mg.comp (((mt L _).comp measurable_fst).prodMk ((mt L' _).comp measurable_snd))
  let I (L L' : ℝ) : ℝ≥0∞ := ∫⁻ z, G (glue T (tail L (x 0) z.1, x, tail L' (x (2 * T)) z.2)) ∂V3.prod V3
  have a1 : ENNReal.ofReal (K - x (2 * T)) * I K K ≤ ENNReal.ofReal (B - x (2 * T)) * I K B := by
    simp only [I]
    rw [lintegral_prod _ (mS K K).aemeasurable, lintegral_prod _ (mS K B).aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    exact tail_mono h1 h (F := fun y => G (glue T (tail K (x 0) w, x, y))) (mg.comp measurable_prodMk_left)
  have a2 : ENNReal.ofReal (K - x 0) * I K B ≤ ENNReal.ofReal (B - x 0) * I B B := by
    simp only [I]
    rw [lintegral_prod_symm _ (mS K B).aemeasurable, lintegral_prod_symm _ (mS B B).aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun w => ?_
    exact tail_mono h0 h (F := fun y => G (glue T (y, x, tail B (x (2 * T)) w))) (mg.comp measurable_prodMk_right)
  calc _ = ENNReal.ofReal (K - x 0) * (ENNReal.ofReal (K - x (2 * T)) * I K K) := by rw [mul_assoc]; rfl
    _ ≤ ENNReal.ofReal (K - x 0) * (ENNReal.ofReal (B - x (2 * T)) * I K B) := by gcongr
    _ = ENNReal.ofReal (B - x (2 * T)) * (ENNReal.ofReal (K - x 0) * I K B) := by ring
    _ ≤ ENNReal.ofReal (B - x (2 * T)) * (ENNReal.ofReal (B - x 0) * I B B) := by gcongr
    _ = _ := by rw [← mul_assoc, mul_comm (ENNReal.ofReal (B - x (2 * T)))]; rfl

theorem wt_zero {K : ℝ} {T : ℝ≥0} {x y : ℝ} (h : ¬ (x < K ∧ y < K)) : wt K T x y = 0 := by
  unfold wt
  rcases not_and_or.1 h with h | h
  · rw [ENNReal.ofReal_of_nonpos (by linarith), zero_mul, zero_mul]
  · rw [ENNReal.ofReal_of_nonpos (by linarith : K - y ≤ 0), mul_zero, zero_mul]

theorem slab_mono {K B : ℝ} (h : K ≤ B) {T : ℝ≥0} (hT : 0 < T) (A : Set MoT.HalfPath) {G : C(ℝ, ℝ) → ℝ≥0∞} (hG : Measurable G)
    (x y : ℝ) : wt K T x y * slabOn K T A G x y ≤ wt B T x y * slabOn B T A G x y := by
  have hT2 : 0 < 2 * T := by positivity
  by_cases hxy : x < K ∧ y < K
  swap
  · rw [wt_zero hxy, zero_mul]; exact zero_le
  have hf (L : ℝ) : wt L T x y ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    ENNReal.ofReal_ne_top
  unfold slabOn
  rw [← lintegral_const_mul' _ _ (hf K), ← lintegral_const_mul' _ _ (hf B)]
  refine lintegral_mono_ae ?_
  filter_upwards [zero_ae] with w hw
  have b0 := brid_zero (2 * T) x y hw
  have b1 := brid_end hT2 x y w
  by_cases hA : brid (2 * T) x y w ∈ A
  · rw [indicator_of_mem hA, indicator_of_mem hA]
    have := mix_mono h T hG (x := brid (2 * T) x y w) (by rw [b0]; exact hxy.1) (by rw [b1]; exact hxy.2)
    rw [b0, b1] at this
    unfold wt
    rw [mul_right_comm, mul_right_comm (_ * _) (heat _ _)]
    gcongr
  · rw [indicator_of_notMem hA, indicator_of_notMem hA, mul_zero, mul_zero]

/-- The slab laws with barrier K, all bridges. -/
def slabAll (K : ℝ) (T : ℝ≥0) (G : C(ℝ, ℝ) → ℝ≥0∞) : ℝ≥0∞ := 2 * ∫⁻ x : ℝ, ∫⁻ y : ℝ, wt K T x y * slabOn K T univ G x y

theorem below_le (K : ℝ) {T : ℝ≥0} (hT : 0 < T) {G : C(ℝ, ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ X, G X ∂pathOn (Iio K) ≤ slabAll K T G := by
  rw [below_eq K hT hG]
  unfold slabAll slabOn
  gcongr
  exact subset_univ _

theorem pathOn_mono {S S' : Set ℝ} (h : S ⊆ S') : pathOn S ≤ pathOn S' := by
  refine Measure.map_mono ?_ measurable_pathArg
  exact Measure.prod_mono (Measure.prod_mono (Measure.restrict_mono h le_rfl) le_rfl) le_rfl

theorem measurable_wt (K : ℝ) (T : ℝ≥0) : Measurable fun p : ℝ × ℝ => wt K T p.1 p.2 :=
  (((measurable_fst.const_sub K).ennreal_ofReal).mul ((measurable_snd.const_sub K).ennreal_ofReal)).mul
    ((measurable_heat _).comp (measurable_snd.sub measurable_fst))

theorem le_all (K : ℝ) {T : ℝ≥0} (hT : 0 < T) {G : C(ℝ, ℝ) → ℝ≥0∞} (hG : Measurable G) :
    slabAll K T G ≤ ∫⁻ X, G X ∂pathOn univ := by
  -- cut the bridges at the height j
  let Φ : ℕ → ℝ × ℝ → ℝ≥0∞ := fun j p => wt K T p.1 p.2 * slabOn K T (low j T) G p.1 p.2
  have mΦ : ∀ j, Measurable (Φ j) := fun j => (measurable_wt K T).mul (measurable_slabOn K T (measurableSet_low _ T) hG)
  have mono_low : Monotone fun j : ℕ => low (j : ℝ) T := fun i j hij x hx t ht =>
    (hx t ht).trans (by exact_mod_cast hij)
  have un : ⋃ j : ℕ, low (j : ℝ) T = univ := eq_univ_of_forall fun x => by
    obtain ⟨t₀, ht₀, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := 2 * T)).exists_isMaxOn
      ⟨0, le_rfl, zero_le⟩ x.continuous.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_gt (x t₀)
    exact mem_iUnion.2 ⟨n, fun t ht => (show x t ≤ x t₀ from hmax ⟨zero_le, ht⟩).trans hn.le⟩
  have mm := measurable_mix K T hG
  have s1 : ∀ x y, slabOn K T univ G x y = ⨆ j : ℕ, slabOn K T (low j T) G x y := by
    intro x y
    unfold slabOn
    have mb : Measurable fun w => brid (2 * T) x y w := (measurable_brid_right (2 * T) x).comp measurable_prodMk_left
    have mj : ∀ j : ℕ, Measurable fun w => (low (j : ℝ) T).indicator (mix K T G) (brid (2 * T) x y w) := fun j =>
      (mm.indicator (measurableSet_low _ T)).comp mb
    rw [← lintegral_iSup mj
      fun i j hij w => indicator_le_indicator_of_subset (mono_low hij) (fun _ => zero_le) _]
    refine lintegral_congr fun w => ?_
    rw [← un, indicator_iUnion_apply (bot_eq_zero (α := ℝ≥0∞)).symm]
  have mono1 : ∀ x y, Monotone fun j : ℕ => slabOn K T (low j T) G x y := fun x y i j hij =>
    lintegral_mono fun w => indicator_le_indicator_of_subset (mono_low hij) (fun _ => zero_le) _
  have monoΦ : Monotone Φ := fun i j hij p => mul_le_mul_right (mono1 p.1 p.2 hij) _
  have e2 : slabAll K T G = 2 * ⨆ j : ℕ, ∫⁻ x : ℝ, ∫⁻ y : ℝ, Φ j (x, y) := by
    unfold slabAll
    congr 1
    have h1 : ∀ x y, wt K T x y * slabOn K T univ G x y = ⨆ j : ℕ, Φ j (x, y) := fun x y => by
      rw [s1, ENNReal.mul_iSup]
    simp only [h1]
    have h2 : ∀ x : ℝ, ∫⁻ y : ℝ, ⨆ j : ℕ, Φ j (x, y) = ⨆ j : ℕ, ∫⁻ y : ℝ, Φ j (x, y) := fun x =>
      lintegral_iSup (fun j => (mΦ j).comp measurable_prodMk_left) fun i j hij y => monoΦ hij _
    simp only [h2]
    exact lintegral_iSup (fun j => (mΦ j).lintegral_prod_right') fun i j hij x => lintegral_mono fun y => monoΦ hij _
  rw [e2, ENNReal.mul_iSup]
  refine iSup_le fun j => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (max K j)
  have hK : K ≤ n := (le_max_left _ _).trans hn
  have hj : (j : ℝ) ≤ n := (le_max_right _ _).trans hn
  refine le_trans ?_ (lintegral_mono' (pathOn_mono (subset_univ (Iio (n : ℝ)))) le_rfl)
  rw [below_eq n hT hG]
  gcongr with x y
  refine (slab_mono hK hT _ hG x y).trans ?_
  unfold slabOn
  gcongr
  exact mono_low (by exact_mod_cast hj)

/-- **The limit K → ∞.** -/
theorem all_eq {T : ℝ≥0} (hT : 0 < T) {G : C(ℝ, ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ X, G X ∂pathOn univ = ⨆ n : ℕ, slabAll n T G := by
  refine le_antisymm ?_ (iSup_le fun n => le_all n hT hG)
  have mF : Measurable fun m : ℝ => ∫⁻ s : ℝ, ∫⁻ b, G (shiftC s (P50.shapePath 0 b + ContinuousMap.const ℝ m)) ∂twoSided := by
    have h : Measurable fun q : (ℝ × ℝ) × TwoSided => G (shiftC q.1.2 (P50.shapePath 0 q.2 + ContinuousMap.const ℝ q.1.1)) :=
      hG.comp measurable_pathArg
    have h1 : Measurable fun p : ℝ × ℝ => ∫⁻ b, G (shiftC p.2 (P50.shapePath 0 b + ContinuousMap.const ℝ p.1)) ∂twoSided :=
      h.lintegral_prod_right'
    exact h1.lintegral_prod_right'
  have un : ⋃ n : ℕ, Iio (n : ℝ) = univ := eq_univ_of_forall fun m => mem_iUnion.2 (exists_nat_gt m)
  have e : ∫⁻ X, G X ∂pathOn univ = ⨆ n : ℕ, ∫⁻ X, G X ∂pathOn (Iio (n : ℝ)) := by
    simp only [lintegral_pathOn _ hG]
    rw [← un, setLIntegral_iUnion_of_directed _ (Monotone.directed_le fun i j hij => Iio_subset_Iio (by exact_mod_cast hij))]
  rw [e]
  exact iSup_mono fun n => below_le n hT hG

end CriticalFK.P1870
