import CriticalFK.P1890Limit
import CriticalFK.P1869Plan

/-! P1890: `P1869.Gap4`, from the central loop to all loops of positive chance. For a test f of the links and a bump on the space of loops the sum over the
loops, weighted by the chances, of (mean of f over the links) × (bump) converges in mean to the same sum for the label (`mean_converges`): the function of the
label is approximated by a continuous function of area, loops, size, `mainBlue` and loop, and all errors are read at the central loop. Countably many
such sums tell the mean over the links of every loop (`links_of_sums`). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1890
open ST3 P1830 I01 P704 P1836 P1869

/-- The state is a Borel function of the area, so the label is one of its readings. -/
theorem decode (hC : S02.CLE4SphereLaw) : ∃ Λ : Place → Label, Measurable Λ ∧ ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω]
    (x : RawSurfaceData Ω), IsSurface κ x → ∀ᵐ ω ∂x.primary.law, Λ (placeOf (label .marks x ω)) = label .marks x ω := by
  obtain ⟨ρ, hρ, h⟩ := P705.StateFromArea_of P1437.sphere_area_input hC
  refine ⟨fun w => (((ρ w.1.1,w.1.2),1 / 2 * Real.log w.2.1),w.2.2), ?_, fun κ Ω _ x hx => ?_⟩
  · exact (((hρ.comp measurable_fst.fst).prodMk measurable_fst.snd).prodMk
      (measurable_const.mul (Real.measurable_log.comp measurable_snd.fst))).prodMk measurable_snd.snd
  · filter_upwards [P1828.surface_ae hx (P192.marked_of_sample h)] with ω h1
    have h2 : ρ (label .marks x ω).1.1.1.2 = (label .marks x ω).1.1.1 := h1
    simp only [placeOf, h2, Real.log_exp]
    refine Prod.ext (Prod.ext rfl ?_) rfl
    change 1 / 2 * (2 * _) = _
    ring

def clip (t : ℝ) : ℝ := max 0 (min 1 t)

theorem clip_continuous : Continuous clip := by unfold clip; fun_prop
theorem clip_bounds (t : ℝ) : 0 ≤ clip t ∧ clip t ≤ 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem clip_near {s : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (t : ℝ) : |s - clip t| ≤ |s - t| := by
  have : s = clip s := by unfold clip; rw [min_eq_right hs.2, max_eq_right hs.1]
  nth_rw 1 [this]
  unfold clip
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
  exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)

/-- Continuous functions approximate Borel functions in mean. -/
theorem approx (μ : Measure (Place × Loop)) [IsFiniteMeasure μ] {F : Place × Loop → ℝ} (hF : Measurable F) (hF1 : ∀ y, 0 ≤ F y ∧ F y ≤ 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ G : Place × Loop → ℝ, Continuous G ∧ (∀ y, 0 ≤ G y ∧ G y ≤ 1) ∧ ∫ y, |F y - G y| ∂μ ≤ ε := by
  have hi : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable 1 (.of_forall fun y => unit_norm (hF1 y))
  obtain ⟨g, hg, hgi⟩ := hi.exists_boundedContinuous_integral_sub_le hε
  refine ⟨fun y => clip (g y), clip_continuous.comp g.continuous, fun y => clip_bounds _, le_trans ?_ hg⟩
  refine integral_mono_of_nonneg (.of_forall fun y => abs_nonneg _) (hi.sub hgi).norm (.of_forall fun y => ?_)
  exact clip_near (hF1 y) _

theorem diff_bounds {s t : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) : 0 ≤ |s - t| ∧ |s - t| ≤ 1 :=
  ⟨abs_nonneg _, abs_le.2 ⟨by linarith [hs.1, ht.2], by linarith [hs.2, ht.1]⟩⟩

theorem mul_bounds {s t : ℝ} (hs : 0 ≤ s ∧ s ≤ 1) (ht : 0 ≤ t ∧ t ≤ 1) : 0 ≤ s * t ∧ s * t ≤ 1 :=
  ⟨mul_nonneg hs.1 ht.1, (mul_le_of_le_one_left ht.1 hs.2).trans ht.2⟩

theorem test_bounds {m : Kernel (Label × Loop) ST1.Sphere} (hm : IsMarkovKernel m) {f : ST1.Sphere → ℝ} (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (p : Label × Loop) : 0 ≤ ∫ y, f y ∂m p ∧ ∫ y, f y ∂m p ≤ 1 := by
  refine ⟨integral_nonneg fun y => (hf y).1, (le_abs_self _).trans ?_⟩
  simpa using norm_integral_le_of_norm_le_const (μ := m p) (C := 1) (f := f) (.of_forall fun y => unit_norm (hf y))

section Surface
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω} {q : Label × Loop → ℝ}

/-- The sum over the loops of stage j. -/
def finiteSum (x : RawSurfaceData Ω) (f : ST1.Sphere → ℝ) (k : ℕ × ℕ) (j : ℕ) (ω : Ω) : ℝ :=
  spread (x.primary.scale j) (bare x j ω) fun i => linkMean (bare x j ω) i f * bump k (ringAt (bare x j ω) i)

/-- The sum over the loops of the label. -/
def limitSum (x : RawSurfaceData Ω) (q : Label × Loop → ℝ) (m : Kernel (Label × Loop) ST1.Sphere) (f : ST1.Sphere → ℝ) (k : ℕ × ℕ) (ω : Ω) : ℝ :=
  total q (label .marks x ω) fun l => (∫ y, f y ∂m (label .marks x ω,l)) * bump k l

theorem finiteSum_measurable (hx : IsSurface κ x) {f : ST1.Sphere → ℝ} (hf : Continuous f) (hf1 : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (k : ℕ × ℕ) (j : ℕ) :
    Measurable (finiteSum x f k j) := by
  have h : LoopFun fun b i => linkMean b i f * bump k (ringAt b i) := fun n c i => (link_fun hf n c i).mul (ring_fun (bump_continuous k).measurable n c i)
  exact (spread_measurable h (x.primary.scale j) fun b i => mul_nonneg (P1840.linkMean_bounds b i hf1).1 (bump_bounds _ _).1).comp (bare_measurable hx j)

theorem mark_measurable (m : Kernel (Label × Loop) ST1.Sphere) {f : ST1.Sphere → ℝ} (hf : Continuous f) (k : ℕ × ℕ) :
    Measurable fun p : Label × Loop => (∫ y, f y ∂m p) * bump k p.2 :=
  (StronglyMeasurable.integral_kernel (κ := m) hf.measurable.stronglyMeasurable).measurable.mul ((bump_continuous k).measurable.comp measurable_snd)

theorem limitSum_measurable (hx : IsSurface κ x) (hq : Measurable q) (hq0 : ∀ p, 0 ≤ q p) {m : Kernel (Label × Loop) ST1.Sphere}
    {f : ST1.Sphere → ℝ} (hf : Continuous f) (hf1 : ∀ y, 0 ≤ f y ∧ f y ≤ 1) (k : ℕ × ℕ) : Measurable (limitSum x q m f k) :=
  (total_measurable hq hq0 (mark_measurable m hf k) fun p => mul_nonneg (integral_nonneg fun y => (hf1 y).1) (bump_bounds _ _).1).comp
    (label_measurable hx .marks)

/-- **Convergence in mean of the sums.** -/
theorem mean_converges (hC : S02.CLE4SphereLaw) (h9 : S08.P5_9) (hx : IsSurface κ x) (hn : MarksNear x) (hq : Measurable q) (hq0 : ∀ p, 0 ≤ q p)
    (hq1 : ∀ᵐ ω ∂x.primary.law, IsChance (label .marks x ω) q)
    (hqa : Along x fun r ω => ChancesTo (x.primary.scale ∘ r) (fun j => bare x (r j) ω) (label .marks x ω) q)
    {m : Kernel (Label × Loop) ST1.Sphere} (hm : IsMarkovKernel m) {f : ST1.Sphere → ℝ} (hf : Continuous f) (hf1 : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hma : Along x fun r ω => Tendsto (fun j => linkMean (bare x (r j) ω) (centralAt x (r j) ω) f) atTop
      (𝓝 (∫ y, f y ∂m (label .marks x ω,centralLimit x ω)))) (k : ℕ × ℕ) :
    Tendsto (fun j => ∫ ω, |finiteSum x f k j ω - limitSum x q m f k ω| ∂x.primary.law) atTop (𝓝 0) := by
  have hprob : IsProbabilityMeasure x.primary.law := (P589.surface_core κ x hx).1
  have hv := label_measurable hx .marks
  have hfair := fair_ae hC h9 hx hq1
  have hcm : AEMeasurable (fun ω => (placeOf (label .marks x ω),centralLimit x ω)) x.primary.law :=
    (placeOf_measurable.comp hv).aemeasurable.prodMk (central_aemeasurable hx hn)
  obtain ⟨Λ, hΛ, hΛv⟩ := decode hC
  have hΛ' := hΛv κ Ω x hx
  let Ψ : Label × Loop → ℝ := fun p => (∫ y, f y ∂m p) * bump k p.2
  have hΨ : Measurable Ψ := mark_measurable m hf k
  have hΨ1 (p) : 0 ≤ Ψ p ∧ Ψ p ≤ 1 := mul_bounds (test_bounds hm hf1 p) (bump_bounds k _)
  let F : Place × Loop → ℝ := fun y => Ψ (Λ y.1,y.2)
  have hF : Measurable F := hΨ.comp ((hΛ.comp measurable_fst).prodMk measurable_snd)
  have hF1 (y) : 0 ≤ F y ∧ F y ≤ 1 := hΨ1 _
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨c, hc, hnc⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨s, hs, hnice⟩ := ((nice_along hC h9 hx hn hqa).and hma fun r s ω hs h => h.sub hs) (ns ∘ c) hnc
  refine ⟨c ∘ s, ?_⟩
  set R : ℕ → ℕ := (ns ∘ c) ∘ s with hR
  change Tendsto (fun j => ∫ ω, |finiteSum x f k (R j) ω - limitSum x q m f k ω| ∂x.primary.law) atTop (𝓝 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨G, hG, hG1, hGF⟩ := approx (x.primary.law.map fun ω => (placeOf (label .marks x ω),centralLimit x ω)) hF hF1 (show 0 < ε / 8 by positivity)
  -- the error at the central loop
  have hd1 (y) : 0 ≤ |F y - G y| ∧ |F y - G y| ≤ 1 := diff_bounds (hF1 y) (hG1 y)
  have hdm : Measurable fun y => |F y - G y| := continuous_abs.measurable.comp (hF.sub hG.measurable)
  let g (j : ℕ) : ∀ b : Bare, Loops b → ℝ := fun b i => |linkMean b i f * bump k (ringAt b i) - G (readAt (x.primary.scale j) b,ringAt b i)|
  have hu (b : Bare) (i : Loops b) : 0 ≤ linkMean b i f * bump k (ringAt b i) ∧ linkMean b i f * bump k (ringAt b i) ≤ 1 :=
    mul_bounds (P1840.linkMean_bounds b i hf1) (bump_bounds _ _)
  have hg (j) : LoopFun (g j) := fun n c i => continuous_abs.measurable.comp
    (((link_fun hf n c i).mul (ring_fun (bump_continuous k).measurable n c i)).sub (place_fun _ hG.measurable n c i))
  have hg1 (j b i) : 0 ≤ g j b i ∧ g j b i ≤ 1 := diff_bounds (hu b i) (hG1 _)
  have int1 {h : Ω → ℝ} (h1 : AEStronglyMeasurable h x.primary.law) (h2 : ∀ᵐ ω ∂x.primary.law, 0 ≤ h ω ∧ h ω ≤ 1) : Integrable h x.primary.law :=
    Integrable.of_bound h1 1 (h2.mono fun ω a => unit_norm a)
  have a1 : Tendsto (fun j => ∫ ω, g (R j) (bare x (R j) ω) (centralAt x (R j) ω) ∂x.primary.law) atTop
      (𝓝 (∫ y, |F y - G y| ∂x.primary.law.map fun ω => (placeOf (label .marks x ω),centralLimit x ω))) := by
    rw [integral_map hcm hdm.aestronglyMeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => (central_measurable hx (hg _) (fun b i => (hg1 _ b i).1) _).aestronglyMeasurable) (integrable_const 1)
      (fun j => .of_forall fun ω => unit_norm (hg1 _ _ _)) ?_
    filter_upwards [hnice, hΛ'] with ω ⟨a, b⟩ e
    have h1 := (b.mul (((bump_continuous k).tendsto _).comp a.central)).sub ((hG.tendsto _).comp (a.read.prodMk_nhds a.central))
    have h2 : F (placeOf (label .marks x ω),centralLimit x ω) = (∫ y, f y ∂m (label .marks x ω,centralLimit x ω)) * bump k (centralLimit x ω) := by
      simp only [F, e, Ψ]
    rw [h2]
    exact h1.abs
  -- the continuous test
  let N (j : ℕ) (ω : Ω) : ℝ := spread (x.primary.scale j) (bare x j ω) fun i => G (readAt (x.primary.scale j) (bare x j ω),ringAt (bare x j ω) i)
  let N₀ (ω : Ω) : ℝ := total q (label .marks x ω) fun l => G (placeOf (label .marks x ω),l)
  have mN (j) : Measurable (N j) := (spread_measurable (place_fun _ hG.measurable) _ fun b i => (hG1 _).1).comp (bare_measurable hx j)
  have mN₀ : Measurable N₀ := (total_measurable hq hq0 (J := fun p => G (placeOf p.1,p.2))
    (hG.measurable.comp ((placeOf_measurable.comp measurable_fst).prodMk measurable_snd)) fun p => (hG1 _).1).comp hv
  have bN : ∀ᵐ ω ∂x.primary.law, (∀ j, 0 ≤ N j ω ∧ N j ω ≤ 1) ∧ 0 ≤ N₀ ω ∧ N₀ ω ≤ 1 := by
    filter_upwards [hfair] with ω a using ⟨fun j => spread_bounds (a.mass j) fun i => hG1 _, total_bounds hq0 a.chance fun l => hG1 _⟩
  have a2 : Tendsto (fun j => ∫ ω, |N (R j) ω - N₀ ω| ∂x.primary.law) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := x.primary.law) (F := fun j ω => |N (R j) ω - N₀ ω|) (f := fun _ => 0) (fun _ => 1)
      (fun j => (continuous_abs.measurable.comp ((mN _).sub mN₀)).aestronglyMeasurable) (integrable_const 1)
      (fun j => bN.mono fun ω a => unit_norm (diff_bounds (a.1 _) a.2)) (by
        filter_upwards [hnice, hfair] with ω ⟨a, _⟩ b
        have h := ((a.sums b hq0 hG hG1).sub_const (N₀ ω)).abs
        simpa [N₀] using h)
    simpa using this
  have mX (j) := finiteSum_measurable hx hf hf1 k j
  have mX₀ : Measurable (limitSum x q m f k) := limitSum_measurable hx hq hq0 hf hf1 k
  have bX : ∀ᵐ ω ∂x.primary.law, (∀ j, 0 ≤ finiteSum x f k j ω ∧ finiteSum x f k j ω ≤ 1) ∧ 0 ≤ limitSum x q m f k ω ∧ limitSum x q m f k ω ≤ 1 := by
    filter_upwards [hfair] with ω a using ⟨fun j => spread_bounds (a.mass j) fun i => hu _ i, total_bounds hq0 a.chance fun l => hΨ1 (_,l)⟩
  let E (j : ℕ) (ω : Ω) : ℝ := spread (x.primary.scale j) (bare x j ω) (g j (bare x j ω))
  let E₀ (ω : Ω) : ℝ := total q (label .marks x ω) fun l => |F (placeOf (label .marks x ω),l) - G (placeOf (label .marks x ω),l)|
  have mE (j) : Measurable (E j) := (spread_measurable (hg j) _ fun b i => (hg1 j b i).1).comp (bare_measurable hx j)
  have mE₀ : Measurable E₀ := (total_measurable hq hq0 (J := fun p => |F (placeOf p.1,p.2) - G (placeOf p.1,p.2)|)
    (hdm.comp ((placeOf_measurable.comp measurable_fst).prodMk measurable_snd)) fun p => abs_nonneg _).comp hv
  have iE (j) : Integrable (E j) x.primary.law := int1 (mE j).aestronglyMeasurable (hfair.mono fun ω a => spread_bounds (a.mass j) fun i => hg1 j _ i)
  have iE₀ : Integrable E₀ x.primary.law := int1 mE₀.aestronglyMeasurable (hfair.mono fun ω a => total_bounds hq0 a.chance fun l => hd1 _)
  have iN (j) : Integrable (fun ω => |N j ω - N₀ ω|) x.primary.law :=
    int1 (continuous_abs.measurable.comp ((mN _).sub mN₀)).aestronglyMeasurable (bN.mono fun ω a => diff_bounds (a.1 _) a.2)
  have a3 : ∫ ω, E₀ ω ∂x.primary.law ≤ ε / 8 := (same_mean' hC h9 hx hn hq hq0 hq1 hqa hdm hd1).trans_le hGF
  filter_upwards [a1.eventually (gt_mem_nhds (hGF.trans_lt (show ε / 8 < ε / 4 by linarith))), a2.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))]
    with j e1 e2
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun ω => abs_nonneg _)]
  have e3 : ∫ ω, |finiteSum x f k (R j) ω - limitSum x q m f k ω| ∂x.primary.law ≤ ∫ ω, (E (R j) ω + |N (R j) ω - N₀ ω|) + E₀ ω ∂x.primary.law := by
    refine integral_mono_of_nonneg (.of_forall fun ω => abs_nonneg _) (((iE _).add (iN _)).add iE₀) ?_
    filter_upwards [hfair, hΛ'] with ω a e
    have t1 : |finiteSum x f k (R j) ω - N (R j) ω| ≤ E (R j) ω := spread_near _ _ _ _
    have t2 : |limitSum x q m f k ω - N₀ ω| ≤ E₀ ω := by
      have := total_near hq0 a.chance (J := fun l => F (placeOf (label .marks x ω),l)) (K := fun l => G (placeOf (label .marks x ω),l))
        (fun l => hF1 _) fun l => hG1 _
      simp only [F, e] at this
      simp only [E₀, F, e]
      exact this
    have t3 := abs_sub_le (finiteSum x f k (R j) ω) (N (R j) ω) (limitSum x q m f k ω)
    have t4 := abs_sub_le (N (R j) ω) (N₀ ω) (limitSum x q m f k ω)
    rw [abs_sub_comm (N₀ ω)] at t4
    linarith
  have e4 : ∫ ω, (E (R j) ω + |N (R j) ω - N₀ ω|) + E₀ ω ∂x.primary.law =
      (∫ ω, E (R j) ω ∂x.primary.law + ∫ ω, |N (R j) ω - N₀ ω| ∂x.primary.law) + ∫ ω, E₀ ω ∂x.primary.law := by
    have iS : Integrable (fun ω => E (R j) ω + |N (R j) ω - N₀ ω|) x.primary.law := (iE _).add (iN _)
    rw [integral_add iS iE₀, integral_add (iE _) (iN _)]
  have e5 : ∫ ω, E (R j) ω ∂x.primary.law = ∫ ω, g (R j) (bare x (R j) ω) (centralAt x (R j) ω) ∂x.primary.law :=
    mean_exact hx (hg _) (fun b i => (hg1 _ b i).1) _
  rw [e4, e5] at e3
  linarith

/-- Countably many means which go to zero: along a subsequence all variables go to zero almost surely. -/
theorem all_small {μ : Measure Ω} {X : ℕ → ℕ → Ω → ℝ} (hX : ∀ n j, Integrable (X n j) μ) (h0 : ∀ n j ω, 0 ≤ X n j ω)
    (h : ∀ n, Tendsto (fun j => ∫ ω, X n j ω ∂μ) atTop (𝓝 0)) {r : ℕ → ℕ} (hr : StrictMono r) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ ω ∂μ, ∀ n, Tendsto (fun j => X n (r (s j)) ω) atTop (𝓝 0) := by
  have small (ε : ℝ) (hε : 0 < ε) : Tendsto (fun j => μ {ω | ∃ n : ℕ, n * ε ≤ 1 ∧ ε < X n j ω}) atTop (𝓝 0) := by
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / ε)
    have h2 (n) : Tendsto (fun j => μ {ω | ε ≤ X n j ω}) atTop (𝓝 0) := by
      have h3 (j) : μ {ω | ε ≤ X n j ω} ≤ ENNReal.ofReal (ε⁻¹ * ∫ ω, X n j ω ∂μ) := by
        have h4 := mul_meas_ge_le_lintegral₀ (μ := μ) (hX n j).aestronglyMeasurable.aemeasurable.ennreal_ofReal (ENNReal.ofReal ε)
        rw [← ofReal_integral_eq_lintegral_ofReal (hX n j) (.of_forall (h0 n j))] at h4
        rw [ENNReal.ofReal_mul (inv_nonneg.2 hε.le), ENNReal.ofReal_inv_of_pos hε, ← ENNReal.div_eq_inv_mul,
          ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.2 hε).ne') (.inl ENNReal.ofReal_ne_top), mul_comm]
        refine le_trans (mul_le_mul_right (measure_mono fun ω hω => ?_) _) h4
        exact ENNReal.ofReal_le_ofReal hω
      have h5 := ENNReal.tendsto_ofReal ((h n).const_mul ε⁻¹)
      rw [mul_zero, ENNReal.ofReal_zero] at h5
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le) h3
    have h6 := tendsto_finsetSum (Finset.range M) fun n _ => h2 n
    rw [Finset.sum_const_zero] at h6
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h6 (fun _ => zero_le) fun j => ?_
    refine (measure_mono ?_).trans (measure_biUnion_finset_le _ _)
    rintro ω ⟨n, h7, h8⟩
    refine mem_biUnion (x := n) ?_ h8.le
    have : (n : ℝ) < M := ((le_div_iff₀ hε).2 h7).trans_lt hM
    exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.cast_lt.1 this))
  obtain ⟨s, hs, h1⟩ := fast_subsequence (μ := μ) (A := fun ε j => {ω | ∃ n : ℕ, n * ε ≤ 1 ∧ ε < X n j ω}) small
    (fun j a b hab ω ⟨n, h2, h3⟩ => ⟨n, (mul_le_mul_of_nonneg_left hab n.cast_nonneg).trans h2, hab.trans_lt h3⟩) hr
  refine ⟨s, hs, ?_⟩
  filter_upwards [h1] with ω hω n
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h2 : 0 < min (ε / 2) (1 / ((n : ℝ) + 1)) := lt_min (half_pos hε) (by positivity)
  filter_upwards [hω _ h2] with j hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (h0 _ _ _)]
  by_contra hc
  refine hj ⟨n, ?_, (min_le_left _ _).trans_lt (by linarith)⟩
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) n.cast_nonneg).trans ?_
  rw [mul_one_div, div_le_one (by positivity)]
  linarith

/-- Tests with values in [0,1] which are dense among all such tests. -/
def dense01 (n : ℕ) (y : ST1.Sphere) : ℝ := clip (TopologicalSpace.denseSeq C(ST1.Sphere,ℝ) n y)

theorem dense01_continuous (n : ℕ) : Continuous (dense01 n) := clip_continuous.comp (ContinuousMap.continuous _)

theorem dense01_near {f : ST1.Sphere → ℝ} (hf : Continuous f) (hf1 : ∀ y, 0 ≤ f y ∧ f y ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n, ∀ y, |f y - dense01 n y| ≤ δ := by
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq C(ST1.Sphere,ℝ)).exists_dist_lt ⟨f,hf⟩ hδ
  refine ⟨n, fun y => (clip_near (hf1 y) _).trans ?_⟩
  have := ContinuousMap.dist_apply_le_dist (f := ⟨f,hf⟩) (g := TopologicalSpace.denseSeq C(ST1.Sphere,ℝ) n) y
  rw [Real.dist_eq] at this
  exact this.trans hn.le

/-- Convergence of the means for the dense tests gives it for all continuous tests. -/
theorem all_tests {b : ℕ → Bare} {e : ∀ j, Loops (b j)} {μ : Measure ST1.Sphere} [IsProbabilityMeasure μ]
    (h : ∀ n, Tendsto (fun j => linkMean (b j) (e j) (dense01 n)) atTop (𝓝 (∫ y, dense01 n y ∂μ))) {f : ST1.Sphere → ℝ} (hf : Continuous f) :
    Tendsto (fun j => linkMean (b j) (e j) f) atTop (𝓝 (∫ y, f y ∂μ)) := by
  have int {g : ST1.Sphere → ℝ} (hg : Continuous g) : Integrable g μ := hg.integrable_of_hasCompactSupport (.of_compactSpace g)
  have unit {g : ST1.Sphere → ℝ} (hg : Continuous g) (hg1 : ∀ y, 0 ≤ g y ∧ g y ≤ 1) :
      Tendsto (fun j => linkMean (b j) (e j) g) atTop (𝓝 (∫ y, g y ∂μ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := dense01_near hg hg1 (show 0 < ε / 4 by positivity)
    have h1 : |∫ y, g y ∂μ - ∫ y, dense01 n y ∂μ| ≤ ε / 4 := by
      rw [← integral_sub (int hg) (int (dense01_continuous n))]
      simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun y => g y - dense01 n y) (.of_forall hn)
    filter_upwards [(h n).eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by positivity))] with j hj
    have h2 := P1840.linkMean_near (b j) (e j) (by positivity) hn
    rw [Real.dist_eq, abs_lt] at hj ⊢
    rw [abs_le] at h1 h2
    constructor <;> linarith [hj.1, hj.2, h1.1, h1.2, h2.1, h2.2]
  obtain ⟨C, hC⟩ := (isCompact_range hf).isBounded.exists_pos_norm_le
  obtain ⟨hC0, hC⟩ := hC
  have hb (y) : |f y| ≤ C := hC _ (mem_range_self y)
  have h1 := unit (g := fun y => (f y + C) / (2 * C)) (by fun_prop) fun y => by
    have := abs_le.1 (hb y)
    exact ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩
  have h2 := unit (g := fun _ => 1) continuous_const fun y => ⟨zero_le_one, le_rfl⟩
  have h3 := (h1.const_mul (2 * C)).sub (h2.const_mul C)
  have e1 : 2 * C * ∫ y, (f y + C) / (2 * C) ∂μ - C * ∫ _, (1 : ℝ) ∂μ = ∫ y, f y ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub ((int (by fun_prop)).const_mul _) (int (by fun_prop))]
    exact integral_congr_ae (.of_forall fun y => by dsimp only; field_simp; ring)
  rw [e1] at h3
  refine h3.congr fun j => ?_
  unfold linkMean
  rw [mul_left_comm, mul_left_comm C, ← mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun t _ => by field_simp; ring

end Surface

/-- **`P1869.Gap4`**: what holds for the links of the central loop holds for all loops of positive chance. -/
theorem Gap4_of (hC : CriticalFK.S02.CLE4SphereLaw) (h9 : CriticalFK.S08.P5_9) : CriticalFK.P1869.Gap4 := by
  intro κ Ω _ x hx hn q hq hq0 hq1 hqa m hm hma r hr
  have hprob : IsProbabilityMeasure x.primary.law := (P589.surface_core κ x hx).1
  have hfair := fair_ae hC h9 hx hq1
  obtain ⟨φ, hφ⟩ := exists_surjective_nat (ℕ × (ℕ × ℕ))
  obtain ⟨s, hs, h1⟩ := nice_along hC h9 hx hn hqa r hr
  have d1 (n y) : 0 ≤ dense01 n y ∧ dense01 n y ≤ 1 := clip_bounds _
  have int (n j : ℕ) : Integrable (fun ω => |finiteSum x (dense01 (φ n).1) (φ n).2 j ω - limitSum x q m (dense01 (φ n).1) (φ n).2 ω|)
      x.primary.law := by
    refine Integrable.of_bound (continuous_abs.measurable.comp ((finiteSum_measurable hx (dense01_continuous _) (d1 _) _ j).sub
      (limitSum_measurable hx hq hq0 (dense01_continuous _) (d1 _) _))).aestronglyMeasurable 1 (hfair.mono fun ω a => unit_norm (diff_bounds ?_ ?_))
    · exact spread_bounds (a.mass j) fun i => mul_bounds (P1840.linkMean_bounds _ i (d1 _)) (bump_bounds _ _)
    · exact total_bounds hq0 a.chance fun l => mul_bounds (test_bounds hm (d1 _) _) (bump_bounds _ _)
  obtain ⟨t, ht, h2⟩ := all_small (μ := x.primary.law)
    (X := fun n j ω => |finiteSum x (dense01 (φ n).1) (φ n).2 j ω - limitSum x q m (dense01 (φ n).1) (φ n).2 ω|)
    int (fun _ _ _ => abs_nonneg _)
    (fun n => mean_converges hC h9 hx hn hq hq0 hq1 hqa hm (dense01_continuous _) (d1 _) (fun r hr => by
      obtain ⟨s, hs, h⟩ := hma r hr
      exact ⟨s, hs, h.mono fun ω h => h _ (dense01_continuous _)⟩) _) (hr.comp hs)
  refine ⟨s ∘ t, hs.comp ht, ?_⟩
  filter_upwards [h1, h2, hfair] with ω a1 a2 a3 i hi u hu e he f hf
  refine all_tests (fun n => ?_) hf
  have a4 := (a1.sub ht).sub hu
  refine links_of_sums (F := fun l => ∫ y, dense01 n y ∂m (label .marks x ω,l)) a4.loops (fun j => a3.mass _) hq0 a3.inj a3.chance a4.chances
    (fun j i => P1840.linkMean_bounds _ i (d1 n)) (fun l => test_bounds hm (d1 n) _) (fun k => ?_) i hi e he
  obtain ⟨p, hp⟩ := hφ (n,k)
  have h3 := (a2 p).comp hu.tendsto_atTop
  simp only [hp] at h3
  exact tendsto_iff_dist_tendsto_zero.2 h3

end CriticalFK.P1890
#print axioms CriticalFK.P1890.Gap4_of
