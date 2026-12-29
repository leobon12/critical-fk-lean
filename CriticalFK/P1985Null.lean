import CriticalFK.P1985Small
import CriticalFK.P1985Path
import CriticalFK.P1892Count
import CriticalFK.P1295Limit

/-! P1985: under a limit R₀ of the laws of the scales no linear form of the first coordinates, or of the durations, takes a given value; the
durations are positive; no path has a jump of a given size up to its duration, and none jumps at its duration. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P1985
open I01 P1923 P1956 P1893

variable {c : FiniteChartCode} {P : ℕ → ℝ} {R₀ : Measure ChartScales}

/-- A set with thin open neighbourhoods is a null set. -/
theorem null_of (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop)
    (hR : S03.WeakLimit (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j))) R₀) {B : Set ChartScales}
    (h : ∀ τ : ℝ, 0 < τ → ∃ O : Set ChartScales, IsOpen O ∧ B ⊆ O ∧ ∃ P₀ : ℝ, ∀ p ≥ P₀, 1 < p →
      completedReferenceLaw c p {k | keyScales c p k ∈ O} ≤ ENNReal.ofReal τ) : R₀ B = 0 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun τ hτ _ => ?_) zero_le
  rw [zero_add]
  obtain ⟨O, hO, hB, P₀, H⟩ := h τ hτ
  refine (measure_mono hB).trans (P1295.open_le hR hO ENNReal.coe_ne_top ?_)
  filter_upwards [hP.eventually_ge_atTop P₀] with j hj
  rw [Measure.map_apply (measurable_of_countable _) hO.measurableSet]
  exact (H (P j) hj (hP1 j)).trans (le_of_eq (ENNReal.ofReal_coe_nnreal))

theorem firsts_null (hc : c.Separable) (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop)
    (hR : S03.WeakLimit (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j))) R₀) {w : Fin c.firsts → ℝ} (hw : w ≠ 0) (q : ℝ) :
    R₀ {s | lin c w s = q} = 0 := by
  refine null_of hP1 hP hR fun τ hτ => ?_
  obtain ⟨η, P₀, hη, H⟩ := form_small c hc hw q hτ
  refine ⟨{s | |lin c w s - q| < η}, isOpen_lt ((lin_continuous c w).sub continuous_const).abs continuous_const, fun s hs => ?_, P₀, fun p hp hp1 => ?_⟩
  · have hs : lin c w s = q := hs
    rw [mem_ofPred_eq, hs, sub_self, abs_zero]; exact hη
  · have := H p hp hp1
    simpa only [mem_ofPred_eq, form_eq] using this

/-- Lengths of long words in a window. -/
theorem length_layer {δ α ε : ℝ} (hδ : 0 < δ) (hα : α ≠ 0) (hε : 0 < ε) : ∃ η P₀ : ℝ, 0 < η ∧ ∀ P ≥ P₀, 1 < P → ∀ x z,
    layer P δ (fun v => |α * ((v.length : ℝ) / F05.peelingTime P) + x| < η) z ≤ ENNReal.ofReal (ε * (F05.peelingTime P / P ^ 2)) := by
  obtain ⟨C, hC, H⟩ := P1427.endpointLaw_le hδ
  have hα' : 0 < |α| := abs_pos.2 hα
  obtain ⟨P₀, hT0⟩ := eventually_atTop.1 (P33.tendsto_peelingTime.eventually_ge_atTop (2 * C / ε))
  refine ⟨ε * |α| / (4 * C), P₀, by positivity, fun P hP hP1 x z => ?_⟩
  have hT := P1298.peelingTime_pos hP1
  have hP0 : 0 < P := by linarith
  have hT1 : 1 ≤ ε * F05.peelingTime P / (2 * C) := by
    have := hT0 P hP
    rw [div_le_iff₀ hε] at this
    rw [le_div_iff₀ (by positivity)]; linarith
  set T := F05.peelingTime P with hTd
  set η := ε * |α| / (4 * C) with hη
  calc layer P δ (fun v => |α * ((v.length : ℝ) / T) + x| < η) z
      ≤ ∑' n : ℕ, (if |α * n + T * x| < η * T then (1 : ℝ≥0∞) else 0) * ENNReal.ofReal (C / P ^ 2) := by
        refine ENNReal.tsum_le_tsum fun n => ?_
        have e0 : |α * ((n : ℝ) / T) + x| < η ↔ |α * n + T * x| < η * T := by
          have : α * ((n : ℝ) / T) + x = (α * n + T * x) / T := by field_simp
          rw [this, abs_div, abs_of_pos hT, div_lt_iff₀ hT]
        split_ifs with h1 h2 h2
        · refine mul_le_mul' (P1892.pcm_le_one _ _) (le_trans ?_ (H P hP1 n h1 z))
          rw [S12.endpointLaw, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _), event]
          exact measure_mono fun v hv => hv.1
        · have : event n (fun v => |α * ((v.length : ℝ) / T) + x| < η) z = 0 := by
            rw [event]
            convert measure_empty (μ := words n)
            refine eq_empty_of_forall_notMem fun v hv => h2 (e0.1 ?_)
            have h3 := hv.2
            rwa [List.length_ofFn] at h3
          rw [this, mul_zero]; exact zero_le
        · exact zero_le
        · exact zero_le
    _ ≤ ENNReal.ofReal (2 * (η * T) / |α| + 1) * ENNReal.ofReal (C / P ^ 2) := by
        rw [ENNReal.tsum_mul_right]
        exact mul_le_mul_left (P1892.window_count α (η * T) (T * x) hα (by positivity)) _
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have e1 : 2 * (η * T) / |α| = ε * T / (2 * C) := by rw [hη]; field_simp; ring
        rw [e1]
        calc (ε * T / (2 * C) + 1) * (C / P ^ 2) ≤ (ε * T / (2 * C) + ε * T / (2 * C)) * (C / P ^ 2) := by gcongr
          _ = _ := by field_simp; ring

/-- One word is exchanged in a sum over the sweeps. -/
theorem sum_update {S : ℕ} {A : Type} (f : Fin S → A → ℝ) (u : ℕ → A) (i₀ : Fin S) (v : A) :
    ∑ i, f i (Function.update u i₀.val v i.val) = f i₀ v + ∑ i ∈ Finset.univ.erase i₀, f i (u i.val) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), Function.update_self]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Function.update_of_ne fun h => Finset.ne_of_mem_erase hi (Fin.ext h)]

theorem duration_key (c : FiniteChartCode) (p : ℝ) (k : RawChartKey c) {i : ℕ} (hi : i < c.key.schema.sweeps) :
    (keyScales c p k).2.1 i = ((keyWord c k i).length : ℝ) / F05.peelingTime p := ite_eq_left hi

theorem duration_continuous (i : ℕ) : Continuous fun s : ChartScales => s.2.1 i := (continuous_apply i).comp continuous_snd.fst

theorem times_null (hc : c.Separable) (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop)
    (hR : S03.WeakLimit (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j))) R₀) {e : Fin c.key.schema.sweeps → ℝ} (he : e ≠ 0) (q : ℝ) :
    R₀ {s | ∑ i, e i * s.2.1 i = q} = 0 := by
  refine null_of hP1 hP hR fun τ hτ => ?_
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 he
  obtain ⟨δ, ζ, P₀, hδ, hζ, H⟩ := word_small c hc hτ
  obtain ⟨η, P₁, hη, L⟩ := length_layer hδ hi₀ hζ
  refine ⟨{s | |∑ i, e i * s.2.1 i - q| < η}, isOpen_lt (((continuous_finsetSum _ fun i _ =>
    continuous_const.mul (duration_continuous i.val)).sub continuous_const).abs) continuous_const, fun s hs => ?_, max P₀ P₁, fun p hp hp1 => ?_⟩
  · have hs : ∑ i, e i * s.2.1 i = q := hs
    rw [mem_ofPred_eq, hs, sub_self, abs_zero]; exact hη
  · refine (measure_mono fun k hk => ?_).trans (H p ((le_max_left _ _).trans hp) hp1
      (fun _ u => |∑ i : Fin c.key.schema.sweeps, e i * (((u i.val).length : ℝ) / F05.peelingTime p) - q| < η) i₀.val i₀.isLt fun Y u z => ?_)
    · have hk : |∑ i : Fin c.key.schema.sweeps, e i * (keyScales c p k).2.1 i - q| < η := hk
      simp only [duration_key c p k (Fin.isLt _)] at hk
      exact hk
    · refine le_trans (le_of_eq ?_) (L p ((le_max_right _ _).trans hp) hp1
        (∑ i ∈ Finset.univ.erase i₀, e i * (((u i.val).length : ℝ) / F05.peelingTime p) - q) z)
      congr 1; funext v
      rw [sum_update (fun i v => e i * ((v.length : ℝ) / F05.peelingTime p)) u i₀ v, add_sub_assoc]

theorem negative_null (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop)
    (hR : S03.WeakLimit (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j))) R₀) (i : ℕ) : R₀ {s | s.2.1 i < 0} = 0 := by
  refine null_of hP1 hP hR fun τ _ => ⟨_, isOpen_lt (duration_continuous i) continuous_const, subset_rfl, 0, fun p _ hp1 => ?_⟩
  have hT := P1298.peelingTime_pos hp1
  have : {k : RawChartKey c | keyScales c p k ∈ {s : ChartScales | s.2.1 i < 0}} = ∅ := by
    refine eq_empty_of_forall_notMem fun k hk => absurd (show (keyScales c p k).2.1 i < 0 from hk) (not_lt.2 ?_)
    change (0:ℝ) ≤ if i < c.key.schema.sweeps then ((keyWord c k i).length : ℝ) / F05.peelingTime p else 0
    split_ifs
    · positivity
    · exact le_rfl
  rw [this, measure_empty]; exact zero_le

/-- Scales with a jump of size near x, or a jump not much smaller near the end. -/
def Near (i : ℕ) (x ε : ℝ) : Set ChartScales :=
  {s | ∃ (a : Fin 2) (t : ℝ≥0), (t : ℝ) < s.2.1 i + ε ∧ x - ε < |leap (s.2.2 i) a t| ∧ (|leap (s.2.2 i) a t| < x + ε ∨ s.2.1 i - ε < t)}

theorem near_open (i : ℕ) (x ε : ℝ) : IsOpen (Near i x ε) := by
  let A : Set (ℝ × ℝ × ℝ) := {q | q.2.1 < q.1 + ε ∧ x - ε < |q.2.2| ∧ (|q.2.2| < x + ε ∨ q.1 - ε < q.2.1)}
  have hA : IsOpen A := by
    have a1 : IsOpen {q : ℝ × ℝ × ℝ | q.2.1 < q.1 + ε} := isOpen_lt (by fun_prop) (by fun_prop)
    have a2 : IsOpen {q : ℝ × ℝ × ℝ | x - ε < |q.2.2|} := isOpen_lt (by fun_prop) (by fun_prop)
    have a3 : IsOpen {q : ℝ × ℝ × ℝ | |q.2.2| < x + ε} := isOpen_lt (by fun_prop) (by fun_prop)
    have a4 : IsOpen {q : ℝ × ℝ × ℝ | q.1 - ε < q.2.1} := isOpen_lt (by fun_prop) (by fun_prop)
    exact a1.inter (a2.inter (a3.union a4))
  rw [isOpen_iff_mem_nhds]
  rintro s ⟨a, t, h1⟩
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.1 hA (s.2.1 i, (t : ℝ), leap (s.2.2 i) a t) h1
  have hη : 0 < ρ / 4 := by positivity
  have c2 : Tendsto (fun s' : ChartScales => s'.2.1 i) (𝓝 s) (𝓝 (s.2.1 i)) := (duration_continuous i).tendsto s
  have c3 : Tendsto (fun s' : ChartScales => s'.2.2 i) (𝓝 s) (𝓝 (s.2.2 i)) := ((continuous_apply i).comp continuous_snd.snd).tendsto s
  filter_upwards [c2 (Metric.ball_mem_nhds _ hη), c3 (leap_close (s.2.2 i) hη t)] with s' g3 g4
  obtain ⟨l, l1, l2⟩ := g4
  refine ⟨a, l t, hb (a := (s'.2.1 i, (l t : ℝ), leap (s'.2.2 i) a (l t))) ?_⟩
  have g3 : |s'.2.1 i - s.2.1 i| < ρ / 4 := g3
  rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
  simp only [Real.dist_eq]
  exact max_lt (by linarith) (max_lt (by linarith [l1 t]) (by linarith [l2 t le_rfl a]))

theorem near_hit {i : ℕ} (hi : i < c.key.schema.sweeps) {x ε p : ℝ} (hε : ε ≤ x) (hp : 1 < p) (k : RawChartKey c)
    (h : keyScales c p k ∈ Near i x ε) : Hit p ε x (keyWord c k i) := by
  obtain ⟨a, t, -, h2, h3⟩ := h
  have hT := P163.clock_pos hp
  change _ < |leap (stepWordPath p (keyWord c k i)) a t| at h2
  change |leap (stepWordPath p (keyWord c k i)) a t| < _ ∨ _ at h3
  obtain ⟨l, z, e1, e2, e3⟩ := word_leap hp (keyWord c k i) a t (abs_pos.1 (by linarith))
  rw [e2] at h2 h3
  refine ⟨l, z, e1, h2, h3.imp_right fun h5 => ?_⟩
  rw [duration_key c p k hi, e3, sub_lt_iff_lt_add, div_lt_iff₀ hT, add_mul, div_mul_cancel₀ _ hT.ne'] at h5
  linarith

theorem near_null (hc : c.Separable) (hP1 : ∀ j, 1 < P j) (hP : Tendsto P atTop atTop)
    (hR : S03.WeakLimit (fun j => (completedReferenceLaw c (P j)).map (keyScales c (P j))) R₀) {i : ℕ} (hi : i < c.key.schema.sweeps)
    {x : ℝ} (hx : 0 < x) : R₀ {s | ∀ ε : ℝ, 0 < ε → s ∈ Near i x ε} = 0 := by
  refine null_of hP1 hP hR fun τ hτ => ?_
  obtain ⟨δ, ζ, P₀, hδ, hζ, H⟩ := word_small c hc hτ
  obtain ⟨C, hC, L⟩ := layer_hit hδ (half_pos hx)
  have hε : 0 < min (x / 2) (ζ / C) := lt_min (by positivity) (by positivity)
  obtain ⟨P₁, L⟩ := L _ hε
  set ε := min (x / 2) (ζ / C)
  have h1 : ε ≤ x / 2 := min_le_left _ _
  have h2 : C * ε ≤ ζ := by
    have : ε ≤ ζ / C := min_le_right _ _
    rw [le_div_iff₀ hC] at this; linarith
  refine ⟨Near i x ε, near_open i x ε, fun s hs => hs ε hε, max P₀ P₁, fun p hp hp1 => ?_⟩
  have hT := P1298.peelingTime_pos hp1
  refine (measure_mono fun k hk => near_hit hi (by linarith) hp1 k hk).trans
    (H p ((le_max_left _ _).trans hp) hp1 (fun _ u => Hit p ε x (u i)) i hi fun Y u z => ?_)
  simp only [Function.update_self]
  refine (L p ((le_max_right _ _).trans hp) hp1 x (by linarith) z).trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr

end CriticalFK.P1985
