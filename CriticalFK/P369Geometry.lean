import CriticalFK.P369Budgets
import CriticalFK.P02InternalLocal
import Mathlib.Topology.Sequences
import Mathlib.Topology.EMetricSpace.Basic

noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P369
open S17

lemma internalDistance_refl {O : Window} (d : P02.Distance O)
    (hd : P02.IsLocalLengthMetric d) {V : Set O} {x : O} (hx : x ∈ V) :
    P02.internalDistance d V x x = 0 := by
  apply le_antisymm _ bot_le
  refine iInf_le_of_le (ContinuousMap.const _ x) (iInf_le_of_le rfl
    (iInf_le_of_le rfl (iInf_le_of_le (fun _ => hx) ?_)))
  simp [P02.curveLength, hd.metric.1]

lemma internalDistance_triangle {O : Window} (d : P02.Distance O)
    (hd : P02.IsLocalLengthMetric d) (V : Set O) (x y z : O) :
    P02.internalDistance d V x z ≤
      P02.internalDistance d V x y + P02.internalDistance d V y z := by
  simp only [P02.internalDistance_eq_library d hd]
  exact @LQGMetric.MetricGeometry.internalEDist_triangle O
    (P02.metricSpace d hd).toPseudoEMetricSpace V x y z

lemma internalDistance_chain {O : Window} (d : P02.Distance O)
    (hd : P02.IsLocalLengthMetric d) (V : Set O) (m : ℕ) (v : ℕ → O)
    (hv : v 0 ∈ V) : P02.internalDistance d V (v 0) (v m) ≤
      ∑ i ∈ Finset.range m, P02.internalDistance d V (v i) (v (i + 1)) := by
  induction m with
  | zero => simp [internalDistance_refl d hd hv]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    exact (internalDistance_triangle d hd V _ _ _).trans (add_le_add ih le_rfl)

lemma compact_internal_radius {O : Window} (d : P02.Distance O)
    (hd : P02.IsLocalLengthMetric d) {K V : Set O} (hK : IsCompact K)
    (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ x ∈ K, ∀ y : O, d (x, y) < δ →
      P02.internalDistance d V x y = d (x, y) := by
  choose N hN hNV heq using fun x (hx : x ∈ K) =>
    P02.internalDistance_locally_eq d hd V hV x (hKV hx)
  letI := P02.metricSpace d hd
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_emetric_nhds' hK hN
  obtain ⟨ε, hε, hεδ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hδ
  refine ⟨ε, by exact_mod_cast hε, fun x hx y hxy => ?_⟩
  obtain ⟨z, hz⟩ := hball x hx
  apply heq z z.2 x (hz (by change d (x, x) < δ; simpa only [hd.metric.1] using hδ)) y
  apply hz
  change d (y, x) < δ
  rw [hd.metric.2.2.1]
  exact hxy.trans hεδ

lemma vertex_in_range {Ω O W} {E : PassageData Ω O W} (hE : E.WalkLaws)
    {ω : Ω} {j : ℕ} {w : W j} (hw : E.available ω j w)
    {a : ℕ} (ha : a ≤ E.edges ω j w) :
    E.vertex ω j w a ∈ range (E.draw ω j w) := by
  have hh := (hE ω j w hw).2.2.1 a a le_rfl ha
  exact hh.2.2.2.2 (hh.2.2.1 ▸ mem_range_self (0 : unitInterval))

lemma subwalk_protected {Ω O W} {E : PassageData Ω O W} (hE : E.WalkLaws)
    {ω : Ω} {r : ℕ → ℕ} {w : (n : ℕ) → W (r n)} {K : Set O} {x y u v : O}
    (hp : Protected E ω r w K x y) (hu : u ∈ K) (hv : v ∈ K)
    (a b : ℕ → ℕ) (hab : ∀ n, a n ≤ b n) (hb : ∀ n, b n ≤ E.edges ω (r n) (w n))
    (ha0 : Tendsto (fun n => E.vertex ω (r n) (w n) (a n)) atTop (𝓝 u))
    (hb1 : Tendsto (fun n => E.vertex ω (r n) (w n) (b n)) atTop (𝓝 v)) :
    Protected E ω r (fun n => E.part (r n) (w n) (a n) (b n)) K u v := by
  have hh n := (hE ω (r n) (w n) (hp.2.2.2.2.1 n)).2.2.1 (a n) (b n) (hab n) (hb n)
  refine ⟨hp.1, hp.2.1, hu, hv, fun n => (hh n).1, ?_, ?_, ?_⟩
  · simpa only [funext (fun n => (hh n).2.2.1)] using ha0
  · simpa only [funext (fun n => (hh n).2.2.2.1)] using hb1
  · intro V hV hKV
    filter_upwards [hp.2.2.2.2.2.2.2 V hV hKV] with n hn
    exact (hh n).2.2.2.2.trans hn

end CriticalFK.P369
