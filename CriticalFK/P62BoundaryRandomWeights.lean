import CriticalFK.P62BoundarySequence
import QuantumZipper.Proofs.LQG.GoodSample

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P62.Boundary
open MoT MoT.Anc MoT.S03A2

theorem aemeasurable_add_regular {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {H : Ω → Fld U} (hH : Measurable H) {w : Ω → ℂ → ℝ}
    (hw : Measurable fun p : Ω × ℂ => w p.1 p.2)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (w ω) (points U)) :
    AEMeasurable (fun ω => H ω + regular U (w ω)) P := by
  obtain ⟨B, hB, hm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hc)
  let w' : Ω → ℂ → ℝ := fun ω z => if ω ∈ B then 0 else w ω z
  have hw' : Measurable fun p : Ω × ℂ => w' p.1 p.2 :=
    Measurable.ite (hm.preimage measurable_fst) measurable_const hw
  have hc' (ω) : ContinuousOn (w' ω) (points U) := by
    by_cases hω : ω ∈ B
    · simpa [w', hω] using (continuousOn_const : ContinuousOn (fun _ : ℂ => (0 : ℝ)) (points U))
    · simpa [w', hω] using (show ContinuousOn (w ω) (points U) from by_contra fun hh => hω (hB hh))
  apply (S03S2.meas_add hH (S03S2.meas_reg hw' (fun ω => S03S2.loc_cont (hc' ω)))).aemeasurable.congr
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with ω hω
  simp [w', hω]

theorem weighted_below_aemeasurable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {U : Window} {I : Set ℝ} (hI : FlatEdge U I) {H : Ω → Fld U}
    (hH : Measurable H) (hLaw : LocGFFEdge U I (P.map H)) {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2)
    {w : Ω → ℂ → ℝ} (hw : Measurable fun p : Ω × ℂ => w p.1 p.2)
    (hc : ∀ᵐ ω ∂P, ContinuousOn (w ω) (points U ∪ onLine I)) :
    AEMeasurable (fun ω => (S04.boundaryBelow γ I (H ω)).withDensity
      (fun x => ENNReal.ofReal (Real.exp (γ / 2 * w ω x)))) P := by
  apply ((measurable_below γ hI).comp_aemeasurable
    (aemeasurable_add_regular hH hw (hc.mono fun _ hh => hh.mono subset_union_left))).congr
  filter_upwards [hc, ae_of_ae_map hH.aemeasurable (edge_class hγ U I (P.map H) hI hLaw)] with ω hc hh
  exact below_add hI hh.self hc

theorem vague_varying_exp {I : Set ℝ} (hI : IsOpen I) {m : ℕ → Measure ℝ} {μ : Measure ℝ}
    (hm : ∀ n, S04.LocalFiniteOn I (m n)) (H : Vg I m μ)
    {v : ℝ → ℝ} {u : ℕ → ℝ → ℝ} (hv : ContinuousOn v I)
    (hu : ∀ n, ContinuousOn (u n) I)
    (hc : ∀ K, IsCompact K → K ⊆ I → ∀ ε > 0,
      ∀ᶠ n in atTop, ∀ x ∈ K, |u n x - v x| < ε) :
    Vg I (fun n => (m n).withDensity (fun x => ENNReal.ofReal (Real.exp (u n x))))
      (μ.withDensity (fun x => ENNReal.ofReal (Real.exp (v x)))) := by
  have hloc := weighted_local hI ⟨H.1, H.2.1⟩ hv.rexp
  refine ⟨hloc.1, hloc.2, fun f hf hs ht => ?_⟩
  simp only [weighted_integral hI H.1 hv.rexp (fun _ => (Real.exp_pos _).le),
    weighted_integral hI (hm _).1 (hu _).rexp (fun _ => (Real.exp_pos _).le)]
  exact QuantumZipper.GoodSample.tendsto_integral_exp_mul hI
    (Eventually.of_forall fun n K hK hKI => (hm n).2 K hK hKI) H.2.2 hv
    (Eventually.of_forall hu) hc hf hs ht

theorem le_compactSup {K : Set ℂ} (hK : IsCompact K) {f : ℂ → ℝ}
    (hf : ContinuousOn f K) {z : ℂ} (hz : z ∈ K) : |f z| ≤ S04.compactSup K f := by
  apply le_csSup (hK.image_of_continuousOn hf.abs).bddAbove
  exact mem_image_of_mem (fun z => |f z|) hz

theorem scaled_uniform {I : Set ℝ} {K : Set ℝ} (hK : IsCompact K) (hKI : K ⊆ I)
    {v : ℝ → ℝ} (hv : ContinuousOn v I) {u : ℕ → ℝ → ℝ} {a : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 1))
    (hu : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ K, |u n x - v x| < ε) :
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ x ∈ K, |a n * u n x - v x| < ε := by
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hv.mono hKI)
  let C := max B 1
  have hC : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  intro ε hε
  have he := (Metric.tendsto_nhds.1 ha) (min 1 (ε / (2 * C))) (lt_min zero_lt_one (div_pos hε (by positivity)))
  filter_upwards [he, hu (ε / 4) (by positivity)] with n hn hu x hx
  have hn1 : |a n - 1| < 1 := (by simpa only [Real.dist_eq] using hn : |a n - 1| < min 1 (ε / (2 * C))) |>.trans_le (min_le_left _ _)
  have hn2 : |a n - 1| < ε / (2 * C) := (by simpa only [Real.dist_eq] using hn : |a n - 1| < min 1 (ε / (2 * C))) |>.trans_le (min_le_right _ _)
  have han : |a n| ≤ 2 := by rw [abs_le]; obtain ⟨h1, h2⟩ := abs_lt.1 hn1; constructor <;> linarith
  have hvb : |v x| ≤ C := (hB x hx).trans (le_max_left _ _)
  calc
    |a n * u n x - v x| = |a n * (u n x - v x) + (a n - 1) * v x| := by congr 1; ring
    _ ≤ |a n| * |u n x - v x| + |a n - 1| * |v x| := by simpa only [abs_mul] using abs_add_le (a n * (u n x - v x)) ((a n - 1) * v x)
    _ ≤ 2 * |u n x - v x| + |a n - 1| * C := add_le_add
      (mul_le_mul_of_nonneg_right han (abs_nonneg _)) (mul_le_mul_of_nonneg_left hvb (abs_nonneg _))
    _ < 2 * (ε / 4) + (ε / (2 * C)) * C := add_lt_add (mul_lt_mul_of_pos_left (hu x hx) two_pos)
      (mul_lt_mul_of_pos_right hn2 hC)
    _ = ε := by field_simp [ne_of_gt hC]; ring

end CriticalFK.P62.Boundary
