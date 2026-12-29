import CriticalFK.P38PointKernel
import CriticalFK.P38HeightWalk

/-! Absorption of the actual point branch at every finite height barrier.
The probability is computed by disintegration in the successive cells,
including their random domains. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal Classical

namespace CriticalFK.P38
open S10

def PointChild (R : (V : Window) → ℝ → Fld V → Prop) (z : ℂ)
    (U : Window) (c : ℝ) (k : Fld U) : Prop :=
  (rootLayer U c k, k) ∈ pointRest R U z

theorem measurable_pointChild (hF : TwoValuedFamilySpec twoValuedFamily)
    {R : (V : Window) → ℝ → Fld V → Prop} (hR : MeasurableLocalProperty R)
    (z : ℂ) : MeasurableLocalProperty (PointChild R z) := by
  intro W
  have hle : MeasurableSet {p : Window × ℝ × Fld W | p.1 ≤ W} :=
    measurable_fst (Lib.N25_1.measurableSet_le_window W)
  have hm := P202.measurable_firstLayer hF W
  have hi : ∀ i, MeasurableSet {p : Window × ℝ × Fld W |
      z ∈ points (cell p.1 (P202.firstLayer W p) i) ∧
      cell p.1 (P202.firstLayer W p) i ≤ W ∧
      R (cell p.1 (P202.firstLayer W p) i) ((P202.firstLayer W p).label i)
        (restrictField (cell p.1 (P202.firstLayer W p) i) p.2.2)} := by
    intro i
    have hc := (P202.measurable_cell i).comp (measurable_fst.prodMk hm)
    have hl := (P202.measurable_label_apply i).comp hm
    exact ((hc.prodMk (measurable_const (a := z))) MoT.S05M2.meas_mem).inter
      ((hc.prodMk (hl.prodMk measurable_snd.snd)) (hR W))
  convert hle.inter (MeasurableSet.iUnion hi) using 1
  ext p
  by_cases hp : p.1 ≤ W
  · have he : P202.firstLayer W p = rootLayer p.1 p.2.1 (restrictField p.1 p.2.2) :=
      P202.firstLayer_of_le hp
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion,
      hp, true_and, PointChild, pointRest, he]
    constructor
    · rintro ⟨i, hz, hr⟩
      refine ⟨i, hz, (P202.cell_le' _ _ _).trans hp, ?_⟩
      rw [he]
      rwa [P202.restrict_restrict hp (P202.cell_le' _ _ _)] at hr
    · rintro ⟨i, hz, -, hr⟩
      refine ⟨i, hz, ?_⟩
      rw [he] at hr
      rwa [P202.restrict_restrict hp (P202.cell_le' _ _ _)]
  · simp only [mem_inter_iff, mem_ofPred_eq, hp, false_and]

def PointSurvives (B : ℝ) (z : ℂ) : ℕ → (U : Window) → ℝ → Fld U → Prop
  | 0, U, c, _ => z ∈ points U ∧ |c| < B
  | n + 1, U, c, k => |c| < B ∧ PointChild (PointSurvives B z n) z U c k

theorem measurable_pointSurvives (hF : TwoValuedFamilySpec twoValuedFamily)
    (B : ℝ) (z : ℂ) (n : ℕ) : MeasurableLocalProperty (PointSurvives B z n) := by
  induction n with
  | zero =>
    intro W
    have hle : MeasurableSet {p : Window × ℝ × Fld W | p.1 ≤ W} :=
      measurable_fst (Lib.N25_1.measurableSet_le_window W)
    have hz := ((measurable_fst : Measurable (Prod.fst : Window × ℝ × Fld W → Window)).prodMk
      (measurable_const (a := z))) MoT.S05M2.meas_mem
    exact hle.inter (hz.inter (measurableSet_lt measurable_snd.fst.abs measurable_const))
  | succ n ih =>
    intro W
    have hc : MeasurableSet {p : Window × ℝ × Fld W | |p.2.1| < B} :=
      measurableSet_lt measurable_snd.fst.abs measurable_const
    convert hc.inter (measurable_pointChild hF ih z W) using 1
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, PointSurvives]
    tauto

theorem pointSurvives_probability (hF : TwoValuedFamilySpec twoValuedFamily)
    (B : ℝ) (z : ℂ) (n : ℕ) (U : Window) (hU : P25.BoundedDisk U)
    (hz : z ∈ points U) (c : ℝ) :
    (gffLaw U (fun _ => c)) {k | PointSurvives B z n U c k} =
      ENNReal.ofReal (heightSurvival B (2 * heightGap) n c) := by
  induction n generalizing U c with
  | zero =>
    have := P202.isProbability_gff (P202.admissible_of_dirichlet (Or.inl hU)) c
    by_cases hc : |c| < B <;>
      simp only [PointSurvives, heightSurvival, hz, true_and, hc,
        ite_true, ite_false, ofPred_true, ofPred_false, measure_univ, measure_empty,
        ENNReal.ofReal_one, ENNReal.ofReal_zero]
  | succ n ih =>
    by_cases hc : |c| < B
    · simp only [PointSurvives, hc, true_and, heightSurvival, ite_true]
      rw [show {k : Fld U | PointChild (PointSurvives B z n) z U c k} =
        {k | (rootLayer U c k, k) ∈ pointRest (PointSurvives B z n) U z} from rfl,
        pointRest_probability hF hU c hz (measurable_pointSurvives hF B z n)
          (fun V hV hzV d => ih V hV hzV d),
        ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
        ENNReal.ofReal_add (heightSurvival_nonneg _ _ _ _) (heightSurvival_nonneg _ _ _ _)]
      norm_num only [ENNReal.ofReal_ofNat]
      simp only [div_eq_mul_inv, one_mul, mul_comm]
      rw [mul_add]
    · simp only [PointSurvives, hc, false_and, ofPred_false, measure_empty,
        heightSurvival, ite_false, ENNReal.ofReal_zero]

theorem pointSurvives_tendsto_zero (hF : TwoValuedFamilySpec twoValuedFamily)
    {B : ℝ} (hB : 0 < B) {U : Window} (hU : P25.BoundedDisk U)
    {z : ℂ} (hz : z ∈ points U) (c : ℝ) :
    Tendsto (fun n => (gffLaw U (fun _ => c)) {k | PointSurvives B z n U c k})
      atTop (𝓝 0) := by
  simp_rw [pointSurvives_probability hF B z _ U hU hz c]
  have hg : 0 < 2 * heightGap := by unfold heightGap; positivity
  simpa only [ENNReal.ofReal_zero, Function.comp_def] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (heightSurvival_tendsto_zero hB hg c)

theorem ae_pointSurvives_finite (hF : TwoValuedFamilySpec twoValuedFamily)
    {B : ℝ} (hB : 0 < B) {U : Window} (hU : P25.BoundedDisk U)
    {z : ℂ} (hz : z ∈ points U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∃ n, ¬ PointSurvives B z n U c k := by
  have he : (gffLaw U (fun _ => c)) {k | ∀ n, PointSurvives B z n U c k} = 0 := by
    apply le_antisymm _ bot_le
    apply ge_of_tendsto (pointSurvives_tendsto_zero hF hB hU hz c)
    exact Eventually.of_forall fun n => measure_mono fun k hk => hk n
  have hh := measure_eq_zero_iff_ae_notMem.1 he
  filter_upwards [hh] with k hk
  simpa only [mem_ofPred_eq, not_forall] using hk

theorem pointSurvives_of_all_heights {B : ℝ} {z : ℂ} {U : Window} {c : ℝ} {k : Fld U}
    (hh : ∀ m, z ∈ points (pointState U c k z m).1 ∧
      |(pointState U c k z m).2| < B) (n : ℕ) : PointSurvives B z n U c k := by
  induction n generalizing U c with
  | zero => exact hh 0
  | succ n ih =>
    refine ⟨(hh 0).2, ?_⟩
    let i := cellIndexAt U (rootLayer U c k) z
    have he : pointState U c k z 1 =
        (cell U (rootLayer U c k) i, (rootLayer U c k).label i) := by
      simp only [pointState, pointAddress, nodeState, nodeLayer, P202.restrict_self]
      rfl
    have hz1 := (hh 1).1
    rw [he] at hz1
    refine ⟨i, hz1, ih ?_⟩
    intro m
    have hm := hh (m + 1)
    rw [pointState_add, he] at hm
    exact hm

theorem ae_pointHeight_exits (hF : TwoValuedFamilySpec twoValuedFamily)
    {B : ℝ} (hB : 0 < B) {U : Window} (hU : P25.BoundedDisk U)
    {z : ℂ} (hz : z ∈ points U) (c : ℝ) :
    ∀ᵐ k ∂gffLaw U (fun _ => c), ∃ n, B ≤ |(pointState U c k z n).2| := by
  filter_upwards [ae_pointSurvives_finite hF hB hU hz c,
    ae_pointAddress_valid hF hU c hz] with k hk hv
  by_contra hn
  have hh : ∀ n, z ∈ points (pointState U c k z n).1 ∧
      |(pointState U c k z n).2| < B := by
    intro n
    exact ⟨(hv n).2, lt_of_not_ge fun h => hn ⟨n, h⟩⟩
  obtain ⟨n, hn⟩ := hk
  exact hn (pointSurvives_of_all_heights hh n)

#print axioms ae_pointHeight_exits

end CriticalFK.P38
