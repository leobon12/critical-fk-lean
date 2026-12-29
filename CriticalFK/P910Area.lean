import CriticalFK.P910Sub
import CriticalFK.P910Good
import CriticalFK.P910Regular
import CriticalFK.P658Probability
import CriticalFK.P483Area
import CriticalFK.P487Bad
import CriticalFK.P488Volume
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! P910: areas at the nodes. Pointwise part (lower limit from the children) and the limit law at the root. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P910
open S48 P658

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

/-- Area of a disk in the unit of its OWN perimeter. -/
def ownArea (F : S08.Filling) : ℝ := S03.diskVolume F.2 * areaUnit F.1

/-- The same at an address of the fan, 0 if there is no caller. -/
def areaAt (x : FanInput) (w : Window) (a : List ℕ) : ℝ :=
  match I01.joinedDisk x.1.2 with
  | none => 0
  | some J => match fanFrom J x.2 w a with
    | none => 0
    | some c => ownArea c.disk.filling

theorem areaAt_eq {x : FanInput} {w : Window} {a : List ℕ} {J} (hJ : I01.joinedDisk x.1.2 = some J) {c}
    (hc : fanFrom J x.2 w a = some c) : areaAt x w a = ownArea c.disk.filling := by
  unfold areaAt
  simp only [hJ, hc]

theorem unit_pos {k : ℕ} (hk : 2 ≤ k) : 0 < areaUnit k := by
  have h1 : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk)
  have h2 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  unfold areaUnit S03.v
  positivity

/-- The area of the limit disk at a node. -/
def limArea (Φ : FanSpace T Z) (z : Z) (a : List ℕ) : ℝ := (T.disk (Φ.node z a)).totalArea

/-- Sizes at the inner nodes and leaves in the form of `P483.unit_ratio`. -/
theorem ratio_tendsto {Φ : FanSpace T Z} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z} {d : ℕ} (h0 : Tendsto (fun n => (X n).1.1) atTop atTop)
    (h : NumberConvergence Φ X w z d) {a : List ℕ} (ha : a.length ≤ d) (hs : 0 < Φ.size z a) :
    ∃ p : ℕ → ℕ, Tendsto (fun n => areaUnit (X n).1.1 / areaUnit (p n)) atTop (𝓝 (Φ.size z a ^ 2)) ∧
      ∀ᶠ n in atTop, 0 < areaUnit (X n).1.1 ∧ 0 < areaUnit (p n) ∧ ∃ J, I01.joinedDisk (X n).1.2 = some J ∧ ∃ c,
        fanFrom J (X n).2 (w n) a = some c ∧ c.disk.filling.1 = p n := by
  let p : ℕ → ℕ := fun n => match I01.joinedDisk (X n).1.2 with
    | none => 0
    | some J => match fanFrom J (X n).2 (w n) a with
      | none => 0
      | some c => c.disk.filling.1
  have hp : ∀ {n J c}, I01.joinedDisk (X n).1.2 = some J → fanFrom J (X n).2 (w n) a = some c → p n = c.disk.filling.1 := by
    intro n J c hJ hc
    simp only [p, hJ, hc]
  have h1 : Tendsto (fun n => (p n : ℝ) / (X n).1.1) atTop (𝓝 (Φ.size z a)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [size_near h ha hε] with n ⟨J, hJ, c, hc, h2, _⟩
    rw [Real.dist_eq, hp hJ hc]; exact h2
  refine ⟨p, P483.unit_ratio hs h0 h1, ?_⟩
  have h2 : Tendsto (fun n => (p n : ℝ)) atTop atTop := by
    have h3 : Tendsto (fun n => ((X n).1.1 : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h0
    refine (h1.pos_mul_atTop hs h3).congr' ?_
    filter_upwards [h3.eventually_gt_atTop 0] with n hn; field_simp
  filter_upwards [h0.eventually_ge_atTop 2, h2.eventually_ge_atTop 2, size_near h ha one_pos] with n h3 h4 ⟨J, hJ, c, hc, _⟩
  exact ⟨unit_pos h3, unit_pos (by exact_mod_cast h4), J, hJ, c, hc, (hp hJ hc).symm⟩

/-- Convergence of the areas in the own unit and in the unit of the root are the same. -/
theorem area_iff {Φ : FanSpace T Z} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z} {d : ℕ} (h0 : Tendsto (fun n => (X n).1.1) atTop atTop)
    (h : NumberConvergence Φ X w z d) {a : List ℕ} (ha : a.length ≤ d) (hs : 0 < Φ.size z a) :
    AreaConvergence Φ X w z a ↔ Tendsto (fun n => areaAt (X n) (w n) a) atTop (𝓝 (limArea Φ z a)) := by
  obtain ⟨p, h1, h2⟩ := ratio_tendsto h0 h ha hs
  have hs2 : Φ.size z a ^ 2 ≠ 0 := by positivity
  constructor
  · intro hA
    have h3 : Tendsto (fun n => areaUnit (X n).1.1 / areaUnit (p n) * areaAt (X n) (w n) a) atTop
        (𝓝 (Φ.size z a ^ 2 * limArea Φ z a)) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [hA ε hε, h2] with n ⟨J, hJ, c, hc, h4⟩ ⟨u1, u2, J', hJ', c', hc', h5⟩
      obtain rfl := Option.some.inj (hJ.symm.trans hJ')
      obtain rfl := Option.some.inj (hc.symm.trans hc')
      have h6 : ownArea c.disk.filling = S03.diskVolume c.disk.filling.2 * areaUnit (p n) := by rw [← h5]; rfl
      rw [Real.dist_eq, areaAt_eq hJ hc, h6]
      convert h4 using 2
      rw [limArea]
      field_simp
    have h4 := (h1.inv₀ hs2).mul h3
    rw [← mul_assoc, inv_mul_cancel₀ hs2, one_mul] at h4
    refine h4.congr' ?_
    filter_upwards [h2] with n hn
    have u1 := hn.1.ne'
    have u2 := hn.2.1.ne'
    field_simp
  · intro hA ε hε
    filter_upwards [Metric.tendsto_nhds.1 (h1.mul hA) ε hε, h2] with n h4 ⟨u1, u2, J, hJ, c, hc, h5⟩
    refine ⟨J, hJ, c, hc, ?_⟩
    have h6 : ownArea c.disk.filling = S03.diskVolume c.disk.filling.2 * areaUnit (p n) := by rw [← h5]; rfl
    rw [Real.dist_eq, areaAt_eq hJ hc, h6] at h4
    convert h4 using 2
    rw [limArea]
    field_simp

/-- **Lower limit at an inner node, from the children.** -/
theorem lower_node {Φ : FanSpace T Z} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z} (hreg : Regular Φ z) {a : List ℕ}
    (A : NodeData X w a) (h1 : Level T (Φ.node z a) A.level) (h2 : Ranked Φ z A)
    (h3 : ∀ i, Tendsto (fun n => areaAt (X n) (w n) (a ++ [i])) atTop (𝓝 (limArea Φ z (a ++ [i])))) :
    ∀ ε > 0, ∀ᶠ n in atTop, limArea Φ z a - ε ≤ areaAt (X n) (w n) a := by
  have h4 := P483.lower_area h1 (by
    intro j hj
    have hj' : (S07.jumpEnumeration (Φ.path z a) j).isSome := by
      by_contra hn
      rw [Option.not_isSome_iff_eq_none] at hn
      have : T.piece (Φ.node z a) j = none := by
        change (match S07.jumpEnumeration (Φ.path z a) j with
          | none => none | some q => S07.jumpComponent (T.step (Φ.node z a)).branch q.1 q.2) = none
        rw [hn]
      rw [this] at hj; exact absurd hj (by simp)
    obtain ⟨i, hi⟩ := (hreg.2.2.2.2.2 a).2.2 j hj'
    have h5 : limArea Φ z (a ++ [i]) = (T.disk (T.shift j (Φ.node z a))).totalArea := by
      rw [limArea, hreg.2.1 a i, FanSpace.given, hi]
      split_ifs <;> rfl
    rw [← h5]
    refine ((h3 i).comp (tendsto_add_atTop_nat A.offset)).congr' ?_
    filter_upwards [h2 i] with n ⟨c, hc, P, hP, hf, _⟩
    rw [hi] at hP
    change areaAt (X (n + A.offset)) (w (n + A.offset)) (a ++ [i]) = _
    rw [areaAt_eq (A.chosen n) hc, ← hf]
    unfold LevelData.child kid finiteArea ownArea
    rw [hP]
    rfl)
  intro ε hε
  rw [← map_add_atTop_eq_nat A.offset, eventually_map]
  filter_upwards [h4 ε hε] with n hn
  rw [areaAt_eq (A.chosen n) (A.reads n)]
  refine hn.trans (le_of_eq ?_)
  have e1 := P488.reroot_vol (A.isReroot n)
  have e2 := (A.isReroot n).1
  exact congrArg₂ (fun (m : ℕ) (u : ℝ) => (m : ℝ) * u) e1 (congrArg areaUnit e2)

/-! The law at the root. -/

theorem fan_fst (k : ℕ) (S : Set S08.Filling) : fanLaw k {x | x.1 ∈ S} = finiteLaw k {x | x.1 ∈ S} := by
  haveI : IsProbabilityMeasure I01.seedLaw := ⟨by simp [I01.seedLaw]⟩
  haveI : IsProbabilityMeasure I01.seedsLaw := by unfold I01.seedsLaw; infer_instance
  rw [P487.law_fst]
  have e : {x : FanInput | x.1 ∈ S} = S ×ˢ univ := by ext; simp
  rw [e, fanLaw, Measure.prod_prod, measure_univ, mul_one]
  rfl

theorem no_atom (t : ℝ) : unitLaw.map LoopDisk.totalArea {t} = 0 := by
  rw [P483.limit_law_area, S03.inverseExponentialLaw]
  exact withDensity_absolutelyContinuous _ _ (measure_singleton t)

/-- Large areas at the root are not more likely than in the limit. -/
theorem root_area [IsProbabilityMeasure unitLaw] (t : ℝ) {η : ℝ≥0∞} (hη : 0 < η) :
    ∀ᶠ k in atTop, fanLaw k {x | t ≤ ownArea x.1} ≤ unitLaw {y | t < y.totalArea} + η := by
  have hp (k : ℕ) : IsProbabilityMeasure (finiteLaw k) := by unfold finiteLaw; infer_instance
  let μ : ProbabilityMeasure ℝ := ⟨unitLaw.map LoopDisk.totalArea, (Measure.isProbabilityMeasure_map_iff P483.measurable_totalArea.aemeasurable).2 inferInstance⟩
  let μs : ℕ → ProbabilityMeasure ℝ := fun k =>
    ⟨(finiteLaw k).map finiteArea, (Measure.isProbabilityMeasure_map_iff P483.measurable_finiteArea.aemeasurable).2 (hp k)⟩
  have h1 : Tendsto μs atTop (𝓝 μ) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun f => ?_
    change Tendsto (fun k => ∫ x, f x ∂((finiteLaw k).map finiteArea)) atTop (𝓝 (∫ x, f x ∂(unitLaw.map LoopDisk.totalArea)))
    rw [integral_map P483.measurable_totalArea.aemeasurable f.continuous.aestronglyMeasurable]
    refine (P483.area_limit f).congr fun k => ?_
    rw [integral_map P483.measurable_finiteArea.aemeasurable f.continuous.aestronglyMeasurable]
  have h2 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h1 (isClosed_Ici (a := t))
  have h3 : unitLaw.map LoopDisk.totalArea (Ici t) = unitLaw {y | t < y.totalArea} := by
    rw [← measure_congr (Ioi_ae_eq_Ici' (no_atom t)), Measure.map_apply P483.measurable_totalArea measurableSet_Ioi]
    rfl
  have h4 : unitLaw {y | t < y.totalArea} < unitLaw {y | t < y.totalArea} + η :=
    ENNReal.lt_add_right (measure_ne_top _ _) hη.ne'
  have h5 := eventually_lt_of_limsup_lt ((h2.trans_eq h3).trans_lt h4)
  filter_upwards [h5] with k hk
  refine le_of_eq_of_le ?_ hk.le
  rw [show fanLaw k {x | t ≤ ownArea x.1} = finiteLaw k {x | x.1 ∈ {F | t ≤ ownArea F}} from fan_fst k {F | t ≤ ownArea F}]
  change _ = (finiteLaw k).map finiteArea (Ici t)
  rw [Measure.map_apply P483.measurable_finiteArea measurableSet_Ici]
  rfl

end CriticalFK.P910
