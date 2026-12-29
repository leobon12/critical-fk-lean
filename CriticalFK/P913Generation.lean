import CriticalFK.P913Ranks
import CriticalFK.P492CellMass

/-! P913: the area of the root is the sum of the areas of the cells of one generation of the fan. The addresses of a
generation are those of `P492.Addr`; the cells are read through `node`, `sizeFrom`, `viewFrom`. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped ENNReal Classical
namespace CriticalFK.P913
open S48 S07 P660
open P492 (Addr)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} {z : Z}

/-- An address of a generation as a list. -/
def lst : {d : ℕ} → Addr d → List ℕ
  | 0, _ => []
  | _ + 1, a => a.1 :: lst a.2

theorem lst_length : ∀ {d : ℕ} (a : Addr d), (lst a).length = d
  | 0, _ => rfl
  | d + 1, a => by simp [lst, lst_length a.2]

theorem lst_injective : ∀ {d : ℕ}, Function.Injective (lst (d := d))
  | 0 => fun a b _ => Subsingleton.elim (α := Unit) a b
  | d + 1 => fun a b h => by
    simp only [lst, List.cons.injEq] at h
    exact Prod.ext h.1 (lst_injective h.2)

theorem measurable_view (Φ : FanSpace T Z) (z : Z) : ∀ a b, Measurable (Φ.viewFrom z b a)
  | [], _ => measurable_id
  | _ :: a, _ => (P492.measurable_ext _).comp (measurable_view Φ z a _)

theorem view_maps (h : SampleGood Φ z) : ∀ a b,
    MapsTo (Φ.viewFrom z b a) (Metric.closedBall 0 1) (Metric.closedBall 0 1)
  | [], _ => mapsTo_id _
  | i :: a, b => (P492.map_closed (h.1 b).1.1 ((h.1 b).1.1.2.2.2.2.2.2.2.2.1 _ ((h.1 b).1.2.2 i))).comp
      (view_maps h a (b ++ [i]))

theorem turn_area (u : ℝ) (y : LoopDisk) : (turn u y).area = y.area := rfl

theorem rooted_area (Φ : FanSpace T Z) (z : Z) (a : List ℕ) : (Φ.rooted z a).area = (T.disk (Φ.node z a)).area := by
  unfold FanSpace.rooted
  split_ifs
  · exact turn_area _ _
  · rfl

theorem child_area (h : SampleGood Φ z) (b : List ℕ) (i : ℕ) :
    (T.disk (Φ.node z (b ++ [i]))).area = (T.disk (T.shift (bySize (Φ.path z b) i) (Φ.node z b))).area := by
  rw [h.2 b i]
  unfold FanSpace.given
  dsimp only
  split_ifs
  · exact turn_area _ _
  · rfl

/-- The part of the area of the node `b` which belongs to its descendant `a`. -/
def part (Φ : FanSpace T Z) (z : Z) (b a : List ℕ) : Measure ℂ :=
  ENNReal.ofReal (Φ.sizeFrom z b a ^ 2) • (T.disk (Φ.node z (b ++ a))).area.map (Φ.viewFrom z b a)

theorem part_nil (b : List ℕ) : part Φ z b [] = (T.disk (Φ.node z b)).area := by
  change ENNReal.ofReal ((1 : ℝ) ^ 2) • (T.disk (Φ.node z (b ++ []))).area.map id = _
  simp

theorem part_cons (b : List ℕ) (i : ℕ) (a : List ℕ) :
    part Φ z b (i :: a) = ENNReal.ofReal (jumpSize (Φ.path z b) (bySize (Φ.path z b) i) ^ 2) •
      (part Φ z (b ++ [i]) a).map (T.map (Φ.node z b) (bySize (Φ.path z b) i)) := by
  have hm : Measurable (T.map (Φ.node z b) (bySize (Φ.path z b) i)) := P492.measurable_ext _
  have he : b ++ i :: a = b ++ [i] ++ a := by simp
  simp only [part, FanSpace.sizeFrom, FanSpace.viewFrom, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), he]
  rw [Measure.map_smul _ hm.aemeasurable, smul_smul, Measure.map_map hm (measurable_view Φ z a _)]

theorem split_node (h : SampleGood Φ z) (b : List ℕ) :
    (T.disk (Φ.node z b)).area = Measure.sum fun i : ℕ =>
      ENNReal.ofReal (jumpSize (Φ.path z b) (bySize (Φ.path z b) i) ^ 2) •
        (T.disk (Φ.node z (b ++ [i]))).area.map (T.map (Φ.node z b) (bySize (Φ.path z b) i)) := by
  obtain ⟨hi, hs⟩ := (h.1 b).2.2
  refine (P492.split_area (h.1 b).2.1).trans ?_
  ext S hS
  rw [Measure.sum_apply _ hS, Measure.sum_apply _ hS]
  simp_rw [child_area h b]
  refine (Function.Injective.tsum_eq (f := fun j => (ENNReal.ofReal (jumpSize (Φ.path z b) j ^ 2) •
    (T.disk (T.shift j (Φ.node z b))).area.map (T.map (Φ.node z b) j)) S) hi ?_).symm
  intro j hj
  refine (hs j).1 ?_
  by_contra hn
  refine hj ?_
  have h0 : jumpSize (Φ.path z b) j = 0 := jump_zero hn
  simp [h0]

theorem generation (h : SampleGood Φ z) : ∀ (d : ℕ) (b : List ℕ),
    (T.disk (Φ.node z b)).area = Measure.sum fun a : Addr d => part Φ z b (lst a)
  | 0, b => by
    change _ = Measure.sum fun _ : Unit => part Φ z b []
    simp [part_nil]
  | d + 1, b => by
    rw [split_node h b]
    have he (i : ℕ) : ENNReal.ofReal (jumpSize (Φ.path z b) (bySize (Φ.path z b) i) ^ 2) •
        (T.disk (Φ.node z (b ++ [i]))).area.map (T.map (Φ.node z b) (bySize (Φ.path z b) i)) =
        Measure.sum fun a : Addr d => part Φ z b (lst (d := d + 1) (i, a)) := by
      have hm : Measurable (T.map (Φ.node z b) (bySize (Φ.path z b) i)) := P492.measurable_ext _
      rw [generation h d (b ++ [i]), Measure.map_sum hm.aemeasurable]
      ext S hS
      simp only [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hS, lst, part_cons, ENNReal.tsum_mul_left]
    simp_rw [he]
    exact Measure.sum_sum _

/-- The mass of a cell in the unit of the root. -/
def mass (Φ : FanSpace T Z) (z : Z) (a : List ℕ) : ℝ := Φ.size z a ^ 2 * (T.disk (Φ.node z a)).totalArea

theorem mass_nonneg (a : List ℕ) : 0 ≤ mass Φ z a := mul_nonneg (sq_nonneg _) ENNReal.toReal_nonneg

theorem part_univ (a : List ℕ) : part Φ z [] a univ = ENNReal.ofReal (mass Φ z a) := by
  rw [part, Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_view Φ z a _) MeasurableSet.univ]
  simp only [preimage_univ, mass, LoopDisk.totalArea, ENNReal.ofReal_mul (sq_nonneg _), List.nil_append,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- Finitely many cells of a generation carry nearly the whole area. -/
theorem finite_mass (h : SampleGood Φ z) (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ J : Finset (Addr d), (T.disk (Φ.node z [])).totalArea - η < ∑ a ∈ J, mass Φ z (lst a) := by
  by_cases hsmall : (T.disk (Φ.node z [])).totalArea < η
  · exact ⟨∅, by simpa using sub_neg.mpr hsmall⟩
  have hA : 0 < (T.disk (Φ.node z [])).totalArea := hη.trans_le (le_of_not_gt hsmall)
  have hsum : ∑' a : Addr d, ENNReal.ofReal (mass Φ z (lst a)) = ENNReal.ofReal (T.disk (Φ.node z [])).totalArea := by
    rw [LoopDisk.totalArea, ENNReal.ofReal_toReal (measure_ne_top (T.disk (Φ.node z [])).area univ),
      generation h d [], Measure.sum_apply _ MeasurableSet.univ]
    simp only [part_univ]
  have hlt : ENNReal.ofReal ((T.disk (Φ.node z [])).totalArea - η) <
      ENNReal.ofReal (T.disk (Φ.node z [])).totalArea :=
    (ENNReal.ofReal_lt_ofReal_iff hA).2 (by linarith)
  rw [← hsum, ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hlt
  obtain ⟨J, hJ⟩ := hlt
  rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => mass_nonneg _] at hJ
  exact ⟨J, (ENNReal.ofReal_lt_ofReal_iff'.1 hJ).1⟩

theorem part_cover (h : SampleGood Φ z) (a : List ℕ) {S : Set ℂ} (hS : MeasurableSet S)
    (hc : Φ.view z a '' Metric.closedBall 0 1 ⊆ S) : part Φ z [] a S = ENNReal.ofReal (mass Φ z a) := by
  rw [← part_univ a]
  unfold part
  simp only [Measure.smul_apply, smul_eq_mul]
  congr 1
  rw [Measure.map_apply (measurable_view Φ z a _) hS, Measure.map_apply (measurable_view Φ z a _) MeasurableSet.univ]
  apply measure_congr
  filter_upwards [ae_iff.2 (h.1 ([] ++ a)).1.1.1.2.2.1] with w hw
  exact propext (iff_of_true (hc ⟨w, Metric.ball_subset_closedBall hw, rfl⟩) (mem_univ _))

theorem cells_mass_le (h : SampleGood Φ z) {d : ℕ} (J : Finset (Addr d)) {S : Set ST3.Sphere} (hS : MeasurableSet S)
    (hc : ∀ a ∈ J, ∀ w ∈ Metric.closedBall (0 : ℂ) 1, OnePoint.some (Φ.view z (lst a) w) ∈ S) :
    ENNReal.ofReal (∑ a ∈ J, mass Φ z (lst a)) ≤ ((T.disk (Φ.node z [])).area.map OnePoint.some) S := by
  have hm := OnePoint.continuous_coe.measurable hS
  rw [ENNReal.ofReal_sum_of_nonneg fun a _ => mass_nonneg _,
    Measure.map_apply OnePoint.continuous_coe.measurable hS, generation h d [], Measure.sum_apply _ hm]
  calc
    _ = ∑ a ∈ J, part Φ z [] (lst a) (OnePoint.some ⁻¹' S) := by
      refine Finset.sum_congr rfl fun a ha => (part_cover h _ hm ?_).symm
      rintro _ ⟨w, hw, rfl⟩
      exact hc a ha w hw
    _ ≤ _ := ENNReal.sum_le_tsum J

#print axioms finite_mass
#print axioms cells_mass_le
end CriticalFK.P913
