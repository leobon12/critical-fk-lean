import CriticalFK.P913Area
import CriticalFK.P170CutLaw
import CriticalFK.P1637Tree

/-! P1701: two finite measures which give the same mass to the same small sets are equal; the area of the glued sphere. -/
noncomputable section
open Set Filter Topology MeasureTheory Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1701
open S48

section abstract
variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- `μ` and `ν` are sums of pieces with the same masses, carried by the same sets of diameter at most `ε`. -/
def Pieces (μ ν : Measure X) (ε : ℝ) : Prop :=
  ∃ (I : Type) (m n : I → Measure X) (K : I → Set X), μ = Measure.sum m ∧ ν = Measure.sum n ∧ (∀ i, m i univ = n i univ) ∧
    (∀ i, ∀ᵐ x ∂m i, x ∈ K i) ∧ (∀ i, ∀ᵐ x ∂n i, x ∈ K i) ∧ ∀ i, ∀ x ∈ K i, ∀ y ∈ K i, dist x y ≤ ε

omit [BorelSpace X] in
theorem Pieces.symm {μ ν : Measure X} {ε : ℝ} (h : Pieces μ ν ε) : Pieces ν μ ε := by
  obtain ⟨I, m, n, K, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨I, n, m, K, h2, h1, fun i => (h3 i).symm, h5, h4, h6⟩

theorem Pieces.le {μ ν : Measure X} {ε : ℝ} (h : Pieces μ ν ε) {F : Set X} (hF : IsClosed F) : μ F ≤ ν (cthickening ε F) := by
  obtain ⟨I, m, n, K, rfl, rfl, h3, h4, h5, h6⟩ := h
  rw [Measure.sum_apply _ hF.measurableSet, Measure.sum_apply _ isClosed_cthickening.measurableSet]
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases hi : (K i ∩ F).Nonempty
  · obtain ⟨y, hy, hyF⟩ := hi
    refine (measure_mono (subset_univ F)).trans ((h3 i).trans ?_).le
    refine (measure_congr ?_).symm
    filter_upwards [h5 i] with x hx
    exact propext (iff_of_true (mem_cthickening_of_dist_le x y ε F hyF (h6 i x hx y hy)) (mem_univ x))
  · have : m i F = 0 := by
      refine measure_mono_null (fun x hx hK => hi ⟨x, hK, hx⟩) (ae_iff.1 (h4 i))
    rw [this]; exact zero_le

theorem Pieces.eq {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : ∀ ε > 0, Pieces μ ν ε) : μ = ν := by
  have key : ∀ {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν], (∀ ε > 0, Pieces μ ν ε) → ∀ F, IsClosed F → μ F ≤ ν F := by
    intro μ ν _ _ h F hF
    have h1 : Tendsto (fun r => ν (cthickening r F)) (𝓝[>] 0) (𝓝 (ν F)) :=
      (tendsto_measure_cthickening_of_isClosed ⟨1, one_pos, measure_ne_top _ _⟩ hF).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact (h r hr).le hF
  have h' : ∀ F, IsClosed F → μ F = ν F := fun F hF => le_antisymm (key h F hF) (key (fun ε hε => (h ε hε).symm) F hF)
  refine ext_of_generate_finite {s | IsClosed s} ?_ ?_ (fun s hs => h' s hs) (h' univ isClosed_univ)
  · rw [BorelSpace.measurable_eq (α := X)]; exact borel_eq_generateFrom_isClosed
  · exact fun s hs t ht _ => hs.inter ht

end abstract

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- The area of the glued sphere, in the unit of the pair. -/
def areaSum (Φ : FanSpace T Z) (q : ℝ × (Bool → Z)) (e : Bool → S08.SphereClosureMap) : Measure ST1.Sphere :=
  ∑ side, ENNReal.ofReal (q.1 ^ 2) • (P1637.rootDisk Φ q side).area.map (S08.closureExtension (e side))

instance areaSum_finite (q : ℝ × (Bool → Z)) (e : Bool → S08.SphereClosureMap) : IsFiniteMeasure (areaSum Φ q e) := by
  have : ∀ side, IsFiniteMeasure ((P1637.rootDisk Φ q side).area) := fun side => by unfold LoopDisk.area; infer_instance
  refine ⟨?_⟩
  simp only [areaSum, Fintype.sum_bool, Measure.add_apply, Measure.smul_apply, smul_eq_mul]
  exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _),
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩

/-- The piece of the area in one cell. -/
def cellArea (Φ : FanSpace T Z) (q : ℝ × (Bool → Z)) (e : Bool → S08.SphereClosureMap) (s : Bool) (a : List ℕ) : Measure ST1.Sphere :=
  ENNReal.ofReal (q.1 ^ 2) • (P913.part Φ (q.2 s) [] a).map (S08.closureExtension (e s))

theorem areaSum_split {q : ℝ × (Bool → Z)} (h : ∀ s, P913.SampleGood Φ (q.2 s)) (e : Bool → S08.SphereClosureMap) (d : ℕ) :
    areaSum Φ q e = Measure.sum fun i : Bool × P492.Addr d => cellArea Φ q e i.1 (P913.lst i.2) := by
  have h1 : ∀ s, ENNReal.ofReal (q.1 ^ 2) • (P1637.rootDisk Φ q s).area.map (S08.closureExtension (e s)) =
      Measure.sum fun a : P492.Addr d => cellArea Φ q e s (P913.lst a) := fun s => by
    have h2 : (P1637.rootDisk Φ q s).area = Measure.sum fun a : P492.Addr d => P913.part Φ (q.2 s) [] (P913.lst a) :=
      P913.generation (h s) d []
    rw [h2, Measure.map_sum (P170.measurable_closureExtension _).aemeasurable]
    ext S hS
    simp only [cellArea, Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hS, ENNReal.tsum_mul_left]
  unfold areaSum
  simp only [h1]
  ext S hS
  rw [Fintype.sum_bool, Measure.add_apply, Measure.sum_apply _ hS, Measure.sum_apply _ hS, Measure.sum_apply _ hS,
    ENNReal.tsum_prod (f := fun s a => cellArea Φ q e s (P913.lst a) S), tsum_bool, add_comm]

theorem cellArea_univ (q : ℝ × (Bool → Z)) (e : Bool → S08.SphereClosureMap) (s : Bool) (a : List ℕ) :
    cellArea Φ q e s a univ = ENNReal.ofReal ((q.1 * Φ.size (q.2 s) a) ^ 2 * (T.disk (Φ.node (q.2 s) a)).totalArea) := by
  rw [cellArea, Measure.smul_apply, smul_eq_mul, Measure.map_apply (P170.measurable_closureExtension _) MeasurableSet.univ,
    preimage_univ, P913.part_univ, ← ENNReal.ofReal_mul (sq_nonneg _), P913.mass, mul_pow, mul_assoc]

/-- The cell of `(s, a)` on the sphere. -/
def shown (Φ : FanSpace T Z) (q : ℝ × (Bool → Z)) (e : Bool → S08.SphereClosureMap) (s : Bool) (a : List ℕ) : Set ST1.Sphere :=
  S08.closureExtension (e s) '' (Φ.view (q.2 s) a '' closedBall 0 1)

theorem cellArea_carried {q : ℝ × (Bool → Z)} (h : ∀ s, P913.SampleGood Φ (q.2 s)) (e : Bool → S08.SphereClosureMap) (s : Bool)
    (a : List ℕ) : ∀ᵐ x ∂cellArea Φ q e s a, x ∈ shown Φ q e s a := by
  have hv := P913.measurable_view Φ (q.2 s) a []
  have hE := P170.measurable_closureExtension (e s)
  refine Measure.ae_smul_measure ?_ _
  unfold P913.part
  rw [Measure.map_smul _ hE.aemeasurable, Measure.map_map hE hv]
  refine Measure.ae_smul_measure ?_ _
  have hK : IsCompact (shown Φ q e s a) := by
    have h1 : ContinuousOn (Φ.view (q.2 s) a) (closedBall 0 1) :=
      (P654.viewFrom_chart Φ (q.2 s) (fun a i => P485.map_chart ((h s).1 a).1.1
        (((h s).1 a).1.1.2.2.2.2.2.2.2.2.1 _ (((h s).1 a).2.2.2 _ |>.2 ⟨i, rfl⟩))) [] a).cont
    refine ((isCompact_closedBall _ _).image_of_continuousOn h1).image_of_continuousOn ?_
    refine ContinuousOn.mono (s := closedBall 0 1) ?_ (P913.view_maps (h s) a []).image_subset
    rw [continuousOn_iff_continuous_domRestrict]
    exact (e s).continuous.congr fun w => (P1637.ext_apply (e s) w.2).symm
  refine (ae_map_iff (hE.comp hv).aemeasurable hK.measurableSet).2 ?_
  filter_upwards [ae_iff.2 ((h s).1 ([] ++ a)).1.1.1.2.2.1] with w hw
  exact ⟨_, ⟨w, ball_subset_closedBall hw, rfl⟩, rfl⟩

/-- **The area of the glued sphere is determined by the areas of the cells and their places.** -/
theorem areaSum_eq {q q' : ℝ × (Bool → Z)} (h : ∀ s, P913.SampleGood Φ (q.2 s)) (h' : ∀ s, P913.SampleGood Φ (q'.2 s))
    (hm : ∀ s, ∀ ε > 0, {a | ε ≤ diam (Φ.view (q.2 s) a '' closedBall 0 1)}.Finite) {e e' : Bool → S08.SphereClosureMap}
    (hK : ∀ s a, shown Φ q e s a = shown Φ q' e' s a)
    (hA : ∀ s a, (q.1 * Φ.size (q.2 s) a) ^ 2 * (T.disk (Φ.node (q.2 s) a)).totalArea =
      (q'.1 * Φ.size (q'.2 s) a) ^ 2 * (T.disk (Φ.node (q'.2 s) a)).totalArea) : areaSum Φ q e = areaSum Φ q' e' := by
  refine Pieces.eq fun ε hε => ?_
  have h1 : ∀ s, ∃ δ > 0, ∀ u v : S07.ClosedDisk, dist u v < δ → dist (e s u) (e s v) < ε := fun s => by
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous (e s).continuous) ε hε
    exact ⟨δ, hδ, fun u v huv => h huv⟩
  choose δ hδ h2 using h1
  have h3 : ∀ s, ∃ B, ∀ a : List ℕ, B < a.length → diam (Φ.view (q.2 s) a '' closedBall 0 1) < δ s := fun s => by
    obtain ⟨B, hB⟩ := ((hm s (δ s) (hδ s)).image List.length).bddAbove
    exact ⟨B, fun a ha => by by_contra hn; exact absurd (hB ⟨a, not_lt.1 hn, rfl⟩) (not_le.2 ha)⟩
  choose B hB using h3
  let D := max (B false) (B true) + 1
  have hD : ∀ s, B s < D := fun s => by cases s <;> simp only [D] <;> omega
  refine ⟨Bool × P492.Addr D, _, _, fun i => shown Φ q e i.1 (P913.lst i.2), areaSum_split h e D, areaSum_split h' e' D, fun i => ?_,
    fun i => cellArea_carried h e _ _, fun i => ?_, fun i => ?_⟩
  · rw [cellArea_univ, cellArea_univ, hA]
  · change ∀ᵐ x ∂_, x ∈ shown Φ q e i.1 (P913.lst i.2)
    rw [hK]; exact cellArea_carried h' e' _ _
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩ _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    have hM := P913.view_maps (h i.1) (P913.lst i.2) []
    rw [P1637.ext_apply _ (hM hu), P1637.ext_apply _ (hM hv)]
    refine (h2 _ _ _ ?_).le
    exact (dist_le_diam_of_mem (isBounded_closedBall.subset hM.image_subset) (mem_image_of_mem _ hu) (mem_image_of_mem _ hv)).trans_lt
      (hB _ _ (by rw [P913.lst_length]; exact hD _))

end CriticalFK.P1701
#print axioms CriticalFK.P1701.areaSum_eq
