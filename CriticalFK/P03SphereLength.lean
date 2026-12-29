import CriticalFK.ST2MetricCharts
import CriticalFK.P03Completion
import HigherDimLQGMetric.Metric.Partition
import LQGMetric.Metric.InternalOps

/-! The sphere skeleton uses the usual topology and its own partition convention.
These lemmas identify that convention with the library's length and internal metric. -/
noncomputable section
open Set Filter Topology UniformSpace IGBlueprint
open LQGMetric.MetricGeometry
open scoped ENNReal
namespace CriticalFK.P03

def extendSphereCurve (p : C(unitInterval, ST2.Sphere)) : ℝ → ST2.Sphere :=
  fun t => p (projIcc 0 1 zero_le_one t)

@[simp] theorem extendSphereCurve_coe (p : C(unitInterval, ST2.Sphere))
    (t : unitInterval) : extendSphereCurve p t = p t := by
  simp [extendSphereCurve]

theorem continuous_extendSphereCurve (p : C(unitInterval, ST2.Sphere)) :
    Continuous (extendSphereCurve p) := p.continuous.comp continuous_projIcc

theorem sphere_curveLength_eq_partition (d : ST2.SphereDistance)
    (p : C(unitInterval, ST2.Sphere)) :
    ST2.curveLength d p = HigherDimLQGMetric.curveLengthWith
      (fun x y => ENNReal.ofReal (d (x, y))) (extendSphereCurve p) 0 1 := by
  apply le_antisymm
  · refine iSup_le fun n => iSup_le fun t => iSup_le fun ht =>
      iSup_le fun h0 => iSup_le fun hn => ?_
    let q : HigherDimLQGMetric.IccPartition 0 1 :=
      ⟨n, fun i => t i, (fun i _ j _ hij => ht hij),
        congrArg Subtype.val h0, congrArg Subtype.val hn⟩
    simpa [HigherDimLQGMetric.IccPartition.sum, HigherDimLQGMetric.curveLengthWith, q] using
      (HigherDimLQGMetric.le_partitionSup
        (g := fun s t => ENNReal.ofReal (d (extendSphereCurve p s, extendSphereCurve p t))) q)
  · refine HigherDimLQGMetric.partitionSup_le fun q => ?_
    let t : ℕ → unitInterval := fun i => ⟨q.t (min i q.n), q.mem_Icc (min_le_right _ _)⟩
    have ht : Monotone t := fun i j hij =>
      q.le_t (min_le_min_right _ hij) (min_le_right _ _)
    have h0 : t 0 = 0 := Subtype.ext (by simp [t, q.zero])
    have hn : t q.n = 1 := Subtype.ext (by simp [t, q.last])
    refine le_iSup_of_le q.n <| le_iSup_of_le t <| le_iSup_of_le ht <|
      le_iSup_of_le h0 <| le_iSup_of_le hn ?_
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    have hi' : i < q.n := Finset.mem_range.mp hi
    have he (j : ℕ) (hj : j ≤ q.n) :
        extendSphereCurve p (q.t j) = p (t j) := by
      change p (projIcc 0 1 zero_le_one (q.t j)) = p (t j)
      congr 1
      apply Subtype.ext
      simp [t, min_eq_left hj, projIcc_of_mem zero_le_one (q.mem_Icc hj)]
    exact congrArg₂ (fun x y => ENNReal.ofReal (d (x, y)))
      (he i hi'.le) (he (i + 1) hi')

theorem sphere_internalDistance_eq_internalWith (d : ST2.SphereDistance)
    (A : Set ST2.Sphere) (x y : ST2.Sphere) :
    ST2.internalDistance d A x y =
      HigherDimLQGMetric.internalWith (fun x y => ENNReal.ofReal (d (x, y))) A x y := by
  apply le_antisymm
  · refine HigherDimLQGMetric.le_internalWith fun P hc h0 h1 hA => ?_
    let p : C(unitInterval, ST2.Sphere) :=
      ⟨fun t => P t, continuousOn_iff_continuous_domRestrict.mp hc⟩
    refine (iInf_le_of_le p <| iInf_le_of_le h0 <| iInf_le_of_le h1 <|
      iInf_le_of_le (fun t => hA t.2) le_rfl).trans_eq ?_
    rw [sphere_curveLength_eq_partition]
    apply HigherDimLQGMetric.partitionSup_congr
    intro s t hs hst ht
    have hPs : extendSphereCurve p s = P s := by
      change P (projIcc 0 1 zero_le_one s) = P s
      rw [projIcc_of_mem zero_le_one (show s ∈ Icc (0 : ℝ) 1 from ⟨hs, hst.trans ht⟩)]
    have hPt : extendSphereCurve p t = P t := by
      change P (projIcc 0 1 zero_le_one t) = P t
      rw [projIcc_of_mem zero_le_one (show t ∈ Icc (0 : ℝ) 1 from ⟨hs.trans hst, ht⟩)]
    rw [hPs, hPt]
  · refine le_iInf fun p => le_iInf fun h0 => le_iInf fun h1 => le_iInf fun hA => ?_
    rw [sphere_curveLength_eq_partition]
    apply HigherDimLQGMetric.internalWith_le (continuous_extendSphereCurve p).continuousOn
    · simpa [extendSphereCurve] using h0
    · simpa [extendSphereCurve] using h1
    · exact fun _ _ => hA _

/-- Installing a metric with the prescribed topology preserves every continuous
curve occurring in the skeleton's internal distance. -/
theorem sphere_internalDistance_eq_library (d : ST2.SphereDistance)
    (m : MetricSpace ST2.Sphere)
    (ht : m.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace ST2.Sphere))
    (hm : ∀ x y, m.dist x y = d (x, y)) (A : Set ST2.Sphere) (x y : ST2.Sphere) :
    letI := m.replaceTopology ht.symm
    ST2.internalDistance d A x y = internalEDist A x y := by
  letI m' : MetricSpace ST2.Sphere := m.replaceTopology ht.symm
  rw [sphere_internalDistance_eq_internalWith]
  have he : (fun x y => ENNReal.ofReal (d (x, y))) =
      (m.edist : ST2.Sphere → ST2.Sphere → ℝ≥0∞) := by
    funext x y
    exact (congrArg ENNReal.ofReal (hm x y)).symm.trans (m.edist_dist x y).symm
  rw [he]
  exact HigherDimLQGMetric.internalWith_edist A x y

/-- Equality with the internal distance makes the restricted metric a length metric. -/
theorem subtype_length_of_internal_eq {X : Type*} [MetricSpace X] (A : Set X)
    (h : ∀ x ∈ A, ∀ y ∈ A, internalEDist A x y = edist x y) :
    IsLengthSpace A := by
  intro x y ε hε
  have hlt : internalEDist A (x : X) (y : X) < edist (x : X) y + ENNReal.ofReal ε := by
    rw [h _ x.2 _ y.2]
    exact ENNReal.lt_add_right (edist_ne_top _ _) (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨⟨γ, hγ⟩, hlen⟩ := iInf_lt_iff.mp hlt
  let η : Path x y :=
    { toFun := fun t => ⟨γ t, hγ t⟩
      continuous_toFun := γ.continuous.subtype_mk _
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have hmap : η.map (continuous_subtype_val : Continuous (Subtype.val : A → X)) = γ := by
    ext t
    rfl
  have hlength := pathLength_map_of_edist_eq
    (c := 1) (fun a b : A => by rw [one_mul]; rfl) continuous_subtype_val η
  rw [hmap, one_mul] at hlength
  exact ⟨η, hlength ▸ hlen.le⟩

/-- The completion witness itself supplies density in the usual sphere topology. -/
theorem sphere_completion_dense (d : ST2.SphereDistance)
    (hc : ST2.CompletionAddsMarks d) :
    DenseRange (Subtype.val : ST2.punctured → ST2.Sphere) := by
  obtain ⟨m, ht, hm, he⟩ := hc
  letI : MetricSpace ST2.Sphere := m
  obtain ⟨e, he⟩ := he
  have hec : @Continuous (Completion ST2.punctured) ST2.Sphere
      (Completion.uniformSpace ST2.punctured).toTopologicalSpace
      m.toUniformSpace.toTopologicalSpace e := e.continuous
  rw [ht] at hec
  have hd := e.surjective.denseRange.comp Completion.denseRange_coe hec
  have heq : (e ∘ (fun x : ST2.punctured => (x : Completion ST2.punctured))) =
      Subtype.val := funext he
  rwa [heq] at hd

/-- No value at a mark can be chosen independently of the continuous distance code. -/
theorem sphere_extension_unique (d : ST2.SphereDistance)
    (hc : ST2.CompletionAddsMarks d) (d' : ST2.SphereDistance)
    (h : ∀ x ∈ ST2.punctured, ∀ y ∈ ST2.punctured, d' (x, y) = d (x, y)) : d' = d := by
  have hd := sphere_completion_dense d hc
  apply DFunLike.coe_injective
  apply (hd.prodMap hd).equalizer d'.continuous d.continuous
  funext xy
  exact h _ xy.1.2 _ xy.2.2

/-- Completing a dense length subspace proves length on the entire sphere,
including paths whose endpoints are old marked points. -/
theorem sphere_length_of_completion (d : ST2.SphereDistance)
    (hc : ST2.CompletionAddsMarks d)
    (hl : ∀ x ∈ ST2.punctured, ∀ y ∈ ST2.punctured,
      ST2.internalDistance d ST2.punctured x y = ENNReal.ofReal (d (x, y))) :
    ∀ x y, ST2.internalDistance d univ x y = ENNReal.ofReal (d (x, y)) := by
  have hd := sphere_completion_dense d hc
  obtain ⟨m, ht, hm, he⟩ := hc
  letI m' : MetricSpace ST2.Sphere := m.replaceTopology ht.symm
  have hdist (x y : ST2.Sphere) : m.edist x y = ENNReal.ofReal (d (x, y)) := by
    rw [m.edist_dist]
    exact congrArg ENNReal.ofReal (hm x y)
  have hsub : IsLengthSpace ST2.punctured := by
    apply subtype_length_of_internal_eq
    intro x hx y hy
    rw [← sphere_internalDistance_eq_library d m ht hm, hl x hx y hy]
    exact (hdist x y).symm
  have hlen : IsLengthSpace ST2.Sphere :=
    length_of_dense_isometry _ isometry_subtype_coe hd hsub
  intro x y
  rw [sphere_internalDistance_eq_library d m ht hm,
    internalEDist_univ_of_isLengthSpace hlen]
  exact hdist x y

end CriticalFK.P03
