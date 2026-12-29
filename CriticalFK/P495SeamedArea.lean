import CriticalFK.P495MarkCoupling

/-! P495: a point coupling simultaneously close on both closed sides. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

def recordClosedSide (r : CutRecord) (side : Bool) : Set Sphere :=
  closure (sideDomain r.1.2.2.1 (recordSide r side))

theorem recordClosedSide_cover {r : CutRecord} (hr : RecordGood r) :
    recordClosedSide r false ∪ recordClosedSide r true = univ := by
  have h₀ := sideDomain_closed_false hr.central_simple hr.central_planar
  have h₁ := sideDomain_closed_true hr.central_simple hr.central_planar
  cases hb : r.1.2.2.2 <;>
    simp only [recordClosedSide, recordSide, hb, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true, h₀, h₁] <;>
    ext z <;> simp only [mem_union, mem_compl_iff, mem_univ, iff_true] <;> tauto

theorem recordClosedSide_inter {r : CutRecord} (hr : RecordGood r) :
    recordClosedSide r false ∩ recordClosedSide r true = r.1.2.2.1.trace := by
  have h₀ := sideDomain_closed_false hr.central_simple hr.central_planar
  have h₁ := sideDomain_closed_true hr.central_simple hr.central_planar
  have hd : Disjoint (loopInterior r.1.2.2.1) r.1.2.2.1.trace :=
    sideDomain_disjoint_trace hr.central_simple hr.central_planar false
  have hz (z : Sphere) : z ∈ r.1.2.2.1.trace → z ∉ loopInterior r.1.2.2.1 :=
    fun h h' => hd.le_bot ⟨h', h⟩
  cases hb : r.1.2.2.2 <;>
    simp only [recordClosedSide, recordSide, hb, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true, h₀, h₁] <;>
    ext z <;> simp only [mem_inter_iff, mem_union, mem_compl_iff] <;>
    have := hz z <;> tauto

theorem Seamed.closed_same {ε : ℝ} {x : FiniteMarked} {r : CutRecord}
    (hr : RecordGood r) {G₀ G₁ : Source x.1 ≃ₜ Sphere} {η₀ η₁}
    (h : Seamed ε x r G₀ G₁ η₀ η₁) (side : Bool) (z : Source x.1) :
    G₀ z ∈ recordClosedSide r side ↔ G₁ z ∈ recordClosedSide r side := by
  have hI := h.interior z
  have hT := same_preimages G₀ G₁ h.rim₀ h.rim₁ z
  have h₀ := sideDomain_closed_false hr.central_simple hr.central_planar
  have h₁ := sideDomain_closed_true hr.central_simple hr.central_planar
  cases side <;> cases hb : r.1.2.2.2 <;>
    simp only [recordClosedSide, recordSide, hb, Bool.false_eq_true, ↓reduceIte,
      Bool.not_false, Bool.not_true, h₀, h₁, mem_union, mem_compl_iff] <;> tauto

def pointNear (ε : ℝ) (r : CutRecord) {X : Type*} (f g : X → Sphere) (z : X × Sphere) : Prop :=
  (f z.1 ∈ recordClosedSide r false → dist (f z.1) z.2 < ε) ∧
    (g z.1 ∈ recordClosedSide r true → dist (g z.1) z.2 < ε)

theorem pointNear_measurable {X : Type*} [MeasurableSpace X]
    (ε : ℝ) (r : CutRecord) {f g : X → Sphere} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {z | pointNear ε r f g z} := by
  have h₀ : MeasurableSet {z : X × Sphere | f z.1 ∈ recordClosedSide r false} :=
    (hf.comp measurable_fst) isClosed_closure.measurableSet
  have h₁ : MeasurableSet {z : X × Sphere | g z.1 ∈ recordClosedSide r true} :=
    (hg.comp measurable_fst) isClosed_closure.measurableSet
  simp only [pointNear, imp_iff_not_or, setOf_and, setOf_or]
  exact (h₀.compl.union (measurableSet_lt ((hf.comp measurable_fst).dist measurable_snd)
    measurable_const)).inter (h₁.compl.union
      (measurableSet_lt ((hg.comp measurable_fst).dist measurable_snd) measurable_const))

theorem Seamed.area_coupling {ε : ℝ} (hε : 0 < ε) {x : FiniteMarked} {r : CutRecord}
    (hr : RecordGood r) {G₀ G₁ : Source x.1 ≃ₜ Sphere} {η₀ η₁}
    (h : Seamed ε x r G₀ G₁ η₀ η₁) :
    ∃ Q : Measure (Source x.1 × Sphere), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = ST1.area (ST1.representative x.1.2.1).1.val ∧
      Q.map Prod.snd = r.1.1.2 ∧
      Q {p | ¬ pointNear (10 * ε) r G₀ G₁ p} ≤ ENNReal.ofReal (12 * ε) := by
  let f : Source x.1 → Sphere := splitMap (recordClosedSide r false) G₀ G₁
  let μ := ST1.area (ST1.representative x.1.2.1).1.val
  let ν : Measure Sphere := r.1.1.2
  have hf : Measurable f :=
    splitMap_measurable isClosed_closure.measurableSet G₀.continuous.measurable G₁.continuous.measurable
  have : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hb : ∀ A, IsClosed A → μ.map f A ≤
      ν (Metric.thickening (2 * ε) A) + ENNReal.ofReal (2 * ε) :=
    splitMap_area isClosed_closure.measurableSet isClosed_closure.measurableSet
      (recordClosedSide_cover hr) (by
        change ν (recordClosedSide r false ∩ recordClosedSide r true) = 0
        rw [recordClosedSide_inter hr]
        exact hr.central_null)
      G₀.continuous.measurable G₁.continuous.measurable (h.closed_same hr false) hε.le
      h.side₀.area h.side₁.area
  have hlp : levyProkhorovEDist (μ.map f) ν < ENNReal.ofReal (3 * ε) :=
    (levyProkhorov_le_of_closed (by positivity) hb).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith))
  obtain ⟨Q, hQ, hQ₀, hQ₁, hbad⟩ := couple_observation μ ν hf (by positivity : 0 < 3 * ε) hlp
  refine ⟨Q, hQ, hQ₀, hQ₁, ?_⟩
  have hsub : {p | ¬ pointNear (10 * ε) r G₀ G₁ p} ⊆
      {p | 3 * (3 * ε) ≤ dist (f p.1) p.2} := by
    intro p hp
    change 3 * (3 * ε) ≤ dist (f p.1) p.2
    by_contra hh
    have hh' : dist (f p.1) p.2 < 9 * ε := by
      have := lt_of_not_ge hh
      linarith
    have hs := splitMap_near (h.closed_same hr true) hε (by positivity : 0 ≤ 9 * ε)
      (fun z hz₀ hz₁ => h.seam z (by
        have hz : G₀ z ∈ r.1.2.2.1.trace := by
          rw [← recordClosedSide_inter hr]
          exact ⟨hz₀, hz₁⟩
        rw [← h.rim₀] at hz
        exact G₀.injective.mem_set_image.1 hz)) hh'
    have he : ε + 9 * ε = 10 * ε := by ring
    rw [he] at hs
    exact hp hs
  exact (measure_mono hsub).trans (by convert hbad using 1 <;> congr 1 <;> ring)

#print axioms Seamed.area_coupling
end CriticalFK.P495
