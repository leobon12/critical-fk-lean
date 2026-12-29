import CriticalFK.P495SeamedArea
import CriticalFK.P191MarkedBundle
import CriticalFK.P49TripleLaw

/-! P495: replacing the three area marks, preserving all unmarked geometry. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal Classical
namespace CriticalFK.P495
open S48 S09 S08 ST3

def remark (x : FiniteMarked) (p : ST1.MarkTriple (ST1.representative x.1.2.1).1.val) :
    FiniteMarked := ⟨⟨x.1.1, x.1.2.1, p⟩, x.2⟩

theorem remark_measurable (x : FiniteMarked) : Measurable (remark x) :=
  P191.symm_measurable.comp ((P191.measurable_sigma_in x.1.1).comp
    ((P191.measurable_sigma_in x.1.2.1).comp (measurable_id.prodMk measurable_const)))

theorem Seamed.remark {ε : ℝ} {x : FiniteMarked} {r : CutRecord}
    {G₀ G₁ : Source x.1 ≃ₜ Sphere} {η₀ η₁}
    (h : Seamed ε x r G₀ G₁ η₀ η₁)
    (p : ST1.MarkTriple (ST1.representative x.1.2.1).1.val) :
    Seamed ε (remark x p) r G₀ G₁ η₀ η₁ := by
  rcases h with ⟨h₀, h₁, hr₀, hr₁, hb₀, hb₁, hs, hs₀, hs₁⟩
  exact ⟨h₀, h₁, hr₀, hr₁, hb₀, hb₁, hs,
    ⟨hs₀.flags, hs₀.area, hs₀.loops⟩, ⟨hs₁.flags, hs₁.area, hs₁.loops⟩⟩

theorem markMeasure_product {n : ℕ+} (σ : ST1.Rotation n) :
    (ST1.markMeasure σ).map Subtype.val = ST1.markProduct σ := by
  exact (map_comap_subtype_coe (P191.markTriple_measurableSet σ)
    (ST1.markProduct σ)).trans
      (Measure.restrict_eq_self_of_ae_mem (P191.markProduct_distinct σ))

theorem Seamed.triple_area_coupling {ε : ℝ} (hε : 0 < ε) {x : FiniteMarked}
    {r : CutRecord} (hr : RecordGood r) {G₀ G₁ : Source x.1 ≃ₜ Sphere} {η₀ η₁}
    (h : Seamed ε x r G₀ G₁ η₀ η₁) :
    ∃ Q : Measure (ST1.MarkTriple (ST1.representative x.1.2.1).1.val × (Fin 3 → Sphere)),
      IsProbabilityMeasure Q ∧
      Q.map Prod.fst = ST1.markMeasure (ST1.representative x.1.2.1).1.val ∧
      Q.map Prod.snd = ST2.threeAreaMarks (r.1.1.2 : Measure Sphere) ∧
      Q {p | ∃ i, ¬ pointNear (10 * ε) r G₀ G₁ (p.1.val i, p.2 i)} ≤
        ENNReal.ofReal (36 * ε) := by
  obtain ⟨R, hR, hr₀, hr₁, hbad⟩ := h.area_coupling hε hr
  have hB := (pointNear_measurable (10 * ε) r
    G₀.continuous.measurable G₁.continuous.measurable).compl
  obtain ⟨T, hT, ht₀, ht₁, htbad⟩ := triple_coupling hr₀ hr₁ hB hbad
  have hprod := markMeasure_product (ST1.representative x.1.2.1).1.val
  obtain ⟨Q, hQ, hq₀, hq₁, hq⟩ :=
    lift_observation_coupling measurable_subtype_coe (ht₀.trans hprod.symm) ht₁
  refine ⟨Q, hQ, hq₀, ?_, ?_⟩
  · rw [P49.threeAreaMarks_eq_pi]
    exact hq₁
  have hM : MeasurableSet
      {p : (Fin 3 → Source x.1) × (Fin 3 → Sphere) |
        ∃ i, ¬ pointNear (10 * ε) r G₀ G₁ (p.1 i, p.2 i)} := by
    simp only [ofPred_exists]
    refine MeasurableSet.iUnion fun i => ?_
    exact hB.preimage
      (((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd))
  have hqbad := congrArg (fun m : Measure ((Fin 3 → Source x.1) × (Fin 3 → Sphere)) =>
    m {p | ∃ i, ¬ pointNear (10 * ε) r G₀ G₁ (p.1 i, p.2 i)}) hq
  rw [Measure.map_apply (measurable_subtype_coe.prodMap measurable_id) hM] at hqbad
  change Q {p | ∃ i, ¬ pointNear (10 * ε) r G₀ G₁ (p.1.val i, p.2 i)} = T _ at hqbad
  rw [hqbad]
  have he : (3 : ℝ≥0∞) * ENNReal.ofReal (12 * ε) = ENNReal.ofReal (36 * ε) := by
    rw [show (3 : ℝ≥0∞) = ENNReal.ofReal (3 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
    congr 1
    ring
  rw [← he]
  exact htbad

#print axioms Seamed.triple_area_coupling
#print axioms Seamed.remark
end CriticalFK.P495
