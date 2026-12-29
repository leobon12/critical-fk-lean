import IGBlueprint.Lib.N29_16FinSelect
import IGBlueprint.Lib.N27_3_CutRead

/-! Borel endpoints of a proper open excursion of a continuous path.
The interval is selected by a rational point in its interior. -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open IGBlueprint
open scoped Classical
namespace CriticalFK.P204

attribute [local instance] Lib.CurveBorel.sphMetric Lib.CurveBorel.sph_secondCountable
  Lib.PathMeasurable.sph_borel

theorem measurable_option_some {X : Type} [MeasurableSpace X] :
    Measurable (some : X → Option X) := by
  refine measurable_generateFrom ?_
  rintro _ (rfl | ⟨A, hA, rfl⟩)
  · convert MeasurableSet.empty
    ext x
    simp
  · rwa [preimage_image_eq _ (Option.some_injective _)]

theorem mapsTo_Ioo_iff_rational {g : ℝ → Sph} {U : Set Sph} {s t : ℝ} :
    MapsTo g (Ioo s t) U ↔
      ∀ r v : ℚ, s < r → (v : ℝ) < t → MapsTo g (Icc (r : ℝ) v) U := by
  constructor
  · intro h r v hr hv u hu
    exact h ⟨hr.trans_le hu.1, hu.2.trans_lt hv⟩
  · intro h u hu
    obtain ⟨r, hr, hru⟩ := exists_rat_btwn hu.1
    obtain ⟨v, huv, hv⟩ := exists_rat_btwn hu.2
    exact h r v hr hv ⟨hru.le, huv.le⟩

theorem measurableSet_mapsTo_Ioo {U : Set Sph} (hU : IsOpen U) :
    MeasurableSet {x : C(ℝ, Sph) × (ℝ × ℝ) | MapsTo x.1 (Ioo x.2.1 x.2.2) U} := by
  have heq : {x : C(ℝ, Sph) × (ℝ × ℝ) | MapsTo x.1 (Ioo x.2.1 x.2.2) U} =
      ⋂ r : ℚ, ⋂ v : ℚ, ({x | ¬ x.2.1 < (r : ℝ)} ∪
        {x | ¬ (v : ℝ) < x.2.2} ∪ {x | MapsTo x.1 (Icc (r : ℝ) v) U}) := by
    ext x
    simp only [mem_iInter, mem_union, mem_ofPred_eq, mapsTo_Ioo_iff_rational]
    constructor
    · intro h r v
      by_cases hr : x.2.1 < (r : ℝ)
      · by_cases hv : (v : ℝ) < x.2.2
        · exact Or.inr (h r v hr hv)
        · exact Or.inl (Or.inr hv)
      · exact Or.inl (Or.inl hr)
    · intro h r v hr hv
      exact (h r v).resolve_left (by simp [hr, hv])
  rw [heq]
  refine MeasurableSet.iInter fun r => MeasurableSet.iInter fun v => ?_
  exact ((measurableSet_lt measurable_snd.fst measurable_const).compl.union
    (measurableSet_lt measurable_const measurable_snd.snd).compl).union
    ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc hU).measurableSet.preimage measurable_fst)

def ExcursionInterval (U : Set Sph) (q : ℝ) (g : C(ℝ, Sph)) (v : ℝ × ℝ) : Prop :=
  v.1 < q ∧ q < v.2 ∧ v.2 - v.1 < 2 * Real.pi ∧
    g v.1 ∉ U ∧ g v.2 ∉ U ∧ MapsTo g (Ioo v.1 v.2) U

theorem measurableSet_excursionInterval {U : Set Sph} (hU : IsOpen U) (q : ℝ) :
    MeasurableSet {x : C(ℝ, Sph) × (ℝ × ℝ) | ExcursionInterval U q x.1 x.2} := by
  have h0 : Measurable fun x : C(ℝ, Sph) × (ℝ × ℝ) => x.1 x.2.1 :=
    continuous_eval.measurable.comp (measurable_fst.prodMk measurable_snd.fst)
  have h1 : Measurable fun x : C(ℝ, Sph) × (ℝ × ℝ) => x.1 x.2.2 :=
    continuous_eval.measurable.comp (measurable_fst.prodMk measurable_snd.snd)
  exact (measurableSet_lt measurable_snd.fst measurable_const).inter
    ((measurableSet_lt measurable_const measurable_snd.snd).inter
    ((measurableSet_lt (measurable_snd.snd.sub measurable_snd.fst) measurable_const).inter
    ((h0 hU.measurableSet).compl.inter
    ((h1 hU.measurableSet).compl.inter (measurableSet_mapsTo_Ioo hU)))))

theorem excursionInterval_unique {U : Set Sph} {q : ℝ} {g : C(ℝ, Sph)}
    {v w : ℝ × ℝ} (hv : ExcursionInterval U q g v) (hw : ExcursionInterval U q g w) :
    v = w := by
  apply Prod.ext
  · apply le_antisymm
    · by_contra h
      exact hv.2.2.2.1 (hw.2.2.2.2.2 ⟨lt_of_not_ge h, hv.1.trans hw.2.1⟩)
    · by_contra h
      exact hw.2.2.2.1 (hv.2.2.2.2.2 ⟨lt_of_not_ge h, hw.1.trans hv.2.1⟩)
  · apply le_antisymm
    · by_contra h
      exact hw.2.2.2.2.1 (hv.2.2.2.2.2 ⟨hv.1.trans hw.2.1, lt_of_not_ge h⟩)
    · by_contra h
      exact hv.2.2.2.2.1 (hw.2.2.2.2.2 ⟨hw.1.trans hv.2.1, lt_of_not_ge h⟩)

/-- The empty option records exactly that no proper excursion straddles
the chosen parameter, including paths which never leave the window. -/
theorem exists_excursionInterval_readout {U : Set Sph} (hU : IsOpen U) (q : ℝ) :
    ∃ E : C(ℝ, Sph) → Option (ℝ × ℝ), Measurable E ∧
      ∀ g v, E g = some v ↔ ExcursionInterval U q g v := by
  let R := {x : C(ℝ, Sph) × (ℝ × ℝ) | ExcursionInterval U q x.1 x.2}
  have hR : MeasurableSet R := measurableSet_excursionInterval hU q
  obtain ⟨F, hF, hspec⟩ := Lib.N29_16Fin.exists_borel_of_unique hR.analyticSet
    (hR.analyticSet.image_of_continuous continuous_fst)
    (fun g hg => by obtain ⟨⟨g', v⟩, hv, rfl⟩ := hg; exact ⟨v, hv⟩)
    (fun g _ v w hv hw => excursionInterval_unique hv hw)
  let E := fun g => if ExcursionInterval U q g (F g) then some (F g) else none
  have hE : Measurable E := Measurable.ite (hR.preimage (measurable_id.prodMk hF))
    (measurable_option_some.comp hF) measurable_const
  refine ⟨E, hE, ?_⟩
  intro g v
  constructor
  · intro he
    by_cases hg : ExcursionInterval U q g (F g)
    · have he' : F g = v := by simpa [E, hg] using he
      exact he' ▸ hg
    · simp [E, hg] at he
  · intro hv
    have hg : ExcursionInterval U q g (F g) := hspec g ⟨(g, v), hv, rfl⟩
    have he : F g = v := excursionInterval_unique hg hv
    change (if ExcursionInterval U q g (F g) then some (F g) else none) = some v
    rw [if_pos hg, he]

end CriticalFK.P204
