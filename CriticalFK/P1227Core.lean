import CriticalFK.P1227Spread

/-! P1227: the record of the root (path, source number, board) is independent of the worlds of its children, and these are independent worlds. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1227
open S48 P908 P909 P652

variable {Ω : Type} [MeasurableSpace Ω] (T : TreeSpace Ω) (f : (LoopDisk × ℝ) → unitInterval → Ω) (w : Option (ℝ × ℝ))

variable {T} in
theorem tell_law (hT : IsDiskTree T) {μ : Measure S07.CornerPath} [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ v ∂μ, Fine v ∧ Board (kid w v) (startRim w).lo (startRim w).hi (S07.sidePath v .left 0)) :
    ∃ ν : Measure LimitRich, IsProbabilityMeasure ν ∧
      MeasurePreserving (tell' T w) (((μ.prod (many ℕ T.law)).prod (I01.seedLaw.prod listLaw)).prod restLaw) (ν.prod (many ℕ worldLaw)) := by
  have := hT.1
  have := P660.unit_prob hT
  have hS := spread_law w hT (hμ.mono fun v h => h.2.wins)
  have mT := measurable_tell' w hT
  have pF : IsProbabilityMeasure (fibLaw T) := by unfold fibLaw; infer_instance
  have mR := measurable_record w
  have hs : ∀ᵐ φ ∂fibLaw T, ∀ n, φ.1.2.2.1 n ∈ Ioo (0 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
      (Measure.quasiMeasurePreserving_fst.ae inside_all)))
  have ha : ∀ᵐ a ∂μ.prod (I01.seedLaw.prod listLaw), (Fine a.1 ∧ Board (kid w a.1) (startRim w).lo (startRim w).hi (S07.sidePath a.1 .left 0)) ∧ Dense' a.2.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hμ).and (Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae dense_ae))
  refine ⟨(μ.prod (I01.seedLaw.prod listLaw)).map (record w), (Measure.isProbabilityMeasure_map_iff mR.aemeasurable).2 inferInstance, of_comp hS mT ?_⟩
  have h1 : MeasurePreserving (fun p : (S07.CornerPath × (ℝ × (ℕ → ℝ))) × Fib Ω => (record w p.1, (tell' T w (spread w (p.1, p.2))).2))
      ((μ.prod (I01.seedLaw.prod listLaw)).prod (fibLaw T)) (((μ.prod (I01.seedLaw.prod listLaw)).map (record w)).prod (many ℕ worldLaw)) := by
    refine (mR.measurePreserving _).skew_product (g := fun a φ => (tell' T w (spread w (a, φ))).2) (mT.comp hS.measurable).snd ?_
    filter_upwards [ha] with a h2
    have h3 := fibre_core T hT (slot_inj h2.1.2 h2.2) (rank_inj h2.1.1) fun i => kid_valid h2.1.2 i
    rw [← h3.map_eq]
    refine Measure.map_congr ?_
    filter_upwards [hs] with φ h4
    rw [tell_spread w h2.1.2 h2.2 h4]
  refine preserving_congr h1 (mT.comp hS.measurable) ?_
  have h5 : ∀ᵐ p ∂(μ.prod (I01.seedLaw.prod listLaw)).prod (fibLaw T), ((Fine p.1.1 ∧ Board (kid w p.1.1) (startRim w).lo (startRim w).hi
      (S07.sidePath p.1.1 .left 0)) ∧ Dense' p.1.2.2) ∧ ∀ n, p.2.1.2.2.1 n ∈ Ioo (0 : ℝ) 1 :=
    (Measure.quasiMeasurePreserving_fst.ae ha).and (Measure.quasiMeasurePreserving_snd.ae hs)
  filter_upwards [h5] with p h6
  refine Prod.ext ?_ rfl
  change _ = (tell' T w (spread w (p.1, p.2))).1
  rw [tell_spread w h6.1.1.2 h6.1.2 h6.2]

end CriticalFK.P1227
#print axioms CriticalFK.P1227.tell_law
