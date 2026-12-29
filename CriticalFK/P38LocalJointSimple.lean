import CriticalFK.P38LocalJointCoupling

/-! Exact approximation transfers simplicity and disjointness. The geometric
event is used with its completed measurability, without asserting it is Borel. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open ST3

theorem localJoint_ae_simpleDisjoint (h : S43.U6_1a)
    {K : ℕ → LocalJointLaw} (hK : LocalJointSystem K) (n : ℕ) :
    ∀ᵐ p ∂(K n : Measure (WPField unsignedPeriod × LoopCollection)),
      p.2.IsSimpleDisjoint := by
  let ν := (K n).map Prod.snd
  have hn : NullMeasurableSet {Γ : LoopCollection | ¬ Γ.IsSimpleDisjoint}
      (ν : Measure LoopCollection) := (null_simpleDisjoint _ inferInstance).compl
  apply ae_of_ae_map measurable_snd.aemeasurable
  change ∀ᵐ Γ ∂(ν : Measure LoopCollection), Γ.IsSimpleDisjoint
  rw [ae_iff]
  apply le_antisymm ?_ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨j, Q, h₁, h₂, hb⟩ :=
    (eventually_localJoint_coupling h hK n (ε := (ε : ℝ))
      (by exact_mod_cast hε)).exists
  have he : (Q : Measure (Fld (roundWindow ((j : ℝ) + 1)) ×
      (WPField unsignedPeriod × LoopCollection))).map (Prod.snd ∘ Prod.snd) =
      (ν : Measure LoopCollection) := by
    rw [← Measure.map_map measurable_snd measurable_snd, h₂]
    rfl
  have hs : ∀ᵐ p ∂(Q : Measure (Fld (roundWindow ((j : ℝ) + 1)) ×
      (WPField unsignedPeriod × LoopCollection))),
      (localCollection (S43.disk ((n : ℝ) + 1))
        (nestingCollectionReader (roundWindow ((j : ℝ) + 1)) 0 p.1)).IsSimpleDisjoint := by
    have hs₀ : ∀ᵐ k ∂gffLaw (roundWindow ((j : ℝ) + 1)) (fun _ => 0),
        (localCollection (S43.disk ((n : ℝ) + 1))
          (nestingCollectionReader (roundWindow ((j : ℝ) + 1)) 0 k)).IsSimpleDisjoint := by
      filter_upwards [s43_ae_nestingCollectionReader h
        (roundWindow_boundedDisk (by positivity)) 0] with k hk
      exact filterCollection_simpleDisjoint hk.2 _
    rw [← h₁] at hs₀
    exact ae_of_ae_map measurable_fst.aemeasurable hs₀
  have hb' : (ν : Measure LoopCollection) {Γ | ¬ Γ.IsSimpleDisjoint} ≤
      ENNReal.ofReal (ε : ℝ) := by
    rw [← he, Measure.map_apply₀ (measurable_snd.comp measurable_snd).aemeasurable
      (by rwa [he])]
    apply le_trans (measure_mono_ae ?_) hb
    filter_upwards [hs] with p hp hbad heq
    change ¬ p.2.2.IsSimpleDisjoint at hbad
    rw [← heq] at hbad
    exact hbad hp
  simpa using hb'

#print axioms localJoint_ae_simpleDisjoint

end CriticalFK.P38
