import CriticalFK.P38LocalCouplingLimit
import CriticalFK.P38LocalJointGeometry
import CriticalFK.P38OpenLoopEvents

/-! Exact local coupling transfers simplicity and nonemptiness. Plane support
is the separate geometric input needed to exhaust all loop occurrences. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open ST3

theorem simpleDisjoint_of_local {Γ : LoopCollection} (hp : PlaneSupported Γ)
    (hs : ∀ n : ℕ, (localCollection (S43.disk ((n : ℝ) + 1)) Γ).IsSimpleDisjoint) :
    Γ.IsSimpleDisjoint := by
  have hb (i : Occurrence Γ) : ∃ R : ℝ, (occurrenceLoop i).trace ⊆ S43.disk R :=
    loop_trace_bounded_in_plane (hp i.val.1 (Nat.ne_zero_of_lt i.property))
  refine ⟨?_, ?_⟩
  · intro i
    obtain ⟨R, hR⟩ := hb i
    obtain ⟨n, hn⟩ := exists_nat_ge R
    have hi : (occurrenceLoop i).trace ⊆ S43.disk ((n : ℝ) + 1) :=
      hR.trans (disk_mono (by linarith))
    exact (hs n).1 (filterOccurrenceEquiv {a | a.trace ⊆ S43.disk ((n : ℝ) + 1)} Γ ⟨i, hi⟩)
  · intro i j hij
    obtain ⟨Ri, hRi⟩ := hb i
    obtain ⟨Rj, hRj⟩ := hb j
    obtain ⟨n, hn⟩ := exists_nat_ge (max Ri Rj)
    have hi : (occurrenceLoop i).trace ⊆ S43.disk ((n : ℝ) + 1) :=
      hRi.trans (disk_mono ((le_max_left _ _).trans (by linarith)))
    have hj : (occurrenceLoop j).trace ⊆ S43.disk ((n : ℝ) + 1) :=
      hRj.trans (disk_mono ((le_max_right _ _).trans (by linarith)))
    let e := filterOccurrenceEquiv {a | a.trace ⊆ S43.disk ((n : ℝ) + 1)} Γ
    exact (hs n).2 (e ⟨i, hi⟩) (e ⟨j, hj⟩)
      (fun he => hij (congrArg Subtype.val (e.injective he)))

theorem wholePlane_local_simpleDisjoint (h : S43.U6_1a)
    (hc : S43.WholePlaneLocalCoupling) {ν : ProbabilityMeasure LoopCollection}
    (hν : S43.IsWholePlaneNestedCLE4 ν) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ Γ ∂(ν : Measure LoopCollection),
      (localCollection (S43.disk r) Γ).IsSimpleDisjoint := by
  let f := localCollection (S43.disk r)
  have hf : Measurable f := measurable_localCollection
    (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)
  have hn : NullMeasurableSet {Γ : LoopCollection | ¬ Γ.IsSimpleDisjoint}
      (ν.map f : Measure LoopCollection) := (null_simpleDisjoint _ inferInstance).compl
  apply ae_of_ae_map hf.aemeasurable
  rw [ae_iff]
  apply le_antisymm ?_ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  obtain ⟨R, hR, hcouple⟩ := hc ν hν r (ε : ℝ) hr (by exact_mod_cast hε)
  have hU := roundWindow_boundedDisk hR
  let μ := s43DiskLaw h (roundWindow R) hU
  obtain ⟨P, h₁, h₂, hb⟩ := hcouple R le_rfl μ (s43DiskLaw_spec h hU)
  have he : (P : Measure (LoopCollection × LoopCollection)).map (f ∘ Prod.snd) =
      (ν.map f : Measure LoopCollection) := by
    rw [← Measure.map_map hf measurable_snd, h₂]
    rfl
  have hs : ∀ᵐ p ∂(P : Measure (LoopCollection × LoopCollection)),
      (f p.1).IsSimpleDisjoint := by
    have hs₀ := s43DiskLaw_simpleDisjoint h hU
    rw [← h₁] at hs₀
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable hs₀] with p hp
    exact filterCollection_simpleDisjoint hp _
  have hbound : (ν.map f : Measure LoopCollection) {Γ | ¬ Γ.IsSimpleDisjoint} ≤
      ENNReal.ofReal (ε : ℝ) := by
    rw [← he, Measure.map_apply₀ (hf.comp measurable_snd).aemeasurable (by rwa [he])]
    apply le_trans (measure_mono_ae ?_) hb
    filter_upwards [hs] with p hp hbad
    apply (localCollection_ne_iff _ _ _).1
    intro heq
    change ¬ (localCollection (S43.disk r) p.2).IsSimpleDisjoint at hbad
    rw [← heq] at hbad
    exact hbad hp
  simpa using hbound

theorem wholePlane_simpleDisjoint_of_local (h : S43.U6_1a)
    (hc : S43.WholePlaneLocalCoupling) {ν : ProbabilityMeasure LoopCollection}
    (hν : S43.IsWholePlaneNestedCLE4 ν)
    (hp : ∀ᵐ Γ ∂(ν : Measure LoopCollection), PlaneSupported Γ) :
    ∀ᵐ Γ ∂(ν : Measure LoopCollection), Γ.IsSimpleDisjoint := by
  have hs := ae_all_iff.2 (fun n : ℕ =>
    wholePlane_local_simpleDisjoint h hc hν (r := (n : ℝ) + 1) (by positivity))
  filter_upwards [hp, hs] with Γ hΓ hsΓ
  exact simpleDisjoint_of_local hΓ hsΓ

theorem wholePlane_nonempty_of_local (h : S43.U6_1a)
    (hs : UniformAnnularSeparation) (hc : S43.WholePlaneLocalCoupling)
    {ν : ProbabilityMeasure LoopCollection} (hν : S43.IsWholePlaneNestedCLE4 ν) :
    ∀ᵐ Γ ∂(ν : Measure LoopCollection), Nonempty (Occurrence Γ) := by
  rw [ae_iff]
  simp only [occurrence_nonempty_iff, not_not]
  apply le_antisymm ?_ bot_le
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hε' : 0 < (ε : ℝ) / 2 := by exact div_pos (by exact_mod_cast hε) two_pos
  obtain ⟨N, hN, Rsep, hRsep, hsep⟩ := hs 1 ((ε : ℝ) / 2) zero_lt_one hε'
  obtain ⟨Rc, hRc, hcouple⟩ := hc ν hν (N + 1) ((ε : ℝ) / 2) (by linarith) hε'
  let R := max Rsep Rc
  have hR : 0 < R := hRc.trans_le (le_max_right _ _)
  have hU := roundWindow_boundedDisk hR
  let μ := s43DiskLaw h (roundWindow R) hU
  obtain ⟨P, h₁, h₂, hb⟩ := hcouple R (le_max_right _ _) μ (s43DiskLaw_spec h hU)
  let f := localCollection (S43.disk (N + 1))
  have hf : Measurable f := measurable_localCollection
    (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)
  have he := coupling_event_le (P : Measure (LoopCollection × LoopCollection))
    h₁ h₂ hf hf (measurableSet_singleton emptyCollection)
  have hd : (μ : Measure LoopCollection) (f ⁻¹' {emptyCollection}) ≤
      ENNReal.ofReal ((ε : ℝ) / 2) := by
    change (gffLaw (roundWindow R) (fun _ => 0)).map
      (nestingCollectionReader (roundWindow R) 0) _ ≤ _
    rw [Measure.map_apply (measurable_nestingCollectionReader_at h.1 hU.2 0)
      ((measurableSet_singleton emptyCollection).preimage hf)]
    exact (local_reader_empty_le h hU (r := 1) (N := N) (by linarith)).trans
      (hsep _ hU (Metric.ball_subset_ball (le_max_left _ _)))
  have hb' : (P : Measure (LoopCollection × LoopCollection))
      {p | f p.1 ≠ f p.2} ≤ ENNReal.ofReal ((ε : ℝ) / 2) := by
    simpa only [f, localCollection_ne_iff] using hb
  have hsub : {Γ : LoopCollection | Γ = emptyCollection} ⊆ f ⁻¹' {emptyCollection} := by
    rintro Γ rfl
    exact filterCollection_empty _
  have hh := (measure_mono hsub).trans (he.trans (add_le_add hd hb'))
  rw [← ENNReal.ofReal_add hε'.le hε'.le] at hh
  simpa using hh

#print axioms wholePlane_simpleDisjoint_of_local
#print axioms wholePlane_nonempty_of_local

end CriticalFK.P38
