import CriticalFK.P38ContinuationDefs
import CriticalFK.P38S43WholeAssembly
import CriticalFK.S43StatementsLocal

/-! Transfer from a local periodic-field reader to the exact multiplicity
coupling. This transfer is independent of weak convergence. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal

namespace CriticalFK.P38
open ST3

theorem eventually_real_of_sequences (P : ℝ → Prop)
    (h : ∀ R : ℕ → ℝ, (∀ n, 0 < R n) → Tendsto R atTop atTop →
      ∀ᶠ n in atTop, P (R n)) :
    ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, P R := by
  by_contra hn
  push Not at hn
  choose R hR hbad using fun n : ℕ => hn ((n : ℝ) + 1) (by positivity)
  have hp (n : ℕ) : 0 < R n := (by positivity : (0 : ℝ) < n + 1).trans_le (hR n)
  have ht : Tendsto R atTop atTop := tendsto_atTop_mono hR
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  obtain ⟨n, hn⟩ := (h R hp ht).exists
  exact hbad n hn

theorem roundWindow_eq_ballWin (r : ℝ) :
    roundWindow r = win (Metric.ball (0 : ℂ) r) := by
  ext z
  change z ∈ Metric.ball (0 : ℂ) r ↔ z ∈ points (win (Metric.ball (0 : ℂ) r))
  rw [Lib.N25_2.points_ballWin]

theorem fieldApproximation_coupling (h : S43.U6_1a)
    (F : WPField unsignedPeriod → LoopCollection)
    (hF : Measurable F) (hA : FieldApproximation F)
    (r ε : ℝ) (hr : 0 < r) (hε : 0 < ε) :
    ∃ R₀ > (0 : ℝ), ∀ R ≥ R₀, ∀ νR : ProbabilityMeasure LoopCollection,
      S43.IsNestedCLE4In (S43.disk R) νR →
      ∃ P : ProbabilityMeasure (LoopCollection × LoopCollection),
        (P : Measure (LoopCollection × LoopCollection)).map Prod.fst = νR ∧
        (P : Measure (LoopCollection × LoopCollection)).map Prod.snd = unsignedFieldLaw.map F ∧
        (P : Measure (LoopCollection × LoopCollection))
          {p | ∃ a : NonconstantLoop, a.val.trace ⊆ S43.disk r ∧
            p.1.multiplicity a ≠ p.2.multiplicity a} ≤ ENNReal.ofReal ε := by
  obtain ⟨N, hNr, hN⟩ := hA r (ε / 2) hr (by positivity)
  have hNp : 0 < N := hr.trans hNr
  apply eventually_real_of_sequences
  intro R hR htR
  have hU (n : ℕ) : Greenian (roundWindow (R n)) ∧
      Harmonic (points (roundWindow (R n))) (fun _ => (0 : ℝ)) ∧
      Metric.ball (0 : ℂ) (R n) ⊆ points (roundWindow (R n)) :=
    ⟨⟨⟨0, Metric.mem_ball_self (hR n)⟩,
        LQGMetric.zbAdmissible_of_isBounded (roundWindow_boundedDisk (hR n)).2⟩,
      (fun _ _ => InnerProductSpace.harmonicAt_const 0), Subset.rfl⟩
  have hc := eventually_unsigned_field_coupling 0 N hNp
    (fun n => roundWindow (R n)) (fun _ _ => 0) R hU htR
    ⟨0, by intros; simp⟩ (ε := ε / 2) (by positivity)
  rw [← roundWindow_eq_ballWin] at hc
  filter_upwards [hc, htR.eventually_ge_atTop N] with n hn hRn νR hνR
  obtain ⟨Q, hQ₁, hQ₂, hbad⟩ := hn
  have hNU : roundWindow N ≤ roundWindow (R n) := Metric.ball_subset_ball hRn
  have hb := (hN _ (roundWindow_boundedDisk (hR n)) hNU Q hQ₁ hQ₂).trans
    (add_le_add hbad le_rfl)
  have hsum : ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) = ENNReal.ofReal ε := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [hsum] at hb
  let T := Prod.map (nestingCollectionReader (roundWindow (R n)) 0) F
  have hreader := measurable_nestingCollectionReader_at h.1
    (roundWindow_boundedDisk (hR n)).2 0
  have hT : Measurable T := hreader.prodMap hF
  let P := Q.map T
  have hmap : (P : Measure (LoopCollection × LoopCollection)) =
      (Q : Measure (Fld (roundWindow (R n)) × WPField unsignedPeriod)).map T :=
    ProbabilityMeasure.toMeasure_map Q
  refine ⟨P, ?_, ?_, ?_⟩
  · rw [hmap, Measure.map_map measurable_fst hT]
    change (Q : Measure (Fld (roundWindow (R n)) × WPField unsignedPeriod)).map
      (nestingCollectionReader (roundWindow (R n)) 0 ∘ Prod.fst) = _
    rw [← Measure.map_map hreader measurable_fst, hQ₁]
    exact congrArg (fun μ : ProbabilityMeasure LoopCollection => (μ : Measure LoopCollection))
      (s43_disk_law_unique (s43DiskLaw_spec h (roundWindow_boundedDisk (hR n))) hνR)
  · rw [hmap, Measure.map_map measurable_snd hT]
    change (Q : Measure (Fld (roundWindow (R n)) × WPField unsignedPeriod)).map
      (F ∘ Prod.snd) = _
    rw [← Measure.map_map hF measurable_snd, hQ₂]
    rfl
  · have hd := measurableSet_local_discrepancy (U := S43.disk r)
      (OnePoint.isOpen_image_coe.2 Metric.isOpen_ball)
    rw [hmap, Measure.map_apply hT hd]
    have he : T ⁻¹' {p | ∃ a : NonconstantLoop, a.val.trace ⊆ S43.disk r ∧
        p.1.multiplicity a ≠ p.2.multiplicity a} =
        {p : Fld (roundWindow (R n)) × WPField unsignedPeriod |
          localCollection (S43.disk r) (nestingCollectionReader (roundWindow (R n)) 0 p.1) ≠
            localCollection (S43.disk r) (F p.2)} := by
      ext p
      exact (localCollection_ne_iff _ _ _).symm
    rw [he]
    exact hb

theorem wholePlaneLocalCoupling_of_approximation (h : S43.U6_1a)
    (F : WPField unsignedPeriod → LoopCollection)
    (hF : Measurable F) (hA : FieldApproximation F)
    (hν : S43.IsWholePlaneNestedCLE4 (unsignedFieldLaw.map F)) :
    S43.WholePlaneLocalCoupling := by
  intro ν hν' r ε hr hε
  rw [s43_wholePlane_law_unique hν' hν]
  exact fieldApproximation_coupling h F hF hA r ε hr hε

#print axioms fieldApproximation_coupling
#print axioms wholePlaneLocalCoupling_of_approximation

end CriticalFK.P38
