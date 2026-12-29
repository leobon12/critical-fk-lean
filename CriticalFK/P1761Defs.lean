import CriticalFK.P1432Plan
import CriticalFK.P556Plan
import CriticalFK.P189Borel
import CriticalFK.I01DefsOrdinaryBorel
import CriticalFK.P1602Frame
import CriticalFK.P591Reading
import CriticalFK.P599Family
import IGBlueprint.Lib.N36_3NullAnalytic

/-! P1761: the zero-one law of `P556.Gap1` in the form "two sets of inputs of positive mass contain a pair which shares a disk
around z" (`Meets`). This form passes to every law which is absolutely continuous in the view of the chart `marks`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1761
open I01 S48

/-- The two inputs share a whole disk around z. -/
def Shares (z : ℂ) (v w : SurfaceInput) : Prop := ∃ ρ : ℝ, 0 < ρ ∧ P1432.SharedChild (Metric.closedBall z ρ) ⊤ v w

/-- Any two sets of inputs of positive mass contain a pair which shares a disk around z. -/
def Meets (Λ : Measure SurfaceInput) (z : ℂ) : Prop :=
  ∀ B C : Set SurfaceInput, MeasurableSet B → MeasurableSet C → Λ B ≠ 0 → Λ C ≠ 0 → ∃ v ∈ B, ∃ w ∈ C, Shares z v w

/-- The conclusion of `P556.GermZeroOne` for one law and one point. -/
def ZeroOneAt (Λ : Measure SurfaceInput) (z : ℂ) : Prop :=
  ∀ A S : Set SurfaceInput, MeasurableSet A → (∀ᵐ v ∂Λ, v ∈ S) →
    (∀ v ∈ S, ∀ w ∈ S, ∀ ρ : ℝ, 0 < ρ → P1432.SharedChild (Metric.closedBall z ρ) ⊤ v w → (v ∈ A ↔ w ∈ A)) →
    Λ A = 0 ∨ Λ Aᶜ = 0

theorem zeroOne_of_meets {Λ : Measure SurfaceInput} {z : ℂ} (h : Meets Λ z) : ZeroOneAt Λ z := by
  intro A S hA hS hinv
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 hS)
  have hfull (B : Set SurfaceInput) : Λ (B \ N) = Λ B := measure_sdiff_null h0
  by_contra hc
  rw [not_or] at hc
  obtain ⟨v, hv, w, hw, ρ, hρ, hs⟩ := h (A \ N) (Aᶜ \ N) (hA.diff hNm) (hA.compl.diff hNm)
    (by rw [hfull]; exact hc.1) (by rw [hfull]; exact hc.2)
  have mem {u} (hu : u ∉ N) : u ∈ S := by
    by_contra h; exact hu (hN h)
  exact hw.1 ((hinv v (mem hv.2) w (mem hw.2) ρ hρ hs).1 hv.1)

/-! A shared disk is seen in the view of the chart `marks`. -/

theorem closed_of_places {C D : Set ST1.Sphere} (hD : IsClosed D)
    (h : ∀ i, (C ∩ ballUnion i).Nonempty ↔ (D ∩ ballUnion i).Nonempty) : C ⊆ D := by
  intro z hz
  by_contra hd
  obtain ⟨i, h1, h2⟩ := P591.exists_ballUnion (isCompact_singleton (x := z)) hD.isOpen_compl (singleton_subset_iff.2 hd)
  obtain ⟨w, hw, hw'⟩ := (h i).1 ⟨z, hz, h1 rfl⟩
  exact h2 hw' hw

theorem cellSet_closed (v : SurfaceInput) (a : S12.Address) : IsClosed (cellSet v a) := by
  have e : cellSet v a = ⋂ i ∈ {i | v.2.2 a i ≠ true}, (ballUnion i)ᶜ := by
    ext z
    simp only [cellSet, mem_ofPred_eq, mem_iInter, mem_compl_iff]
    exact forall_congr' fun i => by tauto
  rw [e]
  exact isClosed_biInter fun i _ => (P1602.ballUnion_open i).isClosed_compl

theorem cell_congr {g : ReadChart} {v v' : SurfaceInput} (h : chartCells g v = chartCells g v') (a : S12.Address) :
    gaugeMap g v.2.1.1.1 '' cellSet v a = gaugeMap g v'.2.1.1.1 '' cellSet v' a := by
  have hc (u : SurfaceInput) : IsClosed (gaugeMap g u.2.1.1.1 '' cellSet u a) :=
    (gaugeMap g u.2.1.1.1).isClosedMap _ (cellSet_closed u a)
  have hi (i : ℕ) : (gaugeMap g v.2.1.1.1 '' cellSet v a ∩ ballUnion i).Nonempty ↔
      (gaugeMap g v'.2.1.1.1 '' cellSet v' a ∩ ballUnion i).Nonempty :=
    decide_eq_decide.1 (congrFun (congrFun h a) i)
  exact (closed_of_places (hc v') hi).antisymm (closed_of_places (hc v) fun i => (hi i).symm)

theorem core_image (g : ReadChart) (v : SurfaceInput) (a : S12.Address) :
    P598.core g v a = ⋂ n : ℕ, closure (⋃ e ∈ {e : S12.Address | n ≤ Encodable.encode e ∧
      (P598.nodeAt v (P598.below' a e)).isSome = true}, gaugeMap g v.2.1.1.1 '' cellSet v (P598.below' a e)) := by
  unfold P598.core
  rw [image_iInter (gaugeMap g v.2.1.1.1).bijective]
  refine iInter_congr fun n => ?_
  rw [(gaugeMap g v.2.1.1.1).image_closure, image_iUnion₂]
  rfl

theorem core_congr {g : ReadChart} {v v' : SurfaceInput} (h : viewOf g v = viewOf g v') (a : S12.Address) :
    P598.core g v a = P598.core g v' a := by
  have h1 : v.1 = v'.1 := congrArg (fun w : View => w.2.1) h
  have h2 : chartCells g v = chartCells g v' := congrArg (fun w : View => w.2.2) h
  rw [core_image, core_image]
  simp only [P598.nodeAt, h1, cell_congr h2]

theorem shares_congr {z : ℂ} {v v' w w' : SurfaceInput} (h : viewOf .marks v = viewOf .marks v')
    (h' : viewOf .marks w = viewOf .marks w') (hs : Shares z v w) : Shares z v' w' := by
  have h1 : v.1 = v'.1 := congrArg (fun u : View => u.2.1) h
  have h2 : w.1 = w'.1 := congrArg (fun u : View => u.2.1) h'
  simpa only [Shares, P1432.SharedChild, P1432.DiskAround, P598.SameChild, P598.nodeAt, core_congr h, core_congr h', h1, h2,
    P598.blueAt_congr h1, P598.blueAt_congr h2]
    using hs

theorem view_standard : StandardBorelSpace View := by
  have h1 : StandardBorelSpace ST2.State := P189.state_standard
  have h2 : StandardBorelSpace ST3.LoopCollection := P39.collection_standardBorel
  have h3 : StandardBorelSpace ST3.Loop := ordinaryLoop_standard
  have h4 : StandardBorelSpace (ST2.State × ST3.LoopCollection) := @StandardBorelSpace.prod _ _ _ _ h1 h2
  have h5 : StandardBorelSpace (ST3.Loop × Bool) := @StandardBorelSpace.prod _ _ _ _ h3 inferInstance
  have h6 : StandardBorelSpace ((ST3.Loop × Bool) × ℝ) := @StandardBorelSpace.prod _ _ _ _ h5 inferInstance
  have h7 : StandardBorelSpace MarkedTarget := @StandardBorelSpace.prod _ _ _ _ h4 h6
  have h8 : StandardBorelSpace S12.PrimaryInput := inferInstance
  have h9 : StandardBorelSpace Placements := inferInstance
  have h10 : StandardBorelSpace (S12.PrimaryInput × Placements) := @StandardBorelSpace.prod _ _ _ _ h8 h9
  exact @StandardBorelSpace.prod _ _ _ _ h7 h10

theorem image_null {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [hY : StandardBorelSpace Y]
    {f : X → Y} (hf : Measurable f) {B : Set X} (hB : MeasurableSet B) (ν : Measure Y) [IsFiniteMeasure ν] :
    NullMeasurableSet (f '' B) ν := by
  let := upgradeStandardBorel Y
  exact Lib.N36_3.nullMeasurableSet_of_analytic ν (hB.analyticSet_image hf)

theorem view_image_null {B : Set SurfaceInput} (hB : MeasurableSet B) (ν : Measure View) [IsFiniteMeasure ν] :
    NullMeasurableSet (viewOf .marks '' B) ν :=
  image_null (hY := view_standard) (P1602.viewOf_measurable .marks) hB ν

/-- **`Meets` passes to every law which is absolutely continuous in the view.** -/
theorem meets_of_view {Λ Λ' : Measure SurfaceInput} [IsFiniteMeasure Λ'] {z : ℂ}
    (hac : Λ'.map (viewOf .marks) ≪ Λ.map (viewOf .marks)) (h : Meets Λ z) : Meets Λ' z := by
  have hm := P1602.viewOf_measurable .marks
  have lift (B : Set SurfaceInput) (hB : MeasurableSet B) (h0 : Λ' B ≠ 0) :
      ∃ B', MeasurableSet B' ∧ Λ B' ≠ 0 ∧ ∀ v ∈ B', ∃ v' ∈ B, viewOf .marks v' = viewOf .marks v := by
    let ν := (Λ'.restrict B).map (viewOf .marks)
    obtain ⟨D, hD, hDm, he⟩ := (view_image_null hB ν).exists_measurable_subset_ae_eq
    have hν : ν D ≠ 0 := by
      rw [measure_congr he]
      intro h1
      refine h0 (measure_mono_null (subset_preimage_image (viewOf .marks) B) ?_)
      obtain ⟨E, hE, hEm, hE0⟩ := exists_measurable_superset_of_null h1
      have h2 : Λ' (viewOf .marks ⁻¹' E ∩ B) = 0 := by
        rwa [Measure.map_apply hm hEm, Measure.restrict_apply (hm hEm)] at hE0
      have h3 : B ⊆ viewOf .marks ⁻¹' E ∩ B := fun v hv => ⟨hE ⟨v, hv, rfl⟩, hv⟩
      exact absurd (measure_mono_null h3 h2) h0
    refine ⟨viewOf .marks ⁻¹' D, hm hDm, fun h1 => hν ?_, fun v hv => hD hv⟩
    have h2 : Λ'.map (viewOf .marks) D = 0 := hac (by rw [Measure.map_apply hm hDm]; exact h1)
    rw [Measure.map_apply hm hDm] at h2 ⊢
    exact measure_mono_null (fun v hv => hv) (Measure.absolutelyContinuous_of_le Measure.restrict_le_self h2)
  intro B C hB hC h0 h1
  obtain ⟨B', b1, b2, b3⟩ := lift B hB h0
  obtain ⟨C', c1, c2, c3⟩ := lift C hC h1
  obtain ⟨v, hv, w, hw, hs⟩ := h B' C' b1 c1 b2 c2
  obtain ⟨v', hv', e⟩ := b3 v hv
  obtain ⟨w', hw', e'⟩ := c3 w hw
  exact ⟨v', hv', w', hw', shares_congr e.symm e'.symm hs⟩

end CriticalFK.P1761
#print axioms CriticalFK.P1761.meets_of_view
#print axioms CriticalFK.P1761.zeroOne_of_meets
