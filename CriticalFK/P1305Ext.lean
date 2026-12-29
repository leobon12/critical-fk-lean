import CriticalFK.P1306Step
import CriticalFK.P1305Resample
import CriticalFK.P1305Reads
import CriticalFK.P1180Conv

/-! P1305: the events of the outer wall and of its field off a window `D`, read as events of the
pair (field, wall). They are null measurable and do not notice a new noise in `D`. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1305
open S10 P801 P1080 P202 P1171 P1180 P206 P1306
open P1081 (countedKernel)

/-- The value of the lift at one admissible test. -/
def readOff (t : Side) (D : Window) (φ : PlaneTest) (x : AuxiliaryField × S10.Wall) : ℝ :=
  if tsupport φ ⊆ points (sideWindow x.2 t) ∧ Disjoint (tsupport φ) (points D)
    then liftAtWall x.1 x.2 φ else 0

/-- The exterior events as events of the pair (field, wall). -/
@[instance_reducible] def extPair (t : Side) (D : Window) : MeasurableSpace (AuxiliaryField × S10.Wall) :=
  MeasurableSpace.comap Prod.snd inferInstance ⊔
    ⨆ φ : PlaneTest, MeasurableSpace.comap (readOff t D φ) inferInstance

/-- The sets with a property which is closed under the operations of a σ-algebra. -/
@[instance_reducible] def closed {Ω : Type*} (Pr : Set Ω → Prop) (h0 : Pr ∅) (h1 : ∀ s, Pr s → Pr sᶜ)
    (h2 : ∀ f : ℕ → Set Ω, (∀ n, Pr (f n)) → Pr (⋃ n, f n)) : MeasurableSpace Ω :=
  ⟨Pr, h0, h1, h2⟩

theorem extPair_induct {t : Side} {D : Window} {Pr : Set (AuxiliaryField × S10.Wall) → Prop}
    (h0 : Pr ∅) (h1 : ∀ s, Pr s → Pr sᶜ) (h2 : ∀ f : ℕ → Set _, (∀ n, Pr (f n)) → Pr (⋃ n, f n))
    (h3 : ∀ s : Set S10.Wall, MeasurableSet s → Pr (Prod.snd ⁻¹' s))
    (h4 : ∀ φ : PlaneTest, ∀ s : Set ℝ, MeasurableSet s → Pr (readOff t D φ ⁻¹' s))
    {C : Set (AuxiliaryField × S10.Wall)} (hC : MeasurableSet[extPair t D] C) : Pr C := by
  have hle : extPair t D ≤ closed Pr h0 h1 h2 := by
    refine sup_le ?_ (iSup_le fun φ => ?_)
    · rintro _ ⟨s, hs, rfl⟩; exact h3 s hs
    · rintro _ ⟨s, hs, rfl⟩; exact h4 φ s hs
  exact hle C hC

/-- **Exterior events of the counted sample are exterior events of (field, wall).** -/
theorem exists_copy {Λ : Measure Marked} {t : Side} {D : Window} {N : Marked → PlaneField}
    (hN : ∀ᵐ y ∂Λ, N y = liftAtWall y.1.1 y.2) {A : Set Marked}
    (hA : MeasurableSet[sideExt t D N] A) :
    ∃ C, MeasurableSet[extPair t D] C ∧ ∀ᵐ y ∂Λ, (y ∈ A ↔ (y.1.1, y.2) ∈ C) := by
  let Pr : Set Marked → Prop := fun A =>
    ∃ C, MeasurableSet[extPair t D] C ∧ ∀ᵐ y ∂Λ, (y ∈ A ↔ (y.1.1, y.2) ∈ C)
  have h0 : Pr ∅ := ⟨∅, @MeasurableSet.empty _ (extPair t D), ae_of_all _ fun _ => Iff.rfl⟩
  have h1 : ∀ s, Pr s → Pr sᶜ := fun s ⟨C, hC, h⟩ =>
    ⟨Cᶜ, @MeasurableSet.compl _ _ (extPair t D) hC, h.mono fun _ h => not_congr h⟩
  have h2 : ∀ f : ℕ → Set _, (∀ n, Pr (f n)) → Pr (⋃ n, f n) := fun f h => by
    choose C hC h using h
    refine ⟨⋃ n, C n, @MeasurableSet.iUnion _ _ (extPair t D) _ C hC, ?_⟩
    filter_upwards [ae_all_iff.2 h] with y hy
    simp only [mem_iUnion]
    exact exists_congr hy
  have hle : sideExt t D N ≤ closed Pr h0 h1 h2 := by
    refine sup_le ?_ (iSup_le fun φ => ?_)
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨Prod.snd ⁻¹' s, le_sup_left (a := MeasurableSpace.comap Prod.snd inferInstance) _
        ⟨s, hs, rfl⟩, ae_of_all _ fun _ => Iff.rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨readOff t D φ ⁻¹' s, ?_, ?_⟩
      · refine le_sup_right (a := MeasurableSpace.comap Prod.snd inferInstance)
          (b := ⨆ φ : PlaneTest, MeasurableSpace.comap (readOff t D φ) inferInstance) _ ?_
        exact le_iSup (fun φ : PlaneTest => MeasurableSpace.comap (readOff t D φ) inferInstance) φ _
          ⟨s, hs, rfl⟩
      · filter_upwards [hN] with y hy
        show (if _ then N y φ else 0) ∈ s ↔ (if _ then liftAtWall y.1.1 y.2 φ else 0) ∈ s
        rw [hy]
  exact hle A hA

/-- Null measurability, for any record which contains the field and the wall. -/
theorem null_ext {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → AuxiliaryField × S10.Wall}
    (hπ : Measurable π) {t : Side} {D : Window} (hv : ∀ᵐ x ∂μ, (π x).2.Valid)
    (hl : AEMeasurable (fun x => liftAtWall (π x).1 (π x).2) μ)
    {C : Set (AuxiliaryField × S10.Wall)} (hC : MeasurableSet[extPair t D] C) :
    NullMeasurableSet (π ⁻¹' C) μ := by
  refine extPair_induct (Pr := fun C => NullMeasurableSet (π ⁻¹' C) μ) ?_ ?_ ?_ ?_ ?_ hC
  · exact nullMeasurableSet_empty
  · exact fun s hs => hs.compl
  · intro f hf
    rw [preimage_iUnion]
    exact NullMeasurableSet.iUnion hf
  · exact fun s hs => (hπ.snd hs).nullMeasurableSet
  · intro φ s hs
    have hm : AEMeasurable (fun x => liftAtWall (π x).1 (π x).2 φ) μ :=
      (LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hl
    have hG : MeasurableSet {x | tsupport φ ⊆ points (sw t (π x).2) ∧ Disjoint (tsupport φ) (points D)} :=
      (hπ.snd (measurableSet_sub_sw t φ.hasCompactSupport.isCompact)).inter (MeasurableSet.const _)
    have h : AEMeasurable (fun x => readOff t D φ (π x)) μ := by
      refine ((hm.indicator hG)).congr ?_
      filter_upwards [hv] with x hx
      unfold readOff
      rw [← sw_eq hx]
      by_cases h : tsupport φ ⊆ points (sw t (π x).2) ∧ Disjoint (tsupport φ) (points D)
      · rw [ite_eq_left h, indicator_of_mem (show x ∈ {x | tsupport φ ⊆ points (sw t (π x).2) ∧
          Disjoint (tsupport φ) (points D)} from h)]
      · rw [ite_eq_right h, indicator_of_notMem (show x ∉ {x | tsupport φ ⊆ points (sw t (π x).2) ∧
          Disjoint (tsupport φ) (points D)} from h)]
    exact h.nullMeasurable hs

/-- A test off the window does not see the noise. -/
theorem noise_off {D : Window} (P : AuxiliaryProjection D) {φ : PlaneTest}
    (hφ : Disjoint (tsupport φ) (points D)) : ∀ᵐ J ∂auxiliaryLaw, P.map J.rep φ = 0 := by
  have hg : greenCov (points D) φ φ = 0 := by
    let φ' : Test (⊤ : Window) := ⟨φ, φ.contDiff, φ.hasCompactSupport, subset_univ _⟩
    have h := P201.gv_congr (U := (⊤ : Window)) D (φ := φ') (ψ := 0) fun z hz => by
      show φ z = 0
      exact image_eq_zero_of_notMem_tsupport fun hn => hφ.le_bot ⟨hn, hz⟩
    exact h.trans (P801.greenCov_zero _)
  obtain ⟨s, -, h⟩ := noise_tends P.noise (measurable_noise P) (fun _ => φ)
    (by simp only [hg]; exact tendsto_const_nhds)
  exact h.mono fun J hJ => tendsto_nhds_unique tendsto_const_nhds hJ

theorem noise_off' {D : Window} (P : AuxiliaryProjection D) {φ : PlaneTest}
    (hφ : Disjoint (tsupport φ) (points D)) : ∀ᵐ z ∂noiseLaw P, z φ = 0 := by
  have hm : MeasurableSet {z : PlaneField | z φ = 0} :=
    (LQGMetric.measurable_distOn_apply φ) (measurableSet_singleton 0)
  exact (ae_map_iff (measurable_noise P).aemeasurable hm).2 (noise_off P hφ)

/-- The lift at the wall moves with the noise. -/
theorem lift_redraw {D : Window} (P : AuxiliaryProjection D) {J : AuxiliaryField} {V : S10.Wall}
    {t : Side} {z : PlaneField} (hV : V.Valid) (hD : closure (points D) ⊆ points (sw t V))
    (h1 : LiftAtWall J V (liftAtWall J V))
    (h2 : LiftAtWall (glue (resid P J, z)) V (liftAtWall (glue (resid P J, z)) V))
    (hv : Van D (P.map J.rep)) (hz : Van D z) :
    liftAtWall (glue (resid P J, z)) V = (liftAtWall J V - P.map J.rep) + z := by
  rw [sw_eq hV] at hD
  obtain ⟨-, -, h3⟩ := lift_sub P h1.1
  have e : liftAtWall J V + (z - P.map J.rep) = (liftAtWall J V - P.map J.rep) + z := by abel
  rw [← e]
  refine lift_move hV hD h1 h2 (hz.sub hv) ?_
  rw [e, ← h3]
  exact (glue_resid P h1.1 z).symm

/-- **Exterior events do not notice the new noise.** -/
theorem ext_inv {T : Type} [MeasurableSpace T] {D : Window} (P : AuxiliaryProjection D)
    {Γ : Measure (AuxiliaryField × T)} {v : T → S10.Wall} {t : Side}
    (hfst : ∀ A : AuxiliaryField → Prop, (∀ᵐ J ∂auxiliaryLaw, A J) → ∀ᵐ x ∂Γ, A x.1)
    [SFinite Γ]
    (hl : ∀ᵐ q ∂Γ.prod (noiseLaw P), liftAtWall (move P q).1 (v q.1.2) =
      (liftAtWall q.1.1 (v q.1.2) - P.map q.1.1.rep) + q.2)
    {C : Set (AuxiliaryField × S10.Wall)} (hC : MeasurableSet[extPair t D] C) :
    ∀ᵐ q ∂Γ.prod (noiseLaw P), (((move P q).1, v (move P q).2) ∈ C ↔ (q.1.1, v q.1.2) ∈ C) := by
  refine extPair_induct (Pr := fun C => ∀ᵐ q ∂Γ.prod (noiseLaw P),
    (((move P q).1, v (move P q).2) ∈ C ↔ (q.1.1, v q.1.2) ∈ C)) ?_ ?_ ?_ ?_ ?_ hC
  · exact ae_of_all _ fun _ => Iff.rfl
  · exact fun s hs => hs.mono fun _ h => not_congr h
  · intro f hf
    filter_upwards [ae_all_iff.2 hf] with q hq
    simp only [mem_iUnion]
    exact exists_congr hq
  · exact fun s hs => ae_of_all _ fun _ => Iff.rfl
  · intro φ s hs
    by_cases hφ : Disjoint (tsupport φ) (points D)
    · have a2 : ∀ᵐ q ∂Γ.prod (noiseLaw P), P.map q.1.1.rep φ = 0 :=
        Measure.quasiMeasurePreserving_fst.ae (hfst _ (noise_off P hφ))
      have a3 : ∀ᵐ q ∂Γ.prod (noiseLaw P), q.2 φ = 0 :=
        Measure.quasiMeasurePreserving_snd.ae (noise_off' P hφ)
      filter_upwards [hl, a2, a3] with q b1 b2 b3
      have e : liftAtWall (move P q).1 (v q.1.2) φ = liftAtWall q.1.1 (v q.1.2) φ := by
        rw [b1]
        show liftAtWall q.1.1 (v q.1.2) φ - P.map q.1.1.rep φ + q.2 φ = _
        rw [b2, b3, sub_zero, add_zero]
      show (if _ then liftAtWall (move P q).1 (v q.1.2) φ else 0) ∈ s ↔
        (if _ then liftAtWall q.1.1 (v q.1.2) φ else 0) ∈ s
      rw [e]
      exact Iff.rfl
    · refine ae_of_all _ fun q => ?_
      show (if _ ∧ _ then _ else _) ∈ s ↔ (if _ ∧ _ then _ else _) ∈ s
      rw [ite_eq_right fun h => hφ h.2, ite_eq_right fun h => hφ h.2]

end CriticalFK.P1305
