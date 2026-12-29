import CriticalFK.P2074Law
import CriticalFK.P2006Plan
import CriticalFK.P589Profiles
import CriticalFK.P513Sphere
import CriticalFK.K13OneLaw

/-! P2074: **`P2006.Gap3`** (pairs). The sample space is that of (l, copies), l the fields on U and the pool: there every copy avoids the null sets of an
exploration (`avoids`), so `pairs_ae` holds for the copies number s and t, equal or not; then l is fixed. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2074
open I01 P1552 P1553 P2006
open K13 (Data IsExploration)

/-- P6.13 for the ends as numbers on the circle is P6.13 for the targets on the sphere. -/
theorem matched_of {D E : Data} (vD : ∀ n, K13.Met D.1 n → S11.ValidQuantumChart K13.depth (K13.alone D.1).1 0 n ∧ P227.GoodList (K13.source D.1 n, K13.target D.1 n))
    (vE : ∀ n, K13.Met E.1 n → S11.ValidQuantumChart K13.depth (K13.alone E.1).1 0 n ∧ P227.GoodList (K13.source E.1 n, K13.target E.1 n))
    (H : ∀ n m j k, K13.Met D.1 n → K13.Met E.1 m → ∀ X : Window,
      S11.SameInside X (P227.slotData K13.depth 0 n (ends n j D)) (P227.slotData K13.depth 0 m (ends m k E))
        (S11.unitScalar K13.depth (K13.alone D.1).1 0 n) (S11.unitScalar K13.depth (K13.alone E.1).1 0 m) →
      P227.PMatch X (P227.slotData K13.depth 0 n (ends n j D)) (P227.slotData K13.depth 0 m (ends m k E))
        (S11.unitScalar K13.depth (K13.alone D.1).1 0 n) (S11.unitScalar K13.depth (K13.alone E.1).1 0 m)) : Matched D E := by
  intro X n m j k hn hm hS
  have h := H n m j k hn hm X hS
  have b1 : (K13.quantum D.1 n).inverse (aim D n j) = K13.target D.1 n j := P227.inverse_embed (vD n hn).1.2.1 ((vD n hn).2.2.2 j).1
  have b2 : (K13.quantum E.1 m).inverse (aim E m k) = K13.target E.1 m k := P227.inverse_embed (vE m hm).1.2.1 ((vE m hm).2.2.2 k).1
  unfold ends at h
  rw [← b1, ← b2] at h
  exact h

section Copies
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {q : Kernel K13.Input Data}

/-- What holds for almost every exploration holds for the exploration of almost every input with fields. -/
theorem joint_of (hF : FieldInputMeasurable) (hx : IsSurface .free x) (hq : IsExploration q (inputLaw x)) {p : Data → Prop}
    (h : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), p r.2) : ∀ᵐ w ∂K13.jointInput x q, p w.2 := by
  have iq := hq.markov
  have hin := hF .free Ω x hx .marks (by decide)
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  have e := P599.map_compProd_pull (fieldInputLaw .marks x) (q.comap Prod.fst measurable_fst) q measurable_fst.aemeasurable
    (ae_of_all _ fun u => rfl)
  rw [← P1868.inputLaw_fst hF hx, ← e] at h
  exact ae_of_ae_map (f := fun s : Full => (s.1.1,s.2)) (p := fun r => p r.2) (by fun_prop) h

/-- Every copy avoids the null sets. -/
theorem copy_ae {V P A : Type} [MeasurableSpace V] [MeasurableSpace P] [MeasurableSpace A] [StandardBorelSpace V] [Nonempty V]
    (μ : Measure V) [SFinite μ] (κ : Kernel V P) [IsMarkovKernel κ] [IsFiniteMeasure (μ ⊗ₘ κ)] {a : V × P → A} (ha : Measurable a) {p : V → Prop}
    (h : ∀ᵐ v ∂μ, p v) (s : ℕ) : ∀ᵐ z ∂((μ ⊗ₘ κ).map a ⊗ₘ P598.product fun _ : ℕ => P598.exterior (μ ⊗ₘ κ) a), p (z.2 s) := by
  obtain ⟨t,ht,hm,h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 := copies_all_ae μ κ ha (measure_eq_zero_iff_ae_notMem.1 h0)
  have hS : MeasurableSet {z : A × (ℕ → V) | z.2 s ∉ t} := (((measurable_pi_apply s).comp measurable_snd) hm).compl
  exact (Measure.ae_compProd_of_ae_ae hS (h1.mono fun l hl => hl.mono fun ω hω => hω s)).mono fun z hz => by_contra fun hn => hz (ht hn)

end Copies

/-- **`P2006.Gap3`.** -/
theorem Gap3_of (hC : CriticalFK.S02.CLE4SphereLaw) (h6 : CriticalFK.S10.P6_1) : CriticalFK.P2006.Gap3 := by
  have hF : FieldInputMeasurable := P589.FieldInputMeasurable_of (P513.FieldCompanionExtension_of hC h6.1)
  intro Ω _ x T F L hb q hq U _ κ hκ _ i a
  have i1 := K13.surface_finite hb.1
  have i2 := hq.markov
  have i3 := hκ.1
  obtain ⟨p1,-,p3,-⟩ := hF .free Ω x hb.1 .marks (by decide)
  have i4 : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff p3).2 p1
  have i5 : IsProbabilityMeasure (K13.jointInput x q) := by unfold K13.jointInput; infer_instance
  have ma : Measurable a := localPool_measurable U
  have i6 : IsProbabilityMeasure ((K13.jointInput x q ⊗ₘ κ).map a) := (Measure.isProbabilityMeasure_map_iff ma.aemeasurable).2 inferInstance
  have hz : ∀ s, Avoids q (inputLaw x) ((K13.jointInput x q ⊗ₘ κ).map a ⊗ₘ P598.product fun _ : ℕ => P598.exterior (K13.jointInput x q ⊗ₘ κ) a) fun z => (z.2 s).2 :=
    fun s p hp => copy_ae _ κ ma (p := fun w : Full => p w.2) (joint_of hF hb.1 hq hp) s
  have mz : ∀ s, Measurable fun z : (S15.LocalPair U × Seeds) × (ℕ → Full) => (z.2 s).2 := fun s => ((measurable_pi_apply s).comp measurable_snd).snd
  have good : ∀ᵐ r ∂(inputLaw x ⊗ₘ q), ∀ n, K13.Met r.2.1 n →
      S11.ValidQuantumChart K13.depth (K13.alone r.2.1).1 0 n ∧ P227.GoodList (K13.source r.2.1 n, K13.target r.2.1 n) := by
    filter_upwards [hq.shown, P1860.ends_ae hq] with r h1 h2 n hn using ⟨h1.charts n hn, h2 n hn⟩
  have g := fun s => hz s (fun D => ∀ n, K13.Met D.1 n →
    S11.ValidQuantumChart K13.depth (K13.alone D.1).1 0 n ∧ P227.GoodList (K13.source D.1 n, K13.target D.1 n)) good
  refine Measure.ae_ae_of_ae_compProd (κ := P598.product fun _ : ℕ => P598.exterior (K13.jointInput x q ⊗ₘ κ) a) (p := fun z => ∀ s t, Matched (z.2 s).2 (z.2 t).2) ?_
  refine ae_all_iff.2 fun s => ae_all_iff.2 fun t => ?_
  filter_upwards [pairs_ae hC h6 (K13.surface_onSphere hb.1) hq (mz s) (mz t) (hz s) (hz t), g s, g t] with z h1 h2 h3
  exact matched_of h2 h3 h1

end CriticalFK.P2074
#print axioms CriticalFK.P2074.Gap3_of
