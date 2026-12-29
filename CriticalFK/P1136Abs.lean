import CriticalFK.P1136Kernels

/-! P1136: attaching a standard Borel carrier to a record, for abstract spaces. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace CriticalFK.P1136

variable {Ω X Ω' T S Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Ω']
  [MeasurableSpace T] [MeasurableSpace S] [MeasurableSpace Y]
  [StandardBorelSpace Ω'] [Nonempty Ω'] [StandardBorelSpace T] [Nonempty T] [StandardBorelSpace S]
  {P : Measure Ω} [IsFiniteMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
  {h : Ω → T} {r : Ω → X} {h' : Ω' → S} {y : Ω' → Y} {NN : Ω → S} {N : X × T → S}
  {K : Kernel X T} [IsMarkovKernel K] {J : Kernel Y S} [IsMarkovKernel J]

omit [StandardBorelSpace T] [Nonempty T] [StandardBorelSpace S] in
/-- The joint law of the record, the normalized field and the new carrier. -/
theorem attach_joint (hh : Measurable h) (hr : Measurable r) (hh' : Measurable h')
    (hNN : Measurable NN) (hN : Measurable N) (hNe : ∀ ω, NN ω = N (r ω, h ω))
    (hj : P.map (fun ω => (r ω, h ω)) = P.map r ⊗ₘ K)
    (hB : ∀ᵐ x ∂P.map r, (K x).map (fun t => N (x, t)) = P'.map h') :
    (P ⊗ₘ (condDistrib id h' P').comap NN hNN).map (fun z => ((r z.1, NN z.1), z.2)) =
      ((P.map r).prod P').map (fun p => ((p.1, h' p.2), p.2)) := by
  have : IsProbabilityMeasure (P'.map h') :=
    (Measure.isProbabilityMeasure_map_iff hh'.aemeasurable).2 inferInstance
  have hrN : Measurable fun ω => (r ω, NN ω) := hr.prodMk hNN
  have hB' : fib K N =ᵐ[P.map r] Kernel.const X (P'.map h') := by
    filter_upwards [hB] with x hx
    rw [fib_apply K hN, Kernel.const_apply, hx]
  have hC : P.map (fun ω => (r ω, NN ω)) = (P.map r).prod (P'.map h') := by
    have h1 : P.map (fun ω => (r ω, NN ω)) = (P.map fun ω => (r ω, h ω)).map fun p => (p.1, N p) := by
      rw [Measure.map_map (measurable_fst.prodMk hN) (hr.prodMk hh)]
      refine congrArg (fun F => P.map F) (funext fun ω => ?_)
      exact Prod.ext rfl (hNe ω)
    have := fib_markov K hN
    rw [h1, hj, compProd_fib _ K hN, Measure.compProd_congr hB', Measure.compProd_const]
  have h1 := compProd_comap P ((condDistrib id h' P').comap Prod.snd measurable_snd :
    Kernel (X × S) Ω') hrN
  have h2 := prod_disint (P.map r) hh' measurable_id (condDistrib id h' P')
    (compProd_map_condDistrib hh'.aemeasurable aemeasurable_id).symm
  rw [hC, ← h2] at h1
  exact h1

/-- **The conditional law of the field given the new record**, and its two marginals. -/
theorem attach (hh : Measurable h) (hr : Measurable r) (hh' : Measurable h') (hy : Measurable y)
    (hNN : Measurable NN) (hN : Measurable N) (hNe : ∀ ω, NN ω = N (r ω, h ω))
    (hj : P.map (fun ω => (r ω, h ω)) = P.map r ⊗ₘ K)
    (hB : ∀ᵐ x ∂P.map r, (K x).map (fun t => N (x, t)) = P'.map h')
    (hJ : P'.map (fun ω => (y ω, h' ω)) = P'.map y ⊗ₘ J) :
    ((P ⊗ₘ (condDistrib id h' P').comap NN hNN).map (fun z => (r z.1, y z.2)) =
      (P.map r).prod (P'.map y)) ∧
    (∀ p : Ω' → Prop, (∀ᵐ ω ∂P', p ω) →
      ∀ᵐ z ∂(P ⊗ₘ (condDistrib id h' P').comap NN hNN), p z.2) ∧
    ∃ L : Kernel (X × Y) T, IsMarkovKernel L ∧
      (P ⊗ₘ (condDistrib id h' P').comap NN hNN).map (fun z => ((r z.1, y z.2), h z.1)) =
        ((P.map r).prod (P'.map y)) ⊗ₘ L ∧
      (∀ᵐ x ∂P.map r, ∀ᵐ w ∂P'.map y, (L (x, w)).map (fun t => N (x, t)) = J w) ∧
      ∀ᵐ x ∂P.map r, ∀ s : Set T, MeasurableSet s → (∀ᵐ t ∂K x, t ∈ s) →
        ∀ᵐ w ∂P'.map y, ∀ᵐ t ∂L (x, w), t ∈ s := by
  have hD := attach_joint hh hr hh' hNN hN hNe hj hB
  have hQ : (P ⊗ₘ (condDistrib id h' P').comap NN hNN).map Prod.fst = P := Measure.fst_compProd _ _
  generalize P ⊗ₘ (condDistrib id h' P').comap NN hNN = Q at hD hQ ⊢
  have : IsFiniteMeasure Q := ⟨by
    rw [← preimage_univ (f := (Prod.fst : Ω × Ω' → Ω)), ← Measure.map_apply measurable_fst
      MeasurableSet.univ, hQ]
    exact measure_lt_top _ _⟩
  have : IsProbabilityMeasure (P'.map y) :=
    (Measure.isProbabilityMeasure_map_iff hy.aemeasurable).2 inferInstance
  have m1 : Measurable fun z : Ω × Ω' => (r z.1, z.2) := (hr.comp measurable_fst).prodMk measurable_snd
  have m2 : Measurable fun z : Ω × Ω' => ((r z.1, NN z.1), z.2) :=
    ((hr.prodMk hNN).comp measurable_fst).prodMk measurable_snd
  have m3 : Measurable fun p : X × Ω' => ((p.1, h' p.2), p.2) :=
    (measurable_fst.prodMk (hh'.comp measurable_snd)).prodMk measurable_snd
  have hD1 : Q.map (fun z => (r z.1, z.2)) = (P.map r).prod P' := by
    have h1 := congrArg (fun ν => ν.map fun p : (X × S) × Ω' => (p.1.1, p.2)) hD
    have m0 : Measurable fun p : (X × S) × Ω' => (p.1.1, p.2) :=
      measurable_fst.fst.prodMk measurable_snd
    simp only [Measure.map_map m0 m2, Measure.map_map m0 m3] at h1
    exact h1.trans Measure.map_id
  have hD2 : ∀ᵐ z ∂Q, NN z.1 = h' z.2 := by
    have hs : MeasurableSet {p : (X × S) × Ω' | p.1.2 = h' p.2} :=
      measurableSet_eq_fun measurable_fst.snd (hh'.comp measurable_snd)
    have h1 : ∀ᵐ p ∂Q.map (fun z => ((r z.1, NN z.1), z.2)), p.1.2 = h' p.2 := by
      rw [hD]; exact (ae_map_iff m3.aemeasurable hs).2 (ae_of_all _ fun _ => rfl)
    exact (ae_map_iff m2.aemeasurable hs).1 h1
  have hRm : Measurable fun z : Ω × Ω' => (r z.1, y z.2) :=
    (hr.comp measurable_fst).prodMk (hy.comp measurable_snd)
  have hR : Q.map (fun z => (r z.1, y z.2)) = (P.map r).prod (P'.map y) := by
    have h1 := congrArg (fun ν => ν.map (Prod.map id y)) hD1
    simp only [Measure.map_map (measurable_id.prodMap hy) m1] at h1
    rw [← Measure.map_prod_map _ _ measurable_id hy, Measure.map_id] at h1
    exact h1
  refine ⟨hR, fun p hp => ?_, ?_⟩
  · have h1 : ∀ᵐ q ∂(P.map r).prod P', p q.2 := Measure.quasiMeasurePreserving_snd.ae hp
    rw [← hD1] at h1
    exact ae_of_ae_map m1.aemeasurable h1
  have hH : Measurable fun z : Ω × Ω' => h z.1 := hh.comp measurable_fst
  have hL := (compProd_map_condDistrib (μ := Q) hRm.aemeasurable hH.aemeasurable).symm
  rw [hR] at hL
  have hLM : IsMarkovKernel (condDistrib (fun z : Ω × Ω' => h z.1)
    (fun z : Ω × Ω' => (r z.1, y z.2)) Q) := inferInstance
  generalize condDistrib (fun z : Ω × Ω' => h z.1) (fun z : Ω × Ω' => (r z.1, y z.2)) Q = L at hL hLM
  refine ⟨L, hLM, hL, ?_, ?_⟩
  · have hN' : Measurable fun p : (X × Y) × T => N (p.1.1, p.2) :=
      hN.comp (measurable_fst.fst.prodMk measurable_snd)
    have hE1 : fib L (fun p : (X × Y) × T => N (p.1.1, p.2)) =ᵐ[(P.map r).prod (P'.map y)]
        (J.comap Prod.snd measurable_snd : Kernel (X × Y) S) := by
      have := fib_markov L hN'
      refine Kernel.ae_eq_of_compProd_eq ?_
      have m4 : Measurable fun p : X × Ω' => ((p.1, y p.2), h' p.2) :=
        (measurable_fst.prodMk (hy.comp measurable_snd)).prodMk (hh'.comp measurable_snd)
      rw [← compProd_fib _ L hN', ← hL, ← prod_disint (P.map r) hy hh' J hJ,
        Measure.map_map (measurable_fst.prodMk hN') (hRm.prodMk hH), ← hD1, Measure.map_map m4 m1]
      refine Measure.map_congr ?_
      filter_upwards [hD2] with z hz
      refine Prod.ext rfl ?_
      change N (r z.1, h z.1) = h' z.2
      rw [← hz, hNe]
    filter_upwards [Measure.ae_ae_of_ae_prod hE1] with x hx
    filter_upwards [hx] with w hw
    rw [fib_apply L hN', Kernel.comap_apply] at hw
    exact hw
  · have := out_markov (P'.map y) L
    have hE2 : K =ᵐ[P.map r] out (P'.map y) L := by
      refine Kernel.ae_eq_of_compProd_eq ?_
      have m5 : Measurable fun p : (X × Y) × T => (p.1.1, p.2) :=
        measurable_fst.fst.prodMk measurable_snd
      rw [← compProd_out, ← hL, ← hj, Measure.map_map m5 (hRm.prodMk hH)]
      conv_lhs => rw [← hQ]
      rw [Measure.map_map (hr.prodMk hh) measurable_fst]
      rfl
    filter_upwards [hE2] with x hx s hs hT
    exact ae_of_out hs (hx ▸ hT)

omit [StandardBorelSpace T] [Nonempty T] in
/-- Characters under the joint law, from characters of the fibres. -/
theorem setIntegral_fib {Z E : Type} [MeasurableSpace Z] [MeasurableSpace E] {Q : Measure E}
    [IsFiniteMeasure Q] {R : E → Z} (hR : Measurable R) {k : E → T} (hk : Measurable k)
    {L : Kernel Z T} [IsMarkovKernel L] (hL : Q.map (fun z => (R z, k z)) = Q.map R ⊗ₘ L)
    {c : T → ℂ} (hc : Measurable c) (hc1 : ∀ t, ‖c t‖ ≤ 1) {e : Z → ℂ} (he : Measurable e)
    (h : ∀ᵐ z ∂Q.map R, ∫ t, c t ∂L z = e z) {B : Set Z} (hB : MeasurableSet B) :
    ∫ z in R ⁻¹' B, c (k z) ∂Q = ∫ z in R ⁻¹' B, e (R z) ∂Q := by
  have e1 := setIntegral_map (μ := Q) (g := R) hB he.aestronglyMeasurable hR.aemeasurable
  rw [← e1]
  have h2 : (∫ z in R ⁻¹' B, c (k z) ∂Q) =
      ∫ q in B ×ˢ (univ : Set T), c q.2 ∂(Q.map R ⊗ₘ L) := by
    rw [← hL, setIntegral_map (f := fun q : Z × T => c q.2) (hB.prod MeasurableSet.univ)
      (hc.comp measurable_snd).aestronglyMeasurable (hR.prodMk hk).aemeasurable]
    refine setIntegral_congr_set (Eventually.of_forall fun z => propext ?_)
    simp
  rw [h2, Measure.setIntegral_compProd (f := fun q : Z × T => c q.2) hB MeasurableSet.univ
    (Integrable.of_bound (hc.comp measurable_snd).aestronglyMeasurable 1
      (ae_of_all _ fun z => hc1 _)).integrableOn]
  simp only [Measure.restrict_univ]
  exact integral_congr_ae (ae_restrict_of_ae h)

end CriticalFK.P1136
