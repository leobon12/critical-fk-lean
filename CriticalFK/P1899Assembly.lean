import CriticalFK.P1899Glue
import CriticalFK.P1899Rel
import CriticalFK.P1622Assembly
import CriticalFK.P1602Library

/-! P1899: the assembly: couplings of explored inputs, for every m, and a rule which adds marks and charts to a coupling of samples, give one coupling of points with their
explorations (`assemble`). R m is what the charts read (`Linked`), A what is asked of the explored inputs, F what is asked of the points. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1899
open CriticalFK.I01 CriticalFK.P701
open P1622 (Couples samples inputAt inputAt_measurable inputAt_ae inputAt_law lift lift_fst lift_snd lift_map)
open K13 (Data)
open P1868 (Full)

instance full_standard : StandardBorelSpace Full := inferInstance

section One
variable {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] {x : RawSurfaceData Ω} {κ : SurfaceKind}

/-- Sample with exploration. -/
abbrev Sampled (Ω : Type) := (Ω × S10.WallSample) × Data

/-- The law of sample and exploration. -/
def sampledLaw (hi : FieldInputMeasurable) (hx : IsSurface κ x) (q : Kernel SurfaceInput Data) : Measure (Sampled Ω) :=
  surfaceLaw .marks x ⊗ₘ q.comap (fun s => (inputAt hi hx s).1) (inputAt_measurable hi hx).fst

/-- The explored input of a sample (Borel version). -/
def exploredAt (hi : FieldInputMeasurable) (hx : IsSurface κ x) (w : Sampled Ω) : Full := (inputAt hi hx w.1,w.2)

theorem exploredAt_measurable (hi : FieldInputMeasurable) (hx : IsSurface κ x) : Measurable (exploredAt hi hx) :=
  ((inputAt_measurable hi hx).comp measurable_fst).prodMk measurable_snd

theorem exploredAt_law (hi : FieldInputMeasurable) (hx : IsSurface κ x) (q : Kernel SurfaceInput Data) [IsMarkovKernel q] :
    (sampledLaw hi hx q).map (exploredAt hi hx) = K13.jointInput x q := by
  have i1 := (hi _ _ x hx .marks (by decide)).1
  have h := P599.map_compProd_pull (surfaceLaw .marks x) (q.comap (fun s => (inputAt hi hx s).1) (inputAt_measurable hi hx).fst)
    (q.comap Prod.fst measurable_fst) (φ := inputAt hi hx) (inputAt_measurable hi hx).aemeasurable (ae_of_all _ fun ω => rfl)
  rw [inputAt_law] at h
  exact h

theorem sampledLaw_fst (hi : FieldInputMeasurable) (hx : IsSurface κ x) (q : Kernel SurfaceInput Data) [IsMarkovKernel q] :
    (sampledLaw hi hx q).map Prod.fst = surfaceLaw .marks x := by
  have i1 := (hi _ _ x hx .marks (by decide)).1
  exact Measure.fst_compProd _ _

end One

variable {Ω₀ Ω Ω' : Type} [MeasurableSpace Ω₀] [MeasurableSpace Ω] [MeasurableSpace Ω'] [StandardBorelSpace Ω] [StandardBorelSpace Ω']
  {x₀ : RawSurfaceData Ω₀} {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}

theorem samples_measurable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] : Measurable (samples (Ω := Ω) (Ω' := Ω')) :=
  measurable_fst.fst.prodMk measurable_snd.fst

theorem nonempty_of_prob {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] : Nonempty X := by
  by_contra hn
  rw [not_nonempty_iff] at hn
  exact (IsProbabilityMeasure.ne_zero μ) (Measure.eq_zero_of_isEmpty _)

theorem assemble (hi : FieldInputMeasurable) (hx₀ : IsSurface .free x₀) (hx : IsSurface .free x) (hy : IsSurface .free y) (s1 : P1602.SameInput x₀ x)
    (s2 : P1602.SameInput x₀ y) {q : Kernel SurfaceInput Data} [IsMarkovKernel q] {R : ℕ → FieldInput → FieldInput → Prop} {A : Full → Full → Prop}
    {F : Pt Ω × Pt Ω' → Prop} {Δ : ℕ → ℕ → Measure (Full × Full)}
    (hΔ : ∀ m n, Couples (K13.jointInput x₀ q) (K13.jointInput x₀ q) (Δ m n) ∧ ∀ᵐ r ∂Δ m n, R m r.1.1 r.2.1 ∧ A r.1 r.2)
    (hc : ∀ m, K13.jointInput x₀ q ≪ Measure.sum fun n => (Δ m n).map Prod.fst)
    {E : LocalChartType → ℕ → Set (Ω × MosaicMarks)} (hE : ∀ e m, MeasurableSet (E e m))
    (cE : ∀ᵐ ω ∂x.primary.law, ∃ e m, mosaicMarkLaw {u | (ω,u) ∈ E e m} ≠ 0)
    (hL : ∀ e m Γ, Couples (surfaceLaw .marks x) (surfaceLaw .marks y) Γ → (∀ᵐ r ∂Γ, R m (fieldInput x r.1) (fieldInput y r.2)) →
      ∃ Λ, Couples (ptLaw x) (ptLaw y) Λ ∧ Λ.map samples ≪ Γ ∧ Γ.restrict {r | mosaicMarkLaw {u | (r.1.1,u) ∈ E e m} ≠ 0} ≪ Λ.map samples ∧ ∀ᵐ p ∂Λ, F p) :
    ∃ Λ : Measure ((Pt Ω × Data) × (Pt Ω' × Data)), IsProbabilityMeasure Λ ∧
      Λ.map (fun r => r.1.1) ≪ ptLaw x ∧ Λ.map (fun r => r.2.1) ≪ ptLaw y ∧
      K13.jointInput x₀ q ≪ Λ.map (fun r => (ptInput x r.1.1,r.1.2)) ∧
      Λ.map (fun r => (ptInput x r.1.1,r.1.2)) ≪ K13.jointInput x₀ q ∧
      Λ.map (fun r => (ptInput y r.2.1,r.2.2)) ≪ K13.jointInput x₀ q ∧
      ∀ᵐ r ∂Λ, A (ptInput x r.1.1,r.1.2) (ptInput y r.2.1,r.2.2) ∧ F (r.1.1,r.2.1) := by
  have i1 := (hi _ _ x hx .marks (by decide)).1
  have i2 := (hi _ _ y hy .marks (by decide)).1
  have i0 := (hi _ _ x₀ hx₀ .marks (by decide)).1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x₀) := (Measure.isProbabilityMeasure_map_iff (hi _ _ x₀ hx₀ .marks (by decide)).2.2.1).2 i0
  have i3 : IsProbabilityMeasure (sampledLaw hi hx q) := by unfold sampledLaw; infer_instance
  have i4 : IsProbabilityMeasure (sampledLaw hi hy q) := by unfold sampledLaw; infer_instance
  have i5 : IsProbabilityMeasure (K13.jointInput x₀ q) := by unfold K13.jointInput; infer_instance
  have n1 := nonempty_of_prob (sampledLaw hi hx q)
  have n2 := nonempty_of_prob (sampledLaw hi hy q)
  let T := exploredAt hi hx
  let S := exploredAt hi hy
  have hT : Measurable T := exploredAt_measurable hi hx
  have hS : Measurable S := exploredAt_measurable hi hy
  have eT : (sampledLaw hi hx q).map T = K13.jointInput x₀ q := by
    rw [exploredAt_law]; unfold K13.jointInput; rw [P1602.sameInput_field hi hx₀ hx s1 .marks (by decide)]
  have eS : (sampledLaw hi hy q).map S = K13.jointInput x₀ q := by
    rw [exploredAt_law]; unfold K13.jointInput; rw [P1602.sameInput_field hi hx₀ hy s2 .marks (by decide)]
  have f1 := fun m n => (hΔ m n).1.finite
  -- samples with explorations
  let Γ : ℕ → ℕ → Measure (Sampled Ω × Sampled Ω') := fun m n => lift (sampledLaw hi hx q) (sampledLaw hi hy q) T S (Δ m n)
  have g1 : ∀ m n, (Γ m n).map Prod.fst ≪ sampledLaw hi hx q := fun m n => lift_fst hT (by rw [eT]; exact (hΔ m n).1.left)
  have g2 : ∀ m n, (Γ m n).map Prod.snd ≪ sampledLaw hi hy q := fun m n => lift_snd hS (by rw [eS]; exact (hΔ m n).1.right)
  have g3 : ∀ m n, (Γ m n).map (Prod.map T S) = Δ m n := fun m n => lift_map hT hS (by rw [eT]; exact (hΔ m n).1.left) (by rw [eS]; exact (hΔ m n).1.right)
  have g4 : ∀ m, sampledLaw hi hx q ≪ Measure.sum fun n => (Γ m n).map Prod.fst := fun m => lift_reaches hT (by rw [eT]; exact hc m)
  have g5 : ∀ m n, ∀ᵐ z ∂Γ m n, R m (T z.1).1 (S z.2).1 ∧ A (T z.1) (S z.2) := fun m n =>
    ae_of_ae_map (f := Prod.map T S) (p := fun r => R m r.1.1 r.2.1 ∧ A r.1 r.2) (hT.prodMap hS).aemeasurable (by rw [g3]; exact (hΔ m n).2)
  have g6 : ∀ m n, ∀ᵐ z ∂Γ m n, T z.1 = (fieldInput x z.1.1,z.1.2) := fun m n => by
    have h := ae_of_ae_map (μ := sampledLaw hi hx q) measurable_fst.aemeasurable (by rw [sampledLaw_fst]; exact inputAt_ae hi hx)
    exact (ae_of_ae_map measurable_fst.aemeasurable ((g1 m n).ae_le h)).mono fun z hz => Prod.ext hz rfl
  have g7 : ∀ m n, ∀ᵐ z ∂Γ m n, S z.2 = (fieldInput y z.2.1,z.2.2) := fun m n => by
    have h := ae_of_ae_map (μ := sampledLaw hi hy q) measurable_fst.aemeasurable (by rw [sampledLaw_fst]; exact inputAt_ae hi hy)
    exact (ae_of_ae_map measurable_snd.aemeasurable ((g2 m n).ae_le h)).mono fun z hz => Prod.ext hz rfl
  -- forget the explorations, add marks and charts, bring the explorations back
  let π : (Sampled Ω × Sampled Ω') → (Ω × S10.WallSample) × (Ω' × S10.WallSample) := fun z => (z.1.1,z.2.1)
  have hπ : Measurable π := measurable_fst.fst.prodMk measurable_snd.fst
  have c1 : ∀ m n, Couples (surfaceLaw .marks x) (surfaceLaw .marks y) ((Γ m n).map π) := fun m n => by
    refine ⟨inferInstance,?_,?_⟩
    · have := (g1 m n).map (measurable_fst (α := Ω × S10.WallSample) (β := Data))
      rw [sampledLaw_fst, Measure.map_map measurable_fst measurable_fst] at this
      rwa [Measure.map_map measurable_fst hπ]
    · have := (g2 m n).map (measurable_fst (α := Ω' × S10.WallSample) (β := Data))
      rw [sampledLaw_fst, Measure.map_map measurable_fst measurable_snd] at this
      rwa [Measure.map_map measurable_snd hπ]
  have c2 : ∀ m n, ∀ᵐ r ∂(Γ m n).map π, R m (fieldInput x r.1) (fieldInput y r.2) := fun m n =>
    P192.ae_map_push (P := fun r => R m (fieldInput x r.1) (fieldInput y r.2)) hπ (by
      filter_upwards [g5 m n,g6 m n,g7 m n] with z a b c
      have := a.1
      rw [b, c] at this
      exact this)
  choose Λ l1 l2 l3 l4 using fun e m n => hL e m _ (c1 m n) (c2 m n)
  have fΛ := fun e m n => (l1 e m n).finite
  choose M m1 m2 m3 m4 m5 using fun e m n => glue (Γ m n) (Λ e m n) hπ samples_measurable (l2 e m n)
  let B : LocalChartType → ℕ → Set ((Ω × S10.WallSample) × (Ω' × S10.WallSample)) := fun e m => {r | mosaicMarkLaw {u | (r.1.1,u) ∈ E e m} ≠ 0}
  have hB₀ : ∀ e m, MeasurableSet {ω : Ω | mosaicMarkLaw {u | (ω,u) ∈ E e m} ≠ 0} := fun e m =>
    ((measurable_measure_prodMk_left (hE e m) : Measurable fun ω : Ω => mosaicMarkLaw (Prod.mk ω ⁻¹' E e m)) (measurableSet_singleton 0)).compl
  have hB : ∀ e m, MeasurableSet (B e m) := fun e m => (measurable_fst.fst : Measurable fun r : (Ω × S10.WallSample) × (Ω' × S10.WallSample) => r.1.1) (hB₀ e m)
  let N : (LocalChartType × ℕ × ℕ) → Measure ((Pt Ω × Pt Ω') × (Sampled Ω × Sampled Ω')) := fun k => M k.1 k.2.1 k.2.2
  have fN : ∀ k, IsFiniteMeasure (N k) := fun k => m1 _ _ _
  let rd : ((Pt Ω × Pt Ω') × (Sampled Ω × Sampled Ω')) → (Pt Ω × Data) × (Pt Ω' × Data) := fun w => ((w.1.1,w.2.1.2),(w.1.2,w.2.2.2))
  have hrd : Measurable rd := by fun_prop
  -- reaching
  have reach : K13.jointInput x₀ q ≪ (Measure.sum N).map fun w : ((Pt Ω × Pt Ω') × (Sampled Ω × Sampled Ω')) => T w.2.1 := by
    have hTw : Measurable fun w : ((Pt Ω × Pt Ω') × (Sampled Ω × Sampled Ω')) => T w.2.1 := hT.comp measurable_snd.fst
    refine Measure.AbsolutelyContinuous.mk fun C hC h0 => ?_
    rw [Measure.map_apply hTw hC, Measure.sum_apply_eq_zero' (hTw hC)] at h0
    have a1 : ∀ e m n, ∀ᵐ z ∂Γ m n, π z ∈ B e m → T z.1 ∉ C := fun e m n => by
      refine (ae_restrict_iff' (hπ (hB e m))).1 ((m5 e m n (B e m) (hB e m) (l3 e m n)).ae_le ?_)
      have hm : MeasurableSet {z : (Sampled Ω × Sampled Ω') | T z.1 ∉ C} := ((hT.comp measurable_fst) hC).compl
      exact (ae_map_iff measurable_snd.aemeasurable hm).2 (measure_eq_zero_iff_ae_notMem.1 (h0 (e,m,n)))
    have a2 : ∀ e m, ∀ᵐ w ∂sampledLaw hi hx q, mosaicMarkLaw {u | (w.1.1,u) ∈ E e m} ≠ 0 → T w ∉ C := fun e m => by
      have hm : MeasurableSet {w : Sampled Ω | mosaicMarkLaw {u | (w.1.1,u) ∈ E e m} ≠ 0 → T w ∉ C} :=
        MeasurableSet.imp ((measurable_fst.fst : Measurable fun w : Sampled Ω => w.1.1) (hB₀ e m)) (hT hC).compl
      exact (g4 m).ae_le (Measure.ae_sum_iff.2 fun n => (ae_map_iff measurable_fst.aemeasurable hm).2 (a1 e m n))
    have a3 : ∀ᵐ w ∂sampledLaw hi hx q, ∃ e m, mosaicMarkLaw {u | (w.1.1,u) ∈ E e m} ≠ 0 := by
      have h := cE
      rw [← (hi _ _ x hx .marks (by decide)).2.1] at h
      have h' := ae_of_ae_map measurable_fst.aemeasurable h
      rw [← sampledLaw_fst hi hx q] at h'
      exact ae_of_ae_map measurable_fst.aemeasurable h'
    rw [← eT, Measure.map_apply hT hC]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [ae_all_iff.2 fun e => ae_all_iff.2 fun m => a2 e m,a3] with w h1 ⟨e,m,h2⟩ using h1 e m h2
  have hne : NeZero (Measure.sum N) := ⟨fun h => by
    rw [h, Measure.map_zero] at reach
    exact IsProbabilityMeasure.ne_zero (K13.jointInput x₀ q) (Measure.absolutelyContinuous_zero_iff.1 reach)⟩
  let Q := (Measure.sum N).toFinite
  have q1 : Q ≪ Measure.sum N := toFinite_absolutelyContinuous _
  have q2 : Measure.sum N ≪ Q := absolutelyContinuous_toFinite _
  have iQ : IsProbabilityMeasure Q := inferInstance
  have allN : ∀ {p : ((Pt Ω × Pt Ω') × (Sampled Ω × Sampled Ω')) → Prop}, (∀ e m n, ∀ᵐ w ∂M e m n, p w) → ∀ᵐ w ∂Q, p w := fun h => q1.ae_le (Measure.ae_sum_iff.2 fun k => h _ _ _)
  have toΓ : ∀ {p : (Sampled Ω × Sampled Ω') → Prop}, (∀ m n, ∀ᵐ z ∂Γ m n, p z) → ∀ᵐ w ∂Q, p w.2 := fun h =>
    allN fun e m n => ae_of_ae_map measurable_snd.aemeasurable ((m3 e m n).ae_le (h m n))
  have toΛ : ∀ {p : Pt Ω × Pt Ω' → Prop}, (∀ e m n, ∀ᵐ z ∂Λ e m n, p z) → ∀ᵐ w ∂Q, p w.1 := fun h =>
    allN fun e m n => ae_of_ae_map measurable_fst.aemeasurable (by rw [m2]; exact h e m n)
  have same : ∀ᵐ w ∂Q, samples w.1 = π w.2 := allN m4
  -- the explored inputs of the points
  have e1 : ∀ᵐ w ∂Q, T w.2.1 = (ptInput x w.1.1,w.2.1.2) := by
    filter_upwards [toΓ g6,same] with w a b
    rw [a, ← show w.1.1.1 = w.2.1.1 from congrArg Prod.fst b]; rfl
  have e2 : ∀ᵐ w ∂Q, S w.2.2 = (ptInput y w.1.2,w.2.2.2) := by
    filter_upwards [toΓ g7,same] with w a b
    rw [a, ← show w.1.2.1 = w.2.2.1 from congrArg Prod.snd b]; rfl
  have mT : Measurable fun w : ((Pt Ω × Pt Ω') × (Sampled Ω × Sampled Ω')) => T w.2.1 := hT.comp measurable_snd.fst
  have mS : Measurable fun w : ((Pt Ω × Pt Ω') × (Sampled Ω × Sampled Ω')) => S w.2.2 := hS.comp measurable_snd.snd
  -- the readings of the new law are those of Q
  have r1 : (Q.map rd).map (fun r => (ptInput x r.1.1,r.1.2)) = Q.map fun w => T w.2.1 := by
    have hX := (hi _ _ x hx .marks (by decide)).2.2.1
    have hq' : Measure.QuasiMeasurePreserving (fun r : (Pt Ω × Data) × (Pt Ω' × Data) => r.1.1.1) (Q.map rd) (surfaceLaw .marks x) := by
      refine ⟨measurable_fst.fst.fst,Measure.AbsolutelyContinuous.mk fun C hC h0 => ?_⟩
      rw [Measure.map_map measurable_fst.fst.fst hrd, Measure.map_apply (measurable_fst.fst.fst.comp hrd) hC]
      refine measure_eq_zero_iff_ae_notMem.2 (toΛ (p := fun p => p.1.1 ∉ C) fun e m n => ?_)
      have h1 := ((l1 e m n).left.map (measurable_fst (α := Ω × S10.WallSample) (β := MosaicMarks))).trans (fst_ac x)
      exact ae_of_ae_map measurable_fst.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable (h1.ae_le (measure_eq_zero_iff_ae_notMem.1 h0)))
    have am : AEMeasurable (fun r : (Pt Ω × Data) × (Pt Ω' × Data) => ((ptInput x r.1.1,r.1.2) : Full)) (Q.map rd) :=
      (hX.comp_quasiMeasurePreserving hq').prodMk measurable_fst.snd.aemeasurable
    rw [AEMeasurable.map_map_of_aemeasurable am hrd.aemeasurable]
    exact Measure.map_congr (e1.mono fun w hw => hw.symm)
  have r2 : (Q.map rd).map (fun r => (ptInput y r.2.1,r.2.2)) = Q.map fun w => S w.2.2 := by
    have hY := (hi _ _ y hy .marks (by decide)).2.2.1
    have hq' : Measure.QuasiMeasurePreserving (fun r : (Pt Ω × Data) × (Pt Ω' × Data) => r.2.1.1) (Q.map rd) (surfaceLaw .marks y) := by
      refine ⟨measurable_snd.fst.fst,Measure.AbsolutelyContinuous.mk fun C hC h0 => ?_⟩
      rw [Measure.map_map measurable_snd.fst.fst hrd, Measure.map_apply (measurable_snd.fst.fst.comp hrd) hC]
      refine measure_eq_zero_iff_ae_notMem.2 (toΛ (p := fun p => p.2.1 ∉ C) fun e m n => ?_)
      have h1 := ((l1 e m n).right.map (measurable_fst (α := Ω' × S10.WallSample) (β := MosaicMarks))).trans (fst_ac y)
      exact ae_of_ae_map measurable_snd.aemeasurable (ae_of_ae_map measurable_fst.aemeasurable (h1.ae_le (measure_eq_zero_iff_ae_notMem.1 h0)))
    have am : AEMeasurable (fun r : (Pt Ω × Data) × (Pt Ω' × Data) => ((ptInput y r.2.1,r.2.2) : Full)) (Q.map rd) :=
      (hY.comp_quasiMeasurePreserving hq').prodMk measurable_snd.snd.aemeasurable
    rw [AEMeasurable.map_map_of_aemeasurable am hrd.aemeasurable]
    exact Measure.map_congr (e2.mono fun w hw => hw.symm)
  refine ⟨Q.map rd,(Measure.isProbabilityMeasure_map_iff hrd.aemeasurable).2 iQ,?_,?_,?_,?_,?_,?_⟩
  · rw [Measure.map_map measurable_fst.fst hrd]
    refine Measure.AbsolutelyContinuous.mk fun C hC h0 => ?_
    rw [Measure.map_apply (measurable_fst.fst.comp hrd) hC]
    exact measure_eq_zero_iff_ae_notMem.2 (toΛ (p := fun p => p.1 ∉ C) fun e m n =>
      ae_of_ae_map measurable_fst.aemeasurable ((l1 e m n).left.ae_le (measure_eq_zero_iff_ae_notMem.1 h0)))
  · rw [Measure.map_map measurable_snd.fst hrd]
    refine Measure.AbsolutelyContinuous.mk fun C hC h0 => ?_
    rw [Measure.map_apply (measurable_snd.fst.comp hrd) hC]
    exact measure_eq_zero_iff_ae_notMem.2 (toΛ (p := fun p => p.2 ∉ C) fun e m n =>
      ae_of_ae_map measurable_snd.aemeasurable ((l1 e m n).right.ae_le (measure_eq_zero_iff_ae_notMem.1 h0)))
  · rw [r1]
    exact reach.trans (q2.map mT)
  · rw [r1, ← eT]
    refine Measure.AbsolutelyContinuous.mk fun C hC h0 => ?_
    rw [Measure.map_apply mT hC]
    rw [Measure.map_apply hT hC] at h0
    exact measure_eq_zero_iff_ae_notMem.2 (toΓ (p := fun z => T z.1 ∉ C) fun m n =>
      ae_of_ae_map measurable_fst.aemeasurable ((g1 m n).ae_le (measure_eq_zero_iff_ae_notMem.1 h0)))
  · rw [r2, ← eS]
    refine Measure.AbsolutelyContinuous.mk fun C hC h0 => ?_
    rw [Measure.map_apply mS hC]
    rw [Measure.map_apply hS hC] at h0
    exact measure_eq_zero_iff_ae_notMem.2 (toΓ (p := fun z => S z.2 ∉ C) fun m n =>
      ae_of_ae_map measurable_snd.aemeasurable ((g2 m n).ae_le (measure_eq_zero_iff_ae_notMem.1 h0)))
  · refine P192.ae_map_push (P := fun r : (Pt Ω × Data) × (Pt Ω' × Data) => A (ptInput x r.1.1,r.1.2) (ptInput y r.2.1,r.2.2) ∧ F (r.1.1,r.2.1)) hrd ?_
    filter_upwards [toΓ (p := fun z => A (T z.1) (S z.2)) fun m n => (g5 m n).mono fun z hz => hz.2,toΛ l4,e1,e2] with w a b c d
    rw [c, d] at a
    exact ⟨a,b⟩

end CriticalFK.P1899
#print axioms CriticalFK.P1899.assemble
