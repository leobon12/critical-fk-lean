import CriticalFK.P1305Ext

/-! P1305: the new noise in `D` is fresh on the exterior events of the counted sample, and also on
their traces on the event that `D` lies well inside the selected cell. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1305
open S10 P801 P1080 P202 P1171 P1180 P206 P1306 P1304
open P1081 (countedKernel)

/-- The character of the lift. -/
def chL (φ : PlaneTest) (x : AuxiliaryField × S10.Wall) : ℂ := cis (liftAtWall x.1 x.2 φ)

/-- The character of the kept part with a fresh Gaussian. -/
def chR {D : Window} (P : AuxiliaryProjection D) (φ : PlaneTest) (x : AuxiliaryField × S10.Wall) : ℂ :=
  charGaussian ((liftAtWall x.1 x.2 - P.map (liftAtWall x.1 x.2)) φ) (greenCov (points D) φ φ)

/-- What holds at almost every counted wall with `D` well inside its side `t`. -/
def Fit (D : Window) (t : Side) (x : AuxiliaryField × S10.Wall) : Prop :=
  x.2.Valid ∧ closure (points D) ⊆ points (sw t x.2) ∧ LiftAtWall x.1 x.2 (liftAtWall x.1 x.2)

section
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {π : X → AuxiliaryField × S10.Wall}

theorem chL_aesm (hl : AEMeasurable (fun x => liftAtWall (π x).1 (π x).2) μ) (φ : PlaneTest) :
    AEStronglyMeasurable (fun x => chL φ (π x)) μ :=
  ((measurable_cis φ).comp_aemeasurable hl).aestronglyMeasurable

theorem chR_aesm {D : Window} (P : AuxiliaryProjection D)
    (hl : AEMeasurable (fun x => liftAtWall (π x).1 (π x).2) μ) (φ : PlaneTest) :
    AEStronglyMeasurable (fun x => chR P φ (π x)) μ := by
  have h1 : Measurable fun T : PlaneField => (T - P.map T) φ :=
    (LQGMetric.measurable_distOn_apply φ).sub
      ((LQGMetric.measurable_distOn_apply φ).comp P.measurable)
  have h2 : Continuous fun m : ℝ => charGaussian m (greenCov (points D) φ φ) := by
    unfold charGaussian; fun_prop
  exact ((h2.measurable.comp h1).comp_aemeasurable hl).aestronglyMeasurable

/-- Integrals over a trace, read on the record. -/
theorem set_transfer {Ω : Type} [MeasurableSpace Ω] {Λ : Measure Ω} {G : Set Ω} (hG : MeasurableSet G)
    {q : Ω → X} (hq : Measurable q) {A : Set Ω} {C : Set X}
    (h : ∀ᵐ y ∂Λ.restrict G, (y ∈ A ↔ q y ∈ C)) (hC : NullMeasurableSet C ((Λ.restrict G).map q))
    {f : X → ℂ} (hf : AEStronglyMeasurable f ((Λ.restrict G).map q)) :
    ∫ y in A ∩ G, f (q y) ∂Λ = ∫ x in C, f x ∂(Λ.restrict G).map q := by
  have h' : A =ᵐ[Λ.restrict G] q ⁻¹' C := h.mono fun y hy => propext hy
  have hC' : NullMeasurableSet (q ⁻¹' C) (Λ.restrict G) :=
    hC.preimage ⟨hq, Measure.AbsolutelyContinuous.rfl⟩
  rw [← Measure.restrict_restrict' hG, Measure.restrict_congr_set h', ← integral_indicator₀ hC,
    integral_map hq.aemeasurable (hf.indicator₀ hC), ← integral_indicator₀ hC']
  rfl
end

section
variable {T : Type} [MeasurableSpace T] {D : Window} (P : AuxiliaryProjection D)
  {Γ : Measure (AuxiliaryField × T)} [SFinite Γ] {v : T → S10.Wall} {t : Side}
  (hm : (Γ.prod (noiseLaw P)).map (move P) = Γ)
  (hfst : ∀ A : AuxiliaryField → Prop, (∀ᵐ J ∂auxiliaryLaw, A J) → ∀ᵐ x ∂Γ, A x.1)
  (hfit : ∀ᵐ x ∂Γ, Fit D t (x.1, v x.2))
include hm hfst hfit

omit [SFinite Γ] in
theorem ae_lift_move : ∀ᵐ q ∂Γ.prod (noiseLaw P), liftAtWall (move P q).1 (v q.1.2) =
    (liftAtWall q.1.1 (v q.1.2) - P.map q.1.1.rep) + q.2 := by
  have a1 : ∀ᵐ q ∂Γ.prod (noiseLaw P), Fit D t (q.1.1, v q.1.2) :=
    Measure.quasiMeasurePreserving_fst.ae hfit
  have a2 : ∀ᵐ q ∂Γ.prod (noiseLaw P), Van D (P.map q.1.1.rep) :=
    Measure.quasiMeasurePreserving_fst.ae (hfst _ (ae_van_kept P))
  have a3 : ∀ᵐ q ∂Γ.prod (noiseLaw P), Van D q.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_van_noise P)
  have a4 : ∀ᵐ q ∂Γ.prod (noiseLaw P), Fit D t ((move P q).1, v (move P q).2) := by
    rw [← hm] at hfit
    exact ae_of_ae_map (measurable_moveMark P).aemeasurable hfit
  filter_upwards [a1, a2, a3, a4] with q b1 b2 b3 b4
  exact lift_redraw P b1.1 b1.2.1 b1.2.2 b4.2.2 b2 b3

/-- **The new noise is fresh on every event which does not notice it.** -/
theorem fresh_core (hN : AEMeasurable (fun x : AuxiliaryField × T => liftAtWall x.1 (v x.2)) Γ)
    {C : Set (AuxiliaryField × T)} (hC : NullMeasurableSet C Γ)
    (hi : ∀ᵐ q ∂Γ.prod (noiseLaw P), (move P q ∈ C ↔ q.1 ∈ C)) (φ : PlaneTest) :
    ∫ x in C, chL φ (x.1, v x.2) ∂Γ = ∫ x in C, chR P φ (x.1, v x.2) ∂Γ := by
  refine character_of_move P hm hC hi (N := fun x => liftAtWall x.1 (v x.2) φ)
    (r := fun x => (liftAtWall x.1 (v x.2) - P.map (liftAtWall x.1 (v x.2))) φ)
    ((LQGMetric.measurable_distOn_apply φ).comp_aemeasurable hN) φ ?_
  have a1 : ∀ᵐ q ∂Γ.prod (noiseLaw P), Fit D t (q.1.1, v q.1.2) :=
    Measure.quasiMeasurePreserving_fst.ae hfit
  filter_upwards [ae_lift_move P hm hfst hfit, a1] with q h1 h2 _
  obtain ⟨-, -, h3⟩ := lift_sub P h2.2.2.1
  show liftAtWall (move P q).1 (v q.1.2) φ = _
  rw [h1, h3]
  rfl
end

variable {p : Bool} {Q R : Measure WallSample} {K L : Kernel AuxiliaryField WallSystem}
  {N : Marked → PlaneField}

/-- The field and the outer wall. -/
def fw (y : Marked) : AuxiliaryField × S10.Wall := (y.1.1, y.2)

theorem measurable_fw : Measurable fw := measurable_fst.fst.prodMk measurable_snd

theorem map_fw (hP : Pair p Q R K L) :
    (pairMark K L).map fw = auxiliaryLaw.compProd (countedKernel L) := by
  have := hP.markovL
  rw [counted_intensity hP.eqR, ← map_pairMark hP,
    Measure.map_map (measurable_fst.fst.prodMk measurable_snd) measurable_outerPalm]
  rfl

/-- The samples with `D` well inside the marked side. -/
def Gd (D : Window) (t : Side) : Set Marked := {y | y.2 ∈ around D t}

theorem measurableSet_Gd {D : Window} (hD : Bornology.IsBounded (points D)) (t : Side) :
    MeasurableSet (Gd D t) := measurable_snd (measurableSet_around hD t)

theorem ae_fit (hF : S43.U6_1a) (hP : Pair p Q R K L) :
    ∀ᵐ y ∂pairMark K L, y.2.Valid ∧ LiftAtWall y.1.1 y.2 (liftAtWall y.1.1 y.2) := by
  have h3 := ae_outer hP (A := fun x => LiftAtWall x.1.1 x.2 (liftAtWall x.1.1 x.2))
    hP.prelimR.2.2.2.2.2.2.1
  filter_upwards [h3, outer_facts hF hP] with y c d
  exact ⟨valid_of d.1 d.2.1, c⟩

/-- **Freshness on exterior events.** -/
theorem fresh_single (hF : S43.U6_1a) (hP : Pair p Q R K L) (hN : Measurable N)
    (hNe : ∀ᵐ y ∂pairMark K L, N y = liftAtWall y.1.1 y.2) {D : Window}
    (hD : Bornology.IsBounded (points D)) (P : AuxiliaryProjection D) (t : Side) {A : Set Marked}
    (hA : MeasurableSet[sideExt t D N] A) (φ : PlaneTest) :
    ∫ y in A ∩ Gd D t, chL φ (fw y) ∂pairMark K L = ∫ y in A ∩ Gd D t, chR P φ (fw y) ∂pairMark K L := by
  have := hP.markovK
  have := hP.markovL
  have := sigmaFinite_mark hP
  let := marked_standardBorel
  let := P204.wall_measurableEq
  have := marked_nonempty
  have := P206.auxiliary_standardBorel
  have := P206.wall_standardBorel
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  obtain ⟨C, hC, hAC⟩ := exists_copy hNe hA
  have hG := measurableSet_Gd hD t
  set Γ := auxiliaryLaw.compProd ((countedKernel L).restrict (measurableSet_around hD t)) with hΓ
  have hmap : ((pairMark K L).restrict (Gd D t)).map fw = Γ := by
    rw [hΓ, P204.compProd_restrict_target, ← map_fw hP,
      Measure.restrict_map measurable_fw (measurable_snd (measurableSet_around hD t))]
    rfl
  obtain ⟨θ, hθ, hread⟩ := counted_reads hP.prelimR (small_loops hF hP.prelimR hP.gibbsR) hP.eqR hD P t
  have hm : (Γ.prod (noiseLaw P)).map (move P) = Γ := map_move P hread
  have hfst : ∀ A : AuxiliaryField → Prop, (∀ᵐ J ∂auxiliaryLaw, A J) → ∀ᵐ x ∂Γ, A x.1 :=
    fun A h => ae_fst_compProd h
  have hfit : ∀ᵐ x ∂Γ, Fit D t (x.1, id x.2) := by
    rw [← hmap]
    refine Lib.N22_1.ae_map_pred_source_sigmaFinite measurable_fw ?_
    filter_upwards [ae_restrict_of_ae (ae_fit hF hP), ae_restrict_mem hG] with y h1 h2
    exact ⟨h1.1, h2, h1.2⟩
  have hl : AEMeasurable (fun x : AuxiliaryField × S10.Wall => liftAtWall x.1 (id x.2)) Γ := by
    rw [← hmap]
    refine P205.aem_descend measurable_fw (hN.aemeasurable.congr ?_)
    exact ae_restrict_of_ae hNe
  have hnull : NullMeasurableSet C Γ := null_ext measurable_id (hfit.mono fun _ h => h.1) hl hC
  have hinv := ext_inv P (v := id) hfst (ae_lift_move P hm hfst hfit) hC
  have key := fresh_core P hm hfst hfit hl hnull hinv φ
  have hnull' := hnull
  have h1 : AEStronglyMeasurable (chL φ) Γ := chL_aesm (π := id) hl φ
  have h2 : AEStronglyMeasurable (chR P φ) Γ := chR_aesm (π := id) P hl φ
  rw [← hmap] at hnull' h1 h2
  rw [set_transfer hG measurable_fw (ae_restrict_of_ae hAC) hnull' h1,
    set_transfer hG measurable_fw (ae_restrict_of_ae hAC) hnull' h2, hmap]
  exact key

theorem aem_triple (hP : Pair p Q R K L) (hN : Measurable N)
    (hNe : ∀ᵐ y ∂pairMark K L, N y = liftAtWall y.1.1 y.2) :
    AEMeasurable (fun x : Triple => liftAtWall x.1 x.2.2) (pairInt K L) := by
  have := hP.markovK
  have := hP.markovL
  have := sigmaFinite_mark hP
  let := marked_standardBorel
  let := P204.wall_measurableEq
  have := marked_nonempty
  have := P206.auxiliary_standardBorel
  have := P206.wall_standardBorel
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  rw [pairInt_eq, aemeasurable_sum_measure_iff]
  intro n
  exact P205.aem_descend (measurable_tri n) (hN.aemeasurable.congr (ae_restrict_of_ae hNe))

/-- **Freshness on the traces of exterior events on the event of the cell.** -/
theorem fresh_pair (hF : S43.U6_1a) (hP : Pair p Q R K L) (i : Idx) (hN : Measurable N)
    (hNe : ∀ᵐ y ∂pairMark K L, N y = liftAtWall y.1.1 y.2) {E : Marked → Window} (hE : Measurable E)
    (hEe : ∀ᵐ y ∂pairMark K L, E y = selCell i y) {D : Window}
    (hD : Bornology.IsBounded (points D)) (hne : (points D).Nonempty) (P : AuxiliaryProjection D)
    {A : Set Marked} (hA : MeasurableSet[sideExt i.1 D N] A) (φ : PlaneTest) :
    ∫ y in A ∩ (below D E ∩ Gd D i.1), chL φ (fw y) ∂pairMark K L =
      ∫ y in A ∩ (below D E ∩ Gd D i.1), chR P φ (fw y) ∂pairMark K L := by
  have := hP.markovK
  have := hP.markovL
  have := sigmaFinite_mark hP
  let := marked_standardBorel
  let := P204.wall_measurableEq
  have := marked_nonempty
  have := P206.auxiliary_standardBorel
  have := P206.wall_standardBorel
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  obtain ⟨φ₁, hφ₁⟩ := P205.exists_unit
  let B : Set (S10.Wall × Window) := {b | closure (points D) ⊆ points b.2 ∧ b.1 ∈ around D i.1}
  have hB : MeasurableSet B := (measurable_snd (MoT.S05M2.meas_sub hD.isCompact_closure)).inter
    (measurable_fst (measurableSet_around hD i.1))
  obtain ⟨hnull, r, hr, hmap, hread⟩ := exists_readout hF hP hφ₁ i hE hEe hB
    fun y hy => hne.mono (subset_closure.trans hy.1)
  set H := Sel φ₁ i B with hH
  have hG : MeasurableSet (below D E ∩ Gd D i.1) := (measurable_snd.prodMk hE) hB
  obtain ⟨C, hC, hAC⟩ := exists_copy hNe hA
  let pr : Triple → AuxiliaryField × S10.Wall := fun x => (x.1, x.2.2)
  have hpr : Measurable pr := measurable_fst.prodMk measurable_snd.snd
  let S : Set Triple := Prod.snd ⁻¹' (around D i.2.1 ×ˢ around D i.1)
  have hSm : MeasurableSet S :=
    measurable_snd ((measurableSet_around hD i.2.1).prod (measurableSet_around hD i.1))
  let κ' : Kernel AuxiliaryField (S10.Wall × S10.Wall) :=
    (countedKernel K).restrict (measurableSet_around hD i.2.1) ×ₖ
      (countedKernel L).restrict (measurableSet_around hD i.1)
  have hκ' : κ' = (countedKernel K ×ₖ countedKernel L).restrict
      ((measurableSet_around hD i.2.1).prod (measurableSet_around hD i.1)) := by
    ext1 J
    rw [Kernel.prod_apply, Kernel.restrict_apply, Kernel.restrict_apply, Kernel.restrict_apply,
      Kernel.prod_apply, Measure.prod_restrict]
  set Γ := auxiliaryLaw.compProd κ' with hΓ
  have hΓS : Γ = (pairInt K L).restrict S := by
    rw [hΓ, hκ', P204.compProd_restrict_target]; rfl
  have hle : Γ ≤ pairInt K L := by rw [hΓS]; exact Measure.restrict_le_self
  have hHS : H ⊆ S := fun x hx => ⟨hx.2.1, hx.2.2⟩
  have hΓH : Γ.restrict H = (pairInt K L).restrict H := by
    rw [hΓS, Measure.restrict_restrict_of_subset hHS]
  obtain ⟨θ₁, hθ₁, h1⟩ := counted_reads hP.prelimQ (small_loops hF hP.prelimQ hP.gibbsQ) hP.eqQ hD P i.2.1
  obtain ⟨θ₂, hθ₂, h2⟩ := counted_reads hP.prelimR (small_loops hF hP.prelimR hP.gibbsR) hP.eqR hD P i.1
  have hm : (Γ.prod (noiseLaw P)).map (move P) = Γ := map_move P (θ := θ₁ ×ₖ θ₂) (by
    filter_upwards [h1, h2] with J h1 h2
    rw [Kernel.prod_apply, h1, h2, Kernel.prod_apply])
  have hfst : ∀ A : AuxiliaryField → Prop, (∀ᵐ J ∂auxiliaryLaw, A J) → ∀ᵐ x ∂Γ, A x.1 :=
    fun A h => ae_fst_compProd h
  have hnice : ∀ᵐ x ∂Γ, Nice i.2.1 φ x := ae_mono hle (ae_nice hF hP i.2.1 φ)
  have hS : ∀ᵐ x ∂Γ, x ∈ S := by rw [hΓS]; exact ae_restrict_mem hSm
  have hfit : ∀ᵐ x ∂Γ, Fit D i.1 (x.1, x.2.2) := by
    filter_upwards [hnice, hS] with x a b
    exact ⟨a.outer, b.2, a.outerLift⟩
  have hl : AEMeasurable (fun x : Triple => liftAtWall x.1 x.2.2) Γ :=
    (aem_triple hP hN hNe).mono_measure hle
  have hCn : NullMeasurableSet (pr ⁻¹' C) Γ := null_ext hpr (hfit.mono fun _ h => h.1) hl hC
  have hHn : NullMeasurableSet H Γ := hnull.mono hle
  have hinv := ext_inv P (v := Prod.snd) hfst (ae_lift_move P (v := Prod.snd) hm hfst hfit) hC
  have hinvH : ∀ᵐ q ∂Γ.prod (noiseLaw P), (move P q ∈ H ↔ q.1 ∈ H) := by
    have a1 : ∀ᵐ q ∂Γ.prod (noiseLaw P), Nice i.2.1 φ q.1 ∧ q.1 ∈ S :=
      Measure.quasiMeasurePreserving_fst.ae (hnice.and hS)
    have a2 : ∀ᵐ q ∂Γ.prod (noiseLaw P), Van D (P.map q.1.1.rep) :=
      Measure.quasiMeasurePreserving_fst.ae (hfst _ (ae_van_kept P))
    have a3 : ∀ᵐ q ∂Γ.prod (noiseLaw P), Van D q.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_van_noise P)
    have a4 : ∀ᵐ q ∂Γ.prod (noiseLaw P), Nice i.2.1 φ (move P q) := by
      have h := hnice
      rw [← hm] at h
      exact ae_of_ae_map (measurable_moveMark P).aemeasurable h
    filter_upwards [a1, a2, a3, a4] with q b1 b2 b3 b4
    obtain ⟨x, z⟩ := q
    by_cases hx : sw i.2.1 x.2.1 ≤ sw i.1 x.2.2
    · exact (redraw_point (φ₁ := φ₁) (B := B) P b1.1 b4 b2 b3 b1.2.1 hx).1
    · exact ⟨fun h => (hx h.1.2.1).elim, fun h => (hx h.1.2.1).elim⟩
  have key := fresh_core P (v := Prod.snd) hm hfst hfit hl (hCn.inter hHn) (by
    filter_upwards [hinv, hinvH] with q a b
    exact and_congr a b) φ
  -- read on the counted sample
  have hmapH : ((pairMark K L).restrict (below D E ∩ Gd D i.1)).map r = Γ.restrict H := by
    rw [hΓH]; exact hmap
  have hlH := hl.mono_measure (Measure.restrict_le_self (s := H))
  have tr : ∀ f : AuxiliaryField × S10.Wall → ℂ,
      AEStronglyMeasurable (fun x => f (pr x)) (Γ.restrict H) →
      ∫ y in A ∩ (below D E ∩ Gd D i.1), f (fw y) ∂pairMark K L =
        ∫ x in pr ⁻¹' C ∩ H, f (pr x) ∂Γ := by
    intro f hf
    have hr' : ∀ᵐ y ∂(pairMark K L).restrict (below D E ∩ Gd D i.1), pr (r y) = fw y := by
      filter_upwards [hread] with y hy
      exact Prod.ext hy.1 hy.2.1
    have e1 : ∫ y in A ∩ (below D E ∩ Gd D i.1), f (fw y) ∂pairMark K L =
        ∫ y in A ∩ (below D E ∩ Gd D i.1), f (pr (r y)) ∂pairMark K L := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right hr'] with y hy
      rw [hy]
    rw [e1, set_transfer (f := fun x => f (pr x)) hG hr (C := pr ⁻¹' C) ?_ ?_ (by rw [hmapH]; exact hf),
      hmapH, Measure.restrict_restrict₀' hHn]
    · filter_upwards [hr', ae_restrict_of_ae hAC] with y h1 h2
      rw [h2]
      show fw y ∈ C ↔ pr (r y) ∈ C
      rw [h1]
    · rw [hmapH]; exact hCn.mono Measure.restrict_le_self
  rw [tr _ (chL_aesm (π := pr) hlH φ), tr _ (chR_aesm (π := pr) P hlH φ)]
  exact key

end CriticalFK.P1305
