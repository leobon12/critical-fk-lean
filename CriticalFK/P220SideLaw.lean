import CriticalFK.P211Transfer
import CriticalFK.P202Infinity
import CriticalFK.P202Layers
import CriticalFK.P202Lift
import CriticalFK.P205Lift
import CriticalFK.P209Single
import CriticalFK.P220Interception

/-! The layer on a side of a wall: almost surely, for all walls which miss infinity, the
layer is bounded and nowhere dense in the side. The two facts hold in every fixed Dirichlet
window; the Palm law of the side field carries them to the random window. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open LQGMetric
open scoped ENNReal
namespace CriticalFK.P220
open S10 P209 P202

/-- What is wanted from the layer `A` in the window `V`. -/
def Thin (V : Window) (A : Layer) : Prop :=
  Bornology.IsBounded A.trace ∧
    ∀ i, (qBall i ∩ points V).Nonempty → (qBall i ∩ points (offL V A)).Nonempty

theorem measurable_layer_bounded : MeasurableSet {A : Layer | Bornology.IsBounded A.trace} := by
  have e : {A : Layer | Bornology.IsBounded A.trace} =
      ⋃ n : ℕ, {A : Layer | (A.trace ∩ (closedBall 0 (n : ℝ))ᶜ).Nonempty}ᶜ := by
    ext A
    simp only [mem_iUnion, mem_compl_iff, mem_ofPred_eq, not_nonempty_iff_eq_empty,
      ← disjoint_iff_inter_eq_empty, disjoint_compl_right_iff_subset]
    constructor
    · intro h
      obtain ⟨R, hR⟩ := h.subset_closedBall 0
      obtain ⟨n, hn⟩ := exists_nat_ge R
      exact ⟨n, hR.trans (closedBall_subset_closedBall hn)⟩
    · rintro ⟨n, hn⟩; exact isBounded_closedBall.subset hn
  rw [e]
  exact MeasurableSet.iUnion fun n => (measurable_layer_hit isClosed_closedBall.isOpen_compl).compl

theorem measurable_thin : MeasurableSet {p : Window × Layer | Thin p.1 p.2} := by
  have h1 : MeasurableSet {p : Window × Layer | Bornology.IsBounded p.2.trace} :=
    measurable_snd measurable_layer_bounded
  have h2 : ∀ i, MeasurableSet {p : Window × Layer | (qBall i ∩ points p.1).Nonempty →
      (qBall i ∩ points (offL p.1 p.2)).Nonempty} := fun i =>
    (measurable_fst (meas_hit_window (O := qBall i) isOpen_ball)).imp
      (measurable_offL (meas_hit_window (O := qBall i) isOpen_ball))
  have e : {p : Window × Layer | Thin p.1 p.2} = {p | Bornology.IsBounded p.2.trace} ∩
      ⋂ i, {p : Window × Layer | (qBall i ∩ points p.1).Nonempty →
        (qBall i ∩ points (offL p.1 p.2)).Nonempty} := by
    ext p; simp [Thin]
  rw [e]
  exact h1.inter (MeasurableSet.iInter h2)

/-- In a fixed window. -/
theorem fixed_thin (h1 : U6_1a) {V : Window} (hV : IsDirichletDomain V) (c : ℝ) :
    ∀ᵐ h ∂gffLaw V (fun _ => c), Thin V (tv V c h) := by
  have hC := pair_coupling h1 hV c
  have hm := (tv_map h1 hV c).1
  have h2 := ae_of_ae_map (measurable_id.prodMk hm).aemeasurable (ae_bounded_trace hV hC)
  have h3 := ae_of_ae_map (measurable_id.prodMk hm).aemeasurable hC.2.2.1
  filter_upwards [h2, h3] with h h2 h3
  refine ⟨h2, fun i hne => ?_⟩
  by_contra hcon
  have hsub : qBall i ∩ points V ⊆ (tv V c h).trace ∩ points V := fun w hw => by
    refine ⟨?_, hw.2⟩
    by_contra hwt
    exact hcon ⟨w, hw.1, by rw [points_offL]; exact ⟨hw.2, hwt⟩⟩
  exact ((isOpen_ball.inter V.isOpen).measure_pos volume hne).ne'
    (measure_mono_null hsub h3.2.1)

theorem adm_compl_ball (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ZBAdmissible (win (closedBall c r)ᶜ) := by
  refine Lib.N22_1.zbAdmissible_of_disjoint_ball (c := c) hr (disjoint_left.2 fun w hw hwB => ?_)
  exact interior_subset hw (ball_subset_closedBall hwB)

theorem sideWindow_dirichlet {W : Wall} (hW : W.Valid) (hp : pole ∉ W.loop.trace) (s : Side) :
    IsDirichletDomain (sideWindow W s) := by
  obtain ⟨B, hB, -⟩ := side_twoSides hW s
  obtain ⟨x, hx⟩ := hB.connA.nonempty
  obtain ⟨q, hq⟩ : ∃ q, pt q ∈ W.side s := by
    cases x using OnePoint.rec with
    | infty =>
      obtain ⟨n, hn⟩ := exists_far hB.openA hx
      exact ⟨(n : ℂ), hn (by show (n : ℝ) ≤ ‖(n : ℂ)‖; simp)⟩
    | coe w => exact ⟨w, hx⟩
  have hqT : pt q ∉ W.loop.trace := disjoint_left.1 hB.disjA hq
  obtain ⟨c, hc⟩ := exists_traversal W.loop
  refine dirichlet_of_component (F := W.loop.trace) (P209.isClosed_trace _)
    (hc ▸ ⟨⟨_, curve_start_mem c⟩, trace_preconnected c⟩) (simple_trace_nontrivial hW.1) (K := pt ⁻¹' W.loop.trace)
    (fun z => Iff.rfl) (z0 := q) hqT ?_ (Or.inr hp)
  rw [sideWindow_eq hW hq]
  rfl

theorem measurable_datum (s : Side) : Measurable fun W : Wall => W.datum s :=
  (measurable_from_top (f := fun k : ℤ => sideHeight (integerHeight k) s)).comp measurable_level

/-- The record of the wall alone. -/
@[reducible] def wallPast : MeasurableSpace (Wall × PlaneField) := MeasurableSpace.comap Prod.fst inferInstance

/-- The walls of a finite piece whose side contains `q` and misses a ball. -/
theorem side_piece (h1 : U6_1a) (hb : U6_1b) (p : Bool) (s : Side) {E : Set Wall}
    (hE : MeasurableSet E) (hfin : wallCampbell (preliminaryLaw p) (Prod.snd ⁻¹' E) < ∞)
    {q c : ℂ} {r : ℝ} (hr : 0 < r) (hEq : ∀ W ∈ E, pt q ∈ W.side s) :
    ∀ᵐ x ∂wallCampbell (preliminaryLaw p), x.2 ∈ E →
      P39.componentWindow x.2.loop q ≤ win (closedBall c r)ᶜ → pole ∉ x.2.loop.trace →
      Thin (sideWindow x.2 s) (sideLayer x s) := by
  let _ := P206.wall_standardBorel
  let _ := P206.palm_standardBorel
  let _ : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn _
  set M := wallCampbell (preliminaryLaw p) with hM
  set U : Window := win (closedBall c r)ᶜ with hU
  have hUa : ZBAdmissible U := adm_compl_ball c hr
  have hEm : MeasurableSet (Prod.snd ⁻¹' E : Set PalmSample) := measurable_snd hE
  by_cases h0 : M (Prod.snd ⁻¹' E) = 0
  · have : ∀ᵐ x ∂M, x ∉ (Prod.snd ⁻¹' E : Set PalmSample) := measure_eq_zero_iff_ae_notMem.1 h0
    filter_upwards [this] with x hx h
    exact absurd h hx
  set L := (P205.wall_lift_aem hb p).mk _ with hL
  have hLm : Measurable L := (P205.wall_lift_aem hb p).measurable_mk
  have hLe : ∀ᵐ x ∂M, liftAtWall x.1.1 x.2 = L x := (P205.wall_lift_aem hb p).ae_eq_mk
  set a : ℝ≥0∞ := (M (Prod.snd ⁻¹' E))⁻¹ with ha
  have ha0 : a ≠ 0 := ENNReal.inv_ne_zero.2 hfin.ne
  set Q : Measure PalmSample := a • M.restrict (Prod.snd ⁻¹' E) with hQ
  have hQp : IsProbabilityMeasure Q := ⟨by
    rw [hQ, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, ha]
    exact ENNReal.inv_mul_cancel h0 hfin.ne⟩
  have hae : ∀ {R : PalmSample → Prop}, (∀ᵐ x ∂M, R x) → ∀ᵐ x ∂Q, R x := fun h =>
    Measure.ae_smul_measure (ae_restrict_of_ae h) a
  set f : PalmSample → Wall × PlaneField := fun x => (x.2, L x) with hf
  have hfm : Measurable f := measurable_snd.prodMk hLm
  have hne : Nonempty PalmSample := nonempty_of_isProbabilityMeasure Q
  set P : Measure (Wall × PlaneField) := Q.map f with hP
  have hPp : IsProbabilityMeasure P := ⟨by rw [hP, Measure.map_apply hfm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hvalid : ∀ᵐ x ∂M, x.2.Valid := (ae_valid hb p).mono fun x hx => hx.1
  -- the past is the wall
  have h𝒢 : ∀ {B : Set Wall}, MeasurableSet B → MeasurableSet[wallPast] (Prod.fst ⁻¹' B) :=
    fun hB => ⟨_, hB, rfl⟩
  have hcomp : Measurable fun W : Wall => P39.componentWindow W.loop q := measurable_comp q
  let A : Set Wall := (E ∩ {W | P39.componentWindow W.loop q ≤ U}) ∩ {W | pole ∈ W.loop.trace}ᶜ
  have hA : MeasurableSet A :=
    (hE.inter (hcomp (Lib.N25_1.measurableSet_le_window U))).inter (measurableSet_trace pole).compl
  classical
  let D₀ : Wall → Window := fun W =>
    if P39.componentWindow W.loop q ≤ U then P39.componentWindow W.loop q else ⊥
  have hD₀ : Measurable D₀ :=
    Measurable.ite (hcomp (Lib.N25_1.measurableSet_le_window U)) hcomp measurable_const
  have hD₀A : ∀ W ∈ A, D₀ W = P39.componentWindow W.loop q := fun W hW => ite_eq_left hW.1.2
  let X : Wall × PlaneField → Fld U := fun y => restrictField U y.2
  have hX : Measurable X := (Lib.N2_3R.measurable_restrictField le_top).comp measurable_snd
  have H : P211.Past U wallPast (fun _ : Unit => Prod.fst ⁻¹' A) (fun _ y => D₀ y.1)
      (fun _ y => y.1.datum s) :=
    { le := measurable_fst.comap_le
      malive := fun _ => h𝒢 hA
      mD := fun _ => hD₀.comp (comap_measurable _)
      mμ := fun _ => (measurable_datum s).comp (comap_measurable _)
      sub := fun _ y => by
        show D₀ y.1 ≤ U
        by_cases h : P39.componentWindow y.1.loop q ≤ U
        · simp only [D₀, ite_eq_left h]; exact h
        · simp only [D₀, ite_eq_right h]; exact bot_le
      disj := fun i j hij => absurd (Subsingleton.elim i j) hij }
  have hside : ∀ W : Wall, W.Valid → W ∈ A → D₀ W = sideWindow W s := fun W hW hWA => by
    rw [hD₀A W hWA, sideWindow_eq hW (hEq W hWA.1.1)]
  -- measurable windows of valid walls
  have hvmap : ∀ᵐ W ∂M.map Prod.snd, W.Valid := by
    have := (hb p).1.2.2.2.2.2.1
    exact ae_map_of measurable_snd hvalid
  obtain ⟨V₀, hV₀, hV₀m, hV₀v⟩ := hvmap.exists_measurable_mem
  have hV₀M : ∀ᵐ x ∂M, x.2 ∈ V₀ := ae_of_ae_map measurable_snd.aemeasurable hV₀
  have hF : P211.FreshId P wallPast X (fun _ : Unit => Prod.fst ⁻¹' A) (fun _ y => D₀ y.1)
      (fun _ y => y.1.datum s) := by
    intro m b hbi B hB φ hφ
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    have hB₀m : MeasurableSet (Prod.fst ⁻¹' B₀ : Set (Wall × PlaneField)) := measurable_fst hB₀
    match m, b, hbi, φ, hφ with
    | 0, _, _, _, _ =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      refine integral_congr_ae (ae_of_all _ fun _ => ?_)
      simp [cis, charGaussian]
    | m + 2, b, hbi, _, _ =>
      exact absurd (hbi (Subsingleton.elim (b 0) (b 1))) (by simp)
    | 1, b, _, φ, hφ =>
      simp only [Finset.univ_unique, Finset.sum_singleton]
      set φ₀ := φ default with hφ₀
      let ψ : PlaneTest := asTest ⊤ φ₀
      have hψ : (ψ : ℂ → ℝ) = φ₀ := Lib.N2_3.coe_asTest φ₀ (subset_univ _)
      have hBA : ∀ T : PlaneField, ∀ W ∈ B₀, W ∈ A ∧ tsupport φ₀ ⊆ points (D₀ W) :=
        fun T W hW => hφ (W, T) hW default
      let E' : Set Wall := B₀ ∩ V₀
      have hE' : MeasurableSet E' := hB₀.inter hV₀m
      have hE'E : E' ⊆ E := fun W hW => (hBA 0 W hW.1).1.1.1
      have hchar := side_char hb p hE'
        ((measure_mono (preimage_mono hE'E)).trans_lt hfin) (φ := ψ) s (fun W hW => by
          rw [hψ, ← hside W (hV₀v W hW.2) (hBA 0 W hW.1).1]
          exact (hBA 0 W hW.1).2)
      have hcism : Measurable fun T : Fld U => cis (T φ₀) :=
        Lib.N27_1Fin.cis_cont.measurable.comp (measurable_distOn_apply φ₀)
      -- both sides on the Palm space
      have hset : (Prod.snd ⁻¹' B₀ ∩ Prod.snd ⁻¹' E : Set PalmSample) =
          Prod.snd ⁻¹' B₀ := inter_eq_left.2 fun x hx => (hBA 0 x.2 hx).1.1.1
      have hrestr : Q.restrict (Prod.snd ⁻¹' B₀) = a • M.restrict (Prod.snd ⁻¹' E') := by
        rw [hQ, Measure.restrict_smul, Measure.restrict_restrict (measurable_snd hB₀), hset]
        congr 1
        refine Measure.restrict_congr_set ?_
        filter_upwards [hV₀M] with x hx
        exact propext ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
      have hpull : f ⁻¹' (Prod.fst ⁻¹' B₀) = Prod.snd ⁻¹' B₀ := rfl
      have hGm : AEStronglyMeasurable[wallPast] (fun y : Wall × PlaneField =>
          charGaussian (y.1.datum s * mass φ₀) (greenCov (points (D₀ y.1)) φ₀ φ₀)) P := by
        simpa only [Finset.univ_unique, Finset.sum_singleton] using
          P211.meas_G (P := P) H (fun _ : Fin 1 => ()) (fun _ => φ₀)
      have hGm' : AEStronglyMeasurable (fun y : Wall × PlaneField =>
          charGaussian (y.1.datum s * mass φ₀) (greenCov (points (D₀ y.1)) φ₀ φ₀)) P :=
        hGm.mono H.le
      show ∫ y in Prod.fst ⁻¹' B₀, cis (X y φ₀) ∂P = ∫ y in Prod.fst ⁻¹' B₀,
        charGaussian (y.1.datum s * mass φ₀) (greenCov (points (D₀ y.1)) φ₀ φ₀) ∂P
      have t1 : ∫ y in Prod.fst ⁻¹' B₀, cis (X y φ₀) ∂P =
          ∫ x in Prod.snd ⁻¹' B₀, cis (X (f x) φ₀) ∂Q :=
        setIntegral_map hB₀m (hcism.comp hX).aestronglyMeasurable hfm.aemeasurable
      have t2 : ∫ y in Prod.fst ⁻¹' B₀,
            charGaussian (y.1.datum s * mass φ₀) (greenCov (points (D₀ y.1)) φ₀ φ₀) ∂P =
          ∫ x in Prod.snd ⁻¹' B₀, charGaussian ((f x).1.datum s * mass φ₀)
            (greenCov (points (D₀ (f x).1)) φ₀ φ₀) ∂Q :=
        setIntegral_map hB₀m hGm' hfm.aemeasurable
      rw [t1, t2, hrestr, integral_smul_measure, integral_smul_measure]
      congr 1
      have e1 : ∫ x in Prod.snd ⁻¹' E', cis (X (f x) φ₀) ∂M =
          ∫ x in Prod.snd ⁻¹' E', cis (liftAtWall x.1.1 x.2 ψ) ∂M := by
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [hLe] with x hx
        rw [hx]
        exact congrArg cis (Lib.N2_3R.restrictField_apply le_top (L x) φ₀)
      have e2 : ∫ x in Prod.snd ⁻¹' E', charGaussian ((f x).1.datum s * mass φ₀)
            (greenCov (points (D₀ (f x).1)) φ₀ φ₀) ∂M =
          ∫ x in Prod.snd ⁻¹' E', charGaussian (x.2.datum s * mass ψ)
            (greenCov (points (sideWindow x.2 s)) ψ ψ) ∂M := by
        refine setIntegral_congr_fun (measurable_snd hE') fun x hx => ?_
        have h3 := hside x.2 (hV₀v _ hx.2) (hBA 0 _ hx.1).1
        show charGaussian (x.2.datum s * mass φ₀) (greenCov (points (D₀ x.2)) φ₀ φ₀) = _
        rw [h3, hψ]
        simp only [mass, hψ]
      rw [e1, e2]
      exact hchar
  let Γ : Set (Window × ℝ × Fld U) :=
    {y | Thin y.1 (P211.lay U (2 * heightGap) (2 * heightGap) y)}
  have hΓ : MeasurableSet Γ :=
    (measurable_fst.prodMk (P211.meas_lay h1.1 U _ _)) measurable_thin
  have h𝒱 : ∀ᵐ y ∂P, ∀ i : Unit, y ∈ Prod.fst ⁻¹' A → IsDirichletDomain (D₀ y.1) := by
    refine ae_map_of hfm ?_
    filter_upwards [hae hvalid] with x hx _ hxA
    show IsDirichletDomain (D₀ x.2)
    rw [hside x.2 hx hxA]
    exact sideWindow_dirichlet hx hxA.2 s
  have hfinal := P211.transfer hX hUa H hF (𝒱 := IsDirichletDomain) h𝒱 hΓ
    (fun V hVU hV c ν _ hν => by
      have h3 := fixed_thin h1 hV c
      rw [← hν] at h3
      filter_upwards [ae_of_ae_map (Lib.N2_3R.measurable_restrictField hVU).aemeasurable h3]
        with T hT
      show Thin V (P211.lay U _ _ (V, c, T))
      rw [P211.lay_of_le hVU]; exact hT)
  have hback := ae_of_ae_map hfm.aemeasurable hfinal
  have h5 : ∀ᵐ x ∂M, x ∈ (Prod.snd ⁻¹' E : Set PalmSample) →
      (∀ i : Unit, f x ∈ (Prod.fst ⁻¹' A : Set (Wall × PlaneField)) →
        (D₀ (f x).1, (f x).1.datum s, X (f x)) ∈ Γ) := by
    rw [← ae_restrict_iff' hEm]
    exact (Measure.ae_ennreal_smul_measure_iff ha0).1 hback
  filter_upwards [h5, hLe, hvalid] with x h6 h7 h8 hxE hxU hxp
  have hxA : x.2 ∈ A := ⟨⟨hxE, hxU⟩, hxp⟩
  have h9 : Thin (D₀ x.2) (P211.lay U _ _ (D₀ x.2, x.2.datum s, X (f x))) := h6 hxE () hxA
  have hle : D₀ x.2 ≤ U := by rw [hD₀A _ hxA]; exact hxU
  rw [P211.lay_of_le hle] at h9
  have h10 : restrictField (D₀ x.2) (X (f x)) = restrictField (D₀ x.2) (liftAtWall x.1.1 x.2) := by
    rw [h7]; exact restrict_restrict le_top hle _
  rw [h10] at h9
  have key : ∀ W', W' = sideWindow x.2 s →
      Thin W' (twoValued W' (x.2.datum s) (2 * heightGap) (2 * heightGap)
        (restrictField W' (liftAtWall x.1.1 x.2))) → Thin (sideWindow x.2 s) (sideLayer x s) := by
    rintro _ rfl h; exact h
  exact key _ (hside _ h8 hxA) h9

/-- **All walls.** -/
theorem ae_thin (h1 : U6_1a) (hb : U6_1b) (p : Bool) (s : Side) :
    ∀ᵐ x ∂wallCampbell (preliminaryLaw p), pole ∉ x.2.loop.trace →
      Thin (sideWindow x.2 s) (sideLayer x s) := by
  set M := wallCampbell (preliminaryLaw p) with hM
  have hs : SigmaFinite (M.map Prod.snd) := (hb p).1.2.2.2.2.2.2.2.2.2
  let F : ℕ → Set Wall := spanningSets (M.map Prod.snd)
  have h2 : ∀ (n i j k : ℕ), ∀ᵐ x ∂M, x.2 ∈ F n ∩ {W | pt (rationalPoint i) ∈ W.side s} →
      P39.componentWindow x.2.loop (rationalPoint i) ≤
        win (closedBall (rationalPoint j) (1 / ((k : ℝ) + 1)))ᶜ → pole ∉ x.2.loop.trace →
      Thin (sideWindow x.2 s) (sideLayer x s) := fun n i j k => by
    refine side_piece h1 hb p s
      ((measurableSet_spanningSets _ n).inter (measurableSet_side _ s)) ?_ (by positivity)
      fun W hW => hW.2
    refine lt_of_le_of_lt (measure_mono (preimage_mono inter_subset_left)) ?_
    rw [← Measure.map_apply measurable_snd (measurableSet_spanningSets _ n)]
    exact measure_spanningSets_lt_top _ n
  filter_upwards [ae_all_iff.2 fun n => ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
    ae_all_iff.2 fun k => h2 n i j k, ae_valid hb p] with x hx hv hp
  obtain ⟨B, hB, hBne⟩ := side_twoSides hv.1 s
  have hdense : ∀ {O : Set Sph}, IsOpen O → O.Nonempty → ∃ z : ℂ, pt z ∈ O := by
    intro O hO ⟨y, hy⟩
    cases y using OnePoint.rec with
    | infty =>
      obtain ⟨n, hn⟩ := exists_far hO hy
      exact ⟨(n : ℂ), hn (by show (n : ℝ) ≤ ‖(n : ℂ)‖; simp)⟩
    | coe w => exact ⟨w, hy⟩
  have hpc : Continuous pt := OnePoint.continuous_coe
  obtain ⟨z, hz⟩ := hdense hB.openA hB.connA.nonempty
  obtain ⟨i, hi⟩ := denseRange_rationalPoint.exists_mem_open (hB.openA.preimage hpc) ⟨z, hz⟩
  obtain ⟨w, hw⟩ := hdense hB.openB hBne
  obtain ⟨⟨j, k⟩, hw1, hw2⟩ := exists_qBall (hB.openB.preimage hpc) hw
  have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨k', hk'⟩ := exists_nat_one_div_lt hpos
  refine hx (spanningSetsIndex (M.map Prod.snd) x.2) i j k'
    ⟨mem_spanningSetsIndex _ _, hi⟩ (fun u hu => ?_) hp
  have hu' : pt u ∈ x.2.side s := by
    have : u ∈ points (sideWindow x.2 s) := by rw [sideWindow_eq hv.1 hi]; exact hu
    rwa [points_sideWindow hv.1 s] at this
  refine isClosed_closedBall.isOpen_compl.interior_eq.ge (?_ : u ∈ (_ : Set ℂ))
  intro huB
  exact disjoint_left.1 hB.disj hu' (hw2 (closedBall_subset_ball hk' huB))

end CriticalFK.P220
