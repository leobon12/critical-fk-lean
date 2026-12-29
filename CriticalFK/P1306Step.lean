import CriticalFK.P1306Select

/-! P1306: the resampling identity for the product intensity of two systems over one field: on the
triples of the selected cell with a fixed window well inside the cell, the field in the window is a
fresh Gaussian field added to the kept part. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1306
open S10 P801 P1080 P202 P1171 P1304 P1180 P206
open P1081 (countedKernel)

theorem van_of_zero {D : Window} {T : PlaneField}
    (h : restrictField (InteractingSLE.GFF.outsideOpens D ⊤) T = 0) : Van D T := by
  intro φ hφ
  have hs : tsupport φ ⊆ points (InteractingSLE.GFF.outsideOpens D ⊤) :=
    fun z hz => ⟨trivial, disjoint_left.1 hφ hz⟩
  have he := congrArg (fun T : Fld (InteractingSLE.GFF.outsideOpens D ⊤) => T (asTest _ φ)) h
  rw [Lib.N2_3R.restrictField_apply le_top] at he
  have ht : asTest ⊤ (asTest (InteractingSLE.GFF.outsideOpens D ⊤) φ) = φ := by
    ext z
    rw [Lib.N2_3.coe_asTest _ ((asTest _ φ).tsupport_subset.trans le_top), Lib.N2_3.coe_asTest _ hs]
  rwa [ht] at he

theorem ae_van_kept {D : Window} (P : AuxiliaryProjection D) :
    ∀ᵐ J ∂auxiliaryLaw, Van D (P.map J.rep) :=
  (projection_zero_on_collar P le_rfl).mono fun _ hJ => van_of_zero hJ

theorem ae_van_noise {D : Window} (P : AuxiliaryProjection D) : ∀ᵐ z ∂noiseLaw P, Van D z := by
  have : StandardBorelSpace (Fld (InteractingSLE.GFF.outsideOpens D ⊤)) :=
    LQGMetric.standardBorelSpace_distOn _
  have hm : MeasurableSet {z : PlaneField |
      restrictField (InteractingSLE.GFF.outsideOpens D ⊤) z = 0} :=
    (Lib.N2_3R.measurable_restrictField le_top) (measurableSet_singleton 0)
  have h : ∀ᵐ z ∂noiseLaw P, restrictField (InteractingSLE.GFF.outsideOpens D ⊤) z = 0 := by
    unfold noiseLaw
    exact (ae_map_iff (measurable_noise P).aemeasurable hm).2 (projection_zero_on_collar P le_rfl)
  exact h.mono fun _ => van_of_zero

/-- Properties of the field are properties of the counted samples. -/
theorem ae_fst_compProd {T : Type} [MeasurableSpace T] {κ : Kernel AuxiliaryField T}
    [IsSFiniteKernel κ] {A : AuxiliaryField → Prop} (h : ∀ᵐ J ∂auxiliaryLaw, A J) :
    ∀ᵐ x ∂auxiliaryLaw.compProd κ, A x.1 := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have h1 : ∀ᵐ x ∂auxiliaryLaw.compProd κ, x.1 ∉ N := by
    refine (Measure.ae_compProd_iff (measurable_fst hNm.compl)).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with J hJ
    exact ae_of_all _ fun _ => hJ
  exact h1.mono fun x hx => not_not.1 fun hn => hx (hN hn)

variable {φ₁ : PlaneTest} {i : Idx} {B : Set (S10.Wall × Window)}

/-- One triple before and after the new draw. -/
theorem redraw_point {s : Side} {φ : PlaneTest} {D : Window} (P : AuxiliaryProjection D) {x : Triple}
    {z : PlaneField} (hx : Nice s φ x) (hx' : Nice s φ (redraw P (x, z)))
    (hv : Van D (P.map x.1.rep)) (hz : Van D z)
    (hD : closure (points D) ⊆ points (sw i.2.1 x.2.1)) (hle : sw i.2.1 x.2.1 ≤ sw i.1 x.2.2) :
    (redraw P (x, z) ∈ Sel φ₁ i B ↔ x ∈ Sel φ₁ i B) ∧
    liftAtWall (redraw P (x, z)).1 x.2.2 =
      (liftAtWall x.1 x.2.2 - P.map (liftAtWall x.1 x.2.2)) + z := by
  have hDW : closure (points D) ⊆ points (sideWindow x.2.1 i.2.1) := by rwa [← sw_eq hx.inner]
  have hDV : closure (points D) ⊆ points (sideWindow x.2.2 i.1) := by
    rw [← sw_eq hx.outer]; exact hD.trans hle
  have hT : Van D (z - P.map x.1.rep) := hz.sub hv
  have key : ∀ k, IsRealLift x.1 k → k + (z - P.map x.1.rep) = (k - P.map k) + z ∧
      IsRealLift (redraw P (x, z)).1 (k + (z - P.map x.1.rep)) := by
    intro k hk
    obtain ⟨-, -, h2⟩ := lift_sub P hk
    have h3 : k + (z - P.map x.1.rep) = (k - P.map k) + z := by rw [h2]; abel
    refine ⟨h3, ?_⟩
    rw [h3]
    exact (glue_resid P hk z).symm
  have hW := lift_move hx.inner hDW hx.innerLift hx'.innerLift hT (key _ hx.innerLift.1).2
  have hV := lift_move hx.outer hDV hx.outerLift hx'.outerLift hT (key _ hx.outerLift.1).2
  refine ⟨?_, hV.trans (key _ hx.outerLift.1).1⟩
  show (Ev φ₁ i x.2.1 x.2.2 (liftAtWall (redraw P (x, z)).1 x.2.1)
    (liftAtWall (redraw P (x, z)).1 x.2.2) ∧ _) ↔ _
  rw [show liftAtWall (redraw P (x, z)).1 x.2.1 = _ from hW,
    show liftAtWall (redraw P (x, z)).1 x.2.2 = _ from hV, ev_move hx.inner hDW hT]
  exact Iff.rfl

variable {p : Bool} {Q R : Measure WallSample} {K L : Kernel AuxiliaryField WallSystem}

instance sf (K L : Kernel AuxiliaryField WallSystem) [IsMarkovKernel K] [IsMarkovKernel L] :
    SFinite (pairInt K L) := by
  unfold pairInt; infer_instance

/-- **The field in a window well inside the selected cell is fresh.** -/
theorem redraw_step (hF : S43.U6_1a) (hP : Pair p Q R K L) (φ : PlaneTest) (n : ℕ)
    {C : Set S10.Wall} (hC : MeasurableSet C)
    (hCD : ∀ W ∈ C, closure (points (stab n)) ⊆ points (sw i.2.1 W))
    (hnull : NullMeasurableSet (Sel φ₁ i B) (pairInt K L))
    (hm : AEMeasurable (fun x : Triple => liftAtWall x.1 x.2.2) ((pairInt K L).restrict (Sel φ₁ i B))) :
    ∫ x in Sel φ₁ i B ∩ {x | x.2.1 ∈ C}, cis (liftAtWall x.1 x.2.2 φ) ∂pairInt K L =
      (∫ x in Sel φ₁ i B ∩ {x | x.2.1 ∈ C},
        cis ((liftAtWall x.1 x.2.2 - (proj n).map (liftAtWall x.1 x.2.2)) φ) ∂pairInt K L) *
        charGaussian 0 (greenCov (points (stab n)) φ φ) := by
  have := hP.markovK
  have := hP.markovL
  set D := stab n
  set P := proj n
  have hDb := (stab_stable n).2
  have hM := measurableSet_miss hDb
  set H := Sel φ₁ i B ∩ {x | x.2.1 ∈ C} with hH
  have hHn : NullMeasurableSet H (pairInt K L) :=
    hnull.inter ((measurable_snd.fst hC : MeasurableSet {x : Triple | x.2.1 ∈ C})).nullMeasurableSet
  let κ' : Kernel AuxiliaryField (S10.Wall × S10.Wall) :=
    (countedKernel K).restrict hM ×ₖ (countedKernel L).restrict hM
  have hκ' : κ' = (countedKernel K ×ₖ countedKernel L).restrict (hM.prod hM) := by
    ext1 J
    rw [Kernel.prod_apply, Kernel.restrict_apply, Kernel.restrict_apply, Kernel.restrict_apply,
      Kernel.prod_apply, Measure.prod_restrict]
  have hΘ : auxiliaryLaw.compProd κ' =
      (pairInt K L).restrict (Prod.snd ⁻¹' (Miss D ×ˢ Miss D)) := by
    rw [hκ', P204.compProd_restrict_target]; rfl
  obtain ⟨A₁, hA₁, h1⟩ := exists_kept_kernel hP.prelimQ (P1305.small_loops hF hP.prelimQ hP.gibbsQ)
    hP.eqQ hDb P
  obtain ⟨A₂, hA₂, h2⟩ := exists_kept_kernel hP.prelimR (P1305.small_loops hF hP.prelimR hP.gibbsR)
    hP.eqR hDb P
  have hlaw := redraw_law P κ' (A₁ ×ₖ A₂) (by
    filter_upwards [h1, h2] with J h1 h2
    rw [Kernel.prod_apply, Kernel.restrict_apply, Kernel.restrict_apply, h1, h2, Kernel.prod_apply])
  set Θ' := auxiliaryLaw.compProd κ' with hΘ'
  have hsub : ∀ x ∈ H, x ∈ (Prod.snd ⁻¹' (Miss D ×ˢ Miss D) : Set Triple) := by
    rintro x ⟨hx, hxC⟩
    have h3 := hCD _ hxC
    have side : ∀ {W : S10.Wall} (s : Side), closure (points D) ⊆ points (sw s W) → W ∈ Miss D := by
      intro W s h
      cases s with
      | left => exact Or.inl h
      | right => exact Or.inr h
    exact ⟨side _ h3, side i.1 (h3.trans hx.1.2.1)⟩
  have hred : ∀ g : Triple → ℂ, ∫ x in H, g x ∂pairInt K L = ∫ x, H.indicator g x ∂Θ' := by
    intro g
    rw [hΘ, ← integral_indicator₀ hHn]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      indicator_of_notMem (fun h => hx (hsub x h)) g).symm
  have hle : Θ' ≤ pairInt K L := by rw [hΘ]; exact Measure.restrict_le_self
  have hnice := ae_nice hF hP i.2.1 φ
  have hnice' : ∀ᵐ x ∂Θ', Nice i.2.1 φ x := ae_mono hle hnice
  have hu : AEStronglyMeasurable (H.indicator fun x : Triple => cis (liftAtWall x.1 x.2.2 φ)) Θ' := by
    refine AEStronglyMeasurable.mono_measure ?_ hle
    refine (aestronglyMeasurable_indicator_iff₀ hHn).2 ?_
    exact (((measurable_cis φ).comp_aemeasurable hm).mono_measure
      (Measure.restrict_mono inter_subset_left le_rfl)).aestronglyMeasurable
  have hae : ∀ᵐ q ∂Θ'.prod (noiseLaw P),
      H.indicator (fun x : Triple => cis (liftAtWall x.1 x.2.2 φ)) (redraw P q) =
        H.indicator (fun x : Triple => cis ((liftAtWall x.1 x.2.2 - P.map (liftAtWall x.1 x.2.2)) φ)) q.1 *
          cis (q.2 φ) := by
    have a1 : ∀ᵐ q ∂Θ'.prod (noiseLaw P), Nice i.2.1 φ q.1 :=
      Measure.quasiMeasurePreserving_fst.ae hnice'
    have a2 : ∀ᵐ q ∂Θ'.prod (noiseLaw P), Van D (P.map q.1.1.rep) :=
      Measure.quasiMeasurePreserving_fst.ae (ae_fst_compProd (ae_van_kept P))
    have a3 : ∀ᵐ q ∂Θ'.prod (noiseLaw P), Van D q.2 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_van_noise P)
    have a4 : ∀ᵐ q ∂Θ'.prod (noiseLaw P), Nice i.2.1 φ (redraw P q) := by
      rw [← hlaw] at hnice'
      exact ae_of_ae_map (measurable_redraw P).aemeasurable hnice'
    filter_upwards [a1, a2, a3, a4] with q b1 b2 b3 b4
    obtain ⟨x, z⟩ := q
    by_cases hx : x.2.1 ∈ C ∧ sw i.2.1 x.2.1 ≤ sw i.1 x.2.2
    · obtain ⟨c1, c2⟩ := redraw_point (φ₁ := φ₁) (B := B) P b1 b4 b2 b3 (hCD _ hx.1) hx.2
      by_cases hxH : x ∈ H
      · rw [indicator_of_mem hxH, indicator_of_mem (show redraw P (x, z) ∈ H from ⟨c1.2 hxH.1, hx.1⟩)]
        show cis (liftAtWall (redraw P (x, z)).1 x.2.2 φ) = _
        rw [c2]
        exact cis_add' _ _
      · rw [indicator_of_notMem hxH, zero_mul,
          indicator_of_notMem fun h : redraw P (x, z) ∈ H => hxH ⟨c1.1 h.1, hx.1⟩]
    · rw [indicator_of_notMem fun h : x ∈ H => hx ⟨h.2, h.1.1.2.1⟩, zero_mul,
        indicator_of_notMem fun h : redraw P (x, z) ∈ H => hx ⟨h.2, h.1.1.2.1⟩]
  rw [hred, hred, ← noise_char P φ, ← integral_prod_mul]
  conv_lhs => rw [← hlaw]
  rw [integral_map (measurable_redraw P).aemeasurable (by rw [hlaw]; exact hu)]
  exact integral_congr_ae hae

end CriticalFK.P1306
