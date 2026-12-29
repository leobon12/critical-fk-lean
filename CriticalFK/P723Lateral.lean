import CriticalFK.P723Rot
import CriticalFK.P616Centre
import MoT.S04B1K

/-! P723 (7): from the disk to the lateral field of the sphere, and to large disks. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P723
open S49 ST3 P626

def AddOK (P : PField → Loop → Prop) : Prop := ∀ (h : PField) (L : Loop) (w : ℂ → ℝ),
  L.IsSimple → L.trace ⊆ pt '' points pWin → ContinuousOn w (points pWin) → P h L →
    P (h + regular pWin w) L

theorem add_cancel {W : Window} {w : ℂ → ℝ} (hw : ContinuousOn w (points W)) (h : Fld W) :
    h + regular W w + regular W (fun z => -w z) = h := by
  rw [S03S2.reg_neg (S03S2.loc_cont hw), add_neg_cancel_right]

theorem allIn_remove {P : PField → Loop → Prop} (hP : AddOK P) {h : PField} {w : ℂ → ℝ}
    (hw : ContinuousOn w (points pWin)) {Γ : LoopCollection}
    (H : AllIn P (h + regular pWin w) Γ) : AllIn P h Γ := by
  intro i hs hsub h0
  have hh := hP _ _ (fun z => -w z) hs hsub hw.neg (H i hs hsub h0)
  rwa [add_cancel hw] at hh

/-! ## Forgetting independent coordinates -/

section Forget
variable {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]
  [MeasurableSpace D]

/-- Forget the second factor of the sample. -/
theorem forget_right {μ : Measure A} {ν : Measure B} {ρ : Measure C} [SFinite μ] [SFinite ν]
    [SFinite ρ] (hν : ν ≠ 0) {Q : A → C → Prop}
    (H : ∀ᵐ x ∂(μ.prod ν).prod ρ, Q x.1.1 x.2) : ∀ᵐ x ∂μ.prod ρ, Q x.1 x.2 := by
  have h1 : ∀ᵐ x ∂(ν.prod μ).prod ρ, Q x.1.2 x.2 :=
    (Measure.measurePreserving_swap.prod (MeasurePreserving.id ρ)).quasiMeasurePreserving.ae H
  have h2 : ∀ᵐ x ∂ν.prod (μ.prod ρ), Q x.2.1 x.2.2 :=
    (measurePreserving_prodAssoc ν μ ρ).symm.quasiMeasurePreserving.ae h1
  have h3 := Measure.ae_ae_of_ae_prod h2
  haveI : (ae ν).NeBot := ae_neBot.2 hν
  exact h3.exists.choose_spec

theorem forget_left {μ : Measure A} {ν : Measure B} {ρ : Measure C} [SFinite μ] [SFinite ν]
    [SFinite ρ] (hμ : μ ≠ 0) {Q : B → C → Prop}
    (H : ∀ᵐ x ∂(μ.prod ν).prod ρ, Q x.1.2 x.2) : ∀ᵐ x ∂ν.prod ρ, Q x.1 x.2 :=
  forget_right (μ := ν) (ν := μ) hμ
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id ρ)).quasiMeasurePreserving.ae H)

end Forget

/-! ## The polar decomposition -/

/-- The law of the two vector paths. -/
def pathsLaw : Measure P616.Paths := S01.vectorWiener.prod S01.vectorWiener
instance : IsProbabilityMeasure pathsLaw := by unfold pathsLaw; infer_instance

theorem deficit_cont {w : P616.Paths} (h1 : ∀ i, w.1 i 0 = 0) (h2 : ∀ i, w.2 i 0 = 0) :
    Continuous (deficit w) := by
  have c : ∀ b : S01.VectorPath, Continuous (condPos 1 0 b) := fun b =>
    MoT.continuous_condPos 1 0 b
  refine Continuous.if_le ((c _).comp continuous_real_toNNReal)
    ((c _).comp (continuous_real_toNNReal.comp continuous_neg))
    continuous_const continuous_id fun t ht => ?_
  obtain rfl : t = 0 := ht.symm
  simp [condPos, h1, h2]

theorem ae_deficit_cont : ∀ᵐ w ∂pathsLaw, Continuous (deficit w) := by
  have h0 : ∀ᵐ w ∂S01.vectorWiener, ∀ i, w i 0 = 0 := by
    refine ae_all_iff.2 fun i => ?_
    have h : ∀ᵐ b ∂wiener, b 0 = 0 := by
      rw [S04L1.wiener_eq]; exact S04L1.ae_wiener_zero
    exact (measurePreserving_eval (fun _ : Fin 3 => wiener) i).quasiMeasurePreserving.ae h
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae h0,
    measurePreserving_snd.quasiMeasurePreserving.ae h0] with w h1 h2
  exact deficit_cont h1 h2

def polarAdd (p : PolarSample) (u : ℂ) : ℝ := edgeValue 1 p.2.1 + p.2.2 -
  deficit p.1 (Real.log ‖u‖ + lastTime p.1 p.2.2) - 2 * Real.log ‖u‖

theorem polarAdd_cont {p : PolarSample} (hp : Continuous (deficit p.1)) :
    ContinuousOn (polarAdd p) (points pWin) := by
  have hl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points pWin) :=
    P52.continuousOn_lognorm.mono fun z hz => P616.mem_del.2 (P603.p_ne hz)
  exact (continuousOn_const.sub (hp.comp_continuousOn (hl.add continuousOn_const))).sub
    (continuousOn_const.mul hl)

theorem halfLat_ae (hN : S43.NestedDisk) (hE : S49.E1_polar) {P : PField → Loop → Prop}
    (hR : RotOK P) (hA : AddOK P) (H : DiskAE P) :
    ∀ᵐ x ∂halfLat.prod nest, AllIn P x.1 x.2 := by
  obtain ⟨hm, he⟩ := hE 1 one_pos
  have h1 := spun_ae hN hR H one_pos
  haveI : SFinite polarLaw := by unfold polarLaw; infer_instance
  rw [he, Measure.prod_smul_left] at h1
  have h2 : ∀ᵐ x ∂(polarLaw.map (polarDisk 1)).prod nest, AllIn P x.1 x.2 :=
    (Measure.ae_ennreal_smul_measure_iff (by simp)).1 h1
  obtain ⟨e, hm'⟩ := map_left (ν := nest) hm
  rw [e] at h2
  have h3 := ae_of_ae_map hm' h2
  have hup : ∀ᵐ x ∂polarLaw.prod nest, Continuous (deficit x.1.1) :=
    have hq : ∀ᵐ p ∂polarLaw, Continuous (deficit p.1) :=
      (Measure.quasiMeasurePreserving_fst (μ := pathsLaw)
        (ν := halfLat.prod (volume.restrict (Ioi (0 : ℝ))))).ae ae_deficit_cont
    Measure.quasiMeasurePreserving_fst.ae hq
  have h4 : ∀ᵐ x ∂polarLaw.prod nest, AllIn P x.1.2.1 x.2 := by
    filter_upwards [h3, hup] with x hx hu
    exact allIn_remove hA (polarAdd_cont hu) hx
  have h5 := forget_left (μ := pathsLaw) (ν := halfLat.prod (volume.restrict (Ioi (0 : ℝ))))
    (ρ := nest) (IsProbabilityMeasure.ne_zero _) (Q := fun p Γ => AllIn P p.1 Γ) h4
  refine forget_right (μ := halfLat) (ν := volume.restrict (Ioi (0 : ℝ))) (ρ := nest) ?_ h5
  rw [Ne, Measure.restrict_eq_zero, Real.volume_Ioi]
  exact ENNReal.top_ne_zero

theorem lateral_ae (hN : S43.NestedDisk) (hE : S49.E1_polar) {P : PField → Loop → Prop}
    (hR : RotOK P) (hA : AddOK P) (H : DiskAE P) :
    ∀ᵐ x ∂(gaussField ⊤ latC).prod nest, AllIn P (restrictField pWin x.1) x.2 := by
  have h1 := halfLat_ae hN hE hR hA H
  obtain ⟨e, hm⟩ := map_left (ν := nest) P616.latSum_meas
  rw [← P616.halfLat_eq, e] at h1
  have h2 := ae_of_ae_map hm h1
  have hf : ∀ᵐ x ∂P616.latLaw.prod nest, P616.Fine x.1.2 :=
    have hq : ∀ᵐ p ∂P616.latLaw, P616.Fine p.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := gaussField ⊤ latC)
        (ν := P616.iidGauss P616.Mode)).ae P616.ae_fine
    Measure.quasiMeasurePreserving_fst.ae hq
  have h3 : ∀ᵐ x ∂P616.latLaw.prod nest, AllIn P (restrictField pWin x.1.1) x.2 := by
    filter_upwards [h2, hf] with x hx hfx
    exact allIn_remove hA (hfx.cont.mono fun u hu =>
      mem_ball_zero_iff.2 (P603.mem_p.1 hu).2) hx
  exact forget_right (ν := P616.iidGauss P616.Mode) (IsProbabilityMeasure.ne_zero _)
    (Q := fun Y Γ => AllIn P (restrictField pWin Y) Γ) h3

/-! ## Large disks -/

/-- The loop `L` of the plane satisfies `P` after a change of scale. -/
def Scaled (P : PField → Loop → Prop) (h : Fld deletedPlane) (L : Loop) : Prop :=
  ∃ (c : ℂ) (hc : c ≠ 0), (L.map (mulS c hc)).trace ⊆ pt '' points pWin ∧
    P (chg 2 pWin (fun z => c⁻¹ * z) h) (L.map (mulS c hc))

theorem conf_scale {c : ℂ} (hc : c ≠ 0) : Conf (fun z => c * z) pWin deletedPlane :=
  conf_mul hc fun z hz => by
    rw [points_deleted]
    exact mul_ne_zero hc (P603.p_ne hz)

theorem scaled_add {P : PField → Loop → Prop} (hA : AddOK P) {h : Fld deletedPlane} {L : Loop}
    (hs : L.IsSimple) {w : ℂ → ℝ} (hw : ContinuousOn w (points deletedPlane))
    (H : Scaled P h L) : Scaled P (h + regular deletedPlane w) L := by
  obtain ⟨c, hc, hsub, hP⟩ := H
  refine ⟨c, hc, hsub, ?_⟩
  have hm := conf_scale (inv_ne_zero hc)
  rw [S03S2.chg_add 2 hm h hw]
  exact hA _ _ _ (mul_simple hs) hsub (hw.comp hm.diff.continuousOn hm.maps) hP

/-- The loops around 0 inside the disk of radius `R`. -/
def ScaledIn (P : PField → Loop → Prop) (Y : PlaneField) (Γ : LoopCollection) : Prop :=
  ∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple → pole ∉ (occurrenceLoop i).trace →
    S08.surroundsZero (occurrenceLoop i) →
      Scaled P (restrictField deletedPlane Y) (occurrenceLoop i)

theorem trace_scaled {T : ℝ} {L : Loop} (h0 : S08.surroundsZero L)
    (hsub : L.trace ⊆ S43.disk (Real.exp T)) :
    (L.map (mulS (Real.exp (-T) : ℂ) (P616.dil_ne T))).trace ⊆ pt '' points pWin := by
  rw [mul_trace]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hsub hx
  have hz0 : z ≠ 0 := fun h => zero_not_trace h0 (h ▸ hx)
  refine ⟨(Real.exp (-T) : ℂ) * z, P603.mem_p.2 ⟨norm_pos_iff.2 (mul_ne_zero (P616.dil_ne T) hz0), ?_⟩,
    (mulS_pt z).symm⟩
  change ‖P616.dil T z‖ < 1
  rw [P616.norm_dil, Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]
  exact mem_ball_zero_iff.1 hz

/-- On a large disk the lateral field of the sphere has the property at every loop. -/
theorem large_ae (hN : S43.NestedDisk) (hE : S49.E1_polar) {P : PField → Loop → Prop}
    (hR : RotOK P) (hA : AddOK P) (H : DiskAE P) (T : ℝ) {ν : ProbabilityMeasure LoopCollection}
    (hν : S43.IsNestedCLE4In (S43.disk (Real.exp T)) ν) :
    ∀ᵐ x ∂(gaussField ⊤ latC).prod (ν : Measure LoopCollection),
      ∀ i : Occurrence x.2, (occurrenceLoop i).IsSimple →
        (occurrenceLoop i).trace ⊆ S43.disk (Real.exp T) → S08.surroundsZero (occurrenceLoop i) →
          Scaled P (restrictField deletedPlane x.1) (occurrenceLoop i) := by
  have hc := P616.dil_ne T
  have hcn : ‖(Real.exp (-T) : ℂ)‖ * Real.exp T = 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]; simp
  have hci : (Real.exp (-T) : ℂ)⁻¹ = (Real.exp (- -T) : ℂ) := by
    rw [neg_neg, ← Complex.ofReal_inv, ← Real.exp_neg, neg_neg]
  have hL := disk_law_mul hN hc (Real.exp_pos T) hcn hν
  have hQ := ((P616.dilY_law (-T)).prod hL).quasiMeasurePreserving.ae (lateral_ae hN hE hR hA H)
  filter_upwards [hQ] with x hx
  intro i hs hsub h0
  have hp : pole ∉ (occurrenceLoop i).trace := pole_of_sub (A := Metric.ball 0 (Real.exp T)) hsub
  have ht := trace_scaled h0 hsub
  refine ⟨_, hc, ht, ?_⟩
  obtain ⟨e, he⟩ := mapCollection_spec (mulS (Real.exp (-T) : ℂ) hc) x.2
  have hh := hx (e i)
  change ∀ (_ : (occurrenceLoop (e i)).IsSimple) (_ : (occurrenceLoop (e i)).trace ⊆ _)
    (_ : S08.surroundsZero (occurrenceLoop (e i))),
      P (restrictField pWin (P616.dilY (-T) x.1)) (occurrenceLoop (e i)) at hh
  rw [he i] at hh
  have hh := hh (mul_simple hs) ht (mul_around hs hp h0)
  have hm := conf_scale (inv_ne_zero hc)
  have hf : chg 2 pWin (fun z => (Real.exp (-T) : ℂ)⁻¹ * z) (restrictField deletedPlane x.1) =
      restrictField pWin (P616.dilY (-T) x.1) +
        regular pWin (corr 2 fun z => (Real.exp (-T) : ℂ)⁻¹ * z) := by
    rw [S03S2.chg_eq 2 hm, S03S2.comp_rest hm le_top]
    congr 1
    rw [hci]
    have ht := P616.conf_top (-T)
    exact (Lib.N21_2.restrictField_pullAdd (le_top : pWin ≤ ⊤) ht.diff ht.inj ht.maps
      continuousOn_const x.1).symm
  rw [hf]
  exact hA _ _ _ (mul_simple hs) ht (hm.corr_cont 2) hh

end CriticalFK.P723
#print axioms CriticalFK.P723.large_ae
