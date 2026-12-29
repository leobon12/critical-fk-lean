import CriticalFK.P201TrE
import CriticalFK.P201Joint

/-! P201: couplings pass through the chart of an exterior window, in both directions. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace Bornology IGBlueprint CriticalFK.S10
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open scoped Classical

namespace CriticalFK.P201

/-- The almost sure clauses of a coupling, in a measurable form. -/
def Rg (U : Window) (c a b : ℝ) (A : Layer) : Prop :=
  frontier (points U) ⊆ A.trace ∧ A.trace ⊆ closure (points U) ∧
    volume (A.trace ∩ points U) = 0 ∧ Ring (off U A) ∧
    ∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b

theorem meas_offR (U : Window) : Measurable (off U) :=
  meas_off.comp (measurable_const.prodMk measurable_id : Measurable fun A : Layer => (U, A))

theorem meas_rg (U : Window) (c a b : ℝ) : MeasurableSet {A : Layer | Rg U c a b A} := by
  have hp : Measurable fun A : Layer => (U, A) := measurable_const.prodMk measurable_id
  have h1 := meas_pre hp meas_fr
  have h2 := meas_pre hp meas_incl
  have h3 := meas_pre hp meas_nul
  have h4 := meas_pre (meas_offR U) meas_ring
  have h5 : MeasurableSet {A : Layer | ∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b} := by
    have e : {A : Layer | ∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b} =
        ⋂ n, ((off U ⁻¹' {W | idx W n})ᶜ ∪ (fun A : Layer => A.label n) ⁻¹' {c - a, c + b}) := by
      ext A
      simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_preimage, mem_insert_iff,
        mem_singleton_iff, imp_iff_not_or]
      rfl
    rw [e]
    exact MeasurableSet.iInter fun n => (meas_offR U (meas_idx n)).compl.union
      (meas_lab n ((measurableSet_singleton _).insert _))
  exact h1.inter (h2.inter (h3.inter (h4.inter h5)))

variable {U : Window} {c a b : ℝ}

theorem Rg.clauses {A : Layer} (h : Rg U c a b A) : ValidLayer U A ∧ volume (A.trace ∩ points U) = 0 ∧
    IsConnected (A.trace ∪ (points U)ᶜ) ∧ ∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b := by
  refine ⟨(validLayer_iff U A).2 ⟨h.1, h.2.1⟩, h.2.2.1, ?_, h.2.2.2.2⟩
  rw [← off_compl]; exact h.2.2.2.1.1

theorem mean_bdd {A : Layer} (h : ∀ n, CellIndex U A n → A.label n = c - a ∨ A.label n = c + b) (z : ℂ) :
    |layerMean U A z| ≤ |c - a| + |c + b| := by
  rw [layerMean_eq]
  split_ifs with hz
  · rcases h _ ((cellIndex_iff _ _ _).2 (ix_spec hz).1) with e | e <;> rw [e]
    · linarith [abs_nonneg (c + b)]
    · linarith [abs_nonneg (c - a)]
  · rw [abs_zero]; positivity

theorem meas_rch (φ : Test U) : Measurable fun A : Layer => rch U A φ := by
  have h1 : Measurable fun A : Layer => ∫ z, layerMean U A z * φ z := by
    have : StronglyMeasurable fun p : Layer × ℂ => layerMean U p.1 p.2 * φ p.2 :=
      ((meas_lm measurable_const measurable_fst measurable_snd).mul
        (φ.continuous.measurable.comp measurable_snd)).stronglyMeasurable
    exact this.integral_prod_right.measurable
  have h2 : Measurable fun A : Layer => gv (off U A : Set ℂ) φ :=
    Lib.N21_2Fin.measurable_greenCov_open (fun A => (off U A).isOpen) (fun _ hK => meas_offR U (MoT.S05M2.meas_sub hK)) φ φ
  exact charG_cont.measurable.comp (h1.prodMk h2)

theorem norm_rch (hU : LQGMetric.ZBAdmissible U) (A : Layer) (φ : Test U) : ‖rch U A φ‖ ≤ 1 :=
  norm_charG (Lib.N26_1Fin.greenCov_nonneg hU (off_le U A) _)

/-- Assembly of a coupling. -/
theorem coup_of {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {X : Ω → Fld U}
    {L : Ω → Layer} (hX : Measurable X) (hL : Measurable L) (h1 : Q.map X = gffLaw U fun _ => c)
    (h2 : ∀ᵐ ω ∂Q, Rg U c a b (L ω))
    (h3 : ∀ B : Set Layer, MeasurableSet B → ∀ φ : Test U,
      ∫ ω in L ⁻¹' B, cis (X ω φ) ∂Q = ∫ ω in L ⁻¹' B, rch U (L ω) φ ∂Q) :
    TwoValuedCoupling U c a b (Q.map fun ω => (X ω, L ω)) := by
  have hm : Measurable fun ω => (X ω, L ω) := hX.prodMk hL
  refine ⟨(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 inferInstance, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hm]; exact h1
  · have h4 : ∀ᵐ x ∂Q.map (fun ω => (X ω, L ω)), Rg U c a b x.2 :=
      (ae_map_iff hm.aemeasurable (meas_pre measurable_snd (meas_rg U c a b))).2 h2
    filter_upwards [h4] with x hx using hx.clauses
  · intro B hB φ
    have hS : MeasurableSet (Prod.snd ⁻¹' B : Set (Fld U × Layer)) := measurable_snd hB
    refine (setIntegral_map (f := fun x : Fld U × Layer => cis (x.1 φ)) hS
      (cis_meas.comp ((meas_ev φ).comp measurable_fst)).aestronglyMeasurable hm.aemeasurable).trans ?_
    refine (h3 B hB φ).trans ?_
    exact (setIntegral_map (f := fun x : Fld U × Layer => rch U x.2 φ) hS
      ((meas_rch φ).comp measurable_snd).aestronglyMeasurable hm.aemeasurable).symm

variable {D : Window} {q : ℂ} {f g : ℂ → ℂ}

/-- **From the exterior window to the disc.** -/
theorem coup_toD (P : Punct D U q f g) (hU : IsDirichletDomain U) {E : Fld U → Fld D} (hE : Measurable E)
    (hEk : ∀ᵐ k ∂gffLaw D (fun _ => c), E (rf P k) = k) {Q : Measure (Fld U × Layer)}
    (hQ : TwoValuedCoupling U c a b Q) :
    TwoValuedCoupling D c a b (Q.map fun x => (E x.1, tr U D U (pn D q) g f x.2)) := by
  have hQp := hQ.1
  obtain ⟨k1, k2⟩ := inv_ae P hU hE hEk
  have hT : Measurable (tr U D U (pn D q) g f) := meas_tr P.toD
  have hX : Measurable fun x : Fld U × Layer => E x.1 := hE.comp measurable_fst
  have hlaw : Q.map (fun x => E x.1) = gffLaw D fun _ => c := by
    rw [← k2, ← hQ.2.1, Measure.map_map hE measurable_fst]; rfl
  have hr : ∀ᵐ x ∂Q, rf P (E x.1) = x.1 := by
    rw [← hQ.2.1] at k1; exact ae_of_ae_map measurable_fst.aemeasurable k1
  have hRg : ∀ᵐ x ∂Q, Rg D c a b (tr U D U (pn D q) g f x.2) := by
    filter_upwards [hQ.2.2.1] with x hx
    have h1 := P.conn_toD hx.2.2.1
    refine ⟨(tr_valid P.toD).1, (tr_valid P.toD).2, tr_null P.toD hx.2.1, ⟨?_, Or.inl ?_⟩, fun n hn =>
      tr_label P.toD (P := fun t => t = c - a ∨ t = c + b) hx.2.2.2 hn⟩
    · rw [off_compl]; exact h1
    · exact P.bD.subset (off_le _ _)
  refine coup_of hX (hT.comp measurable_snd) hlaw hRg fun B hB φ => ?_
  obtain ⟨χ, h, hχ⟩ := exists_cut_zero P c φ
  have hχ' : ∀ᵐ x ∂Q, Tendsto (fun j => (E x.1) (rem h φ j)) atTop (𝓝 0) := by
    rw [← hlaw] at hχ; exact ae_of_ae_map hX.aemeasurable hχ
  have e1 : ∀ j, ∫ x in Prod.snd ⁻¹' (tr U D U (pn D q) g f ⁻¹' B), cis ((E x.1) (near h φ j)) ∂Q =
      ∫ x in Prod.snd ⁻¹' (tr U D U (pn D q) g f ⁻¹' B), rch D (tr U D U (pn D q) g f x.2) (near h φ j) ∂Q := by
    intro j
    have h1 := hQ.2.2.2 _ (hT hB) (confPushTest P.hf (nearV h φ j))
    have h2 : ∫ x in Prod.snd ⁻¹' (tr U D U (pn D q) g f ⁻¹' B), cis ((E x.1) (near h φ j)) ∂Q =
        ∫ x in Prod.snd ⁻¹' (tr U D U (pn D q) g f ⁻¹' B), cis (x.1 (confPushTest P.hf (nearV h φ j))) ∂Q := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hr] with x hx
      show cis ((E x.1) (near h φ j)) = _
      rw [near_pu P, ← rf_apply, hx]
    rw [h2, h1]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    show rch U x.2 _ = rch D (tr U D U (pn D q) g f x.2) (near h φ j)
    rw [near_pu P, rch_pu P (P.cor_toD x.2)]
  have l1 : Tendsto (fun j => ∫ x in Prod.snd ⁻¹' (tr U D U (pn D q) g f ⁻¹' B),
      cis ((E x.1) (near h φ j)) ∂Q) atTop
      (𝓝 (∫ x in Prod.snd ⁻¹' (tr U D U (pn D q) g f ⁻¹' B), cis ((E x.1) φ) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => (cis_meas.comp ((meas_ev _).comp hX)).aestronglyMeasurable) (integrable_const _)
      (fun j => Eventually.of_forall fun x => (norm_cis _).le) (ae_restrict_of_ae ?_)
    filter_upwards [hχ'] with x hx
    refine (cis_cont.tendsto _).comp ?_
    have h3 := hx.const_sub ((E x.1) φ)
    rw [sub_zero] at h3
    refine h3.congr fun n => ?_
    rw [← map_sub]; congr 1; simp [rem]
  have l2 : Tendsto (fun j => ∫ x in Prod.snd ⁻¹' (tr U D U (pn D q) g f ⁻¹' B),
      rch D (tr U D U (pn D q) g f x.2) (near h φ j) ∂Q) atTop
      (𝓝 (∫ x in Prod.snd ⁻¹' (tr U D U (pn D q) g f ⁻¹' B), rch D (tr U D U (pn D q) g f x.2) φ ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun j => ((meas_rch _).comp (hT.comp measurable_snd)).aestronglyMeasurable) (integrable_const _)
      (fun j => Eventually.of_forall fun x => norm_rch P.admD _ _) (ae_restrict_of_ae ?_)
    filter_upwards [hRg] with x hx
    exact rch_near P h φ (mean_bdd hx.2.2.2.2)
  simp only [e1] at l1
  exact tendsto_nhds_unique l1 l2

/-- **From the disc to the exterior window**, if the closed set avoids the point. -/
theorem coup_toU (P : Punct D U q f g) (hU : IsDirichletDomain U) {Q : Measure (Fld D × Layer)}
    (hQ : TwoValuedCoupling D c a b Q) (hq : ∀ᵐ x ∂Q, q ∉ x.2.trace) :
    TwoValuedCoupling U c a b (Q.map fun x => (rf P x.1, tr D U (pn D q) U f g x.2)) := by
  have hQp := hQ.1
  have hT : Measurable (tr D U (pn D q) U f g) := meas_tr P.toU
  refine coup_of ((meas_rf P).comp measurable_fst) (hT.comp measurable_snd) ?_ ?_ fun B hB ψ => ?_
  · rw [← rf_law P hU c, ← hQ.2.1, Measure.map_map (meas_rf P) measurable_fst]; rfl
  · filter_upwards [hQ.2.2.1, hq] with x hx hxq
    exact ⟨(tr_valid P.toU).1, (tr_valid P.toU).2, tr_null P.toU hx.2.1, P.ring hxq hx.2.2.1,
      fun n hn => tr_label P.toU (P := fun t => t = c - a ∨ t = c + b) hx.2.2.2 hn⟩
  · have h1 := hQ.2.2.2 _ (hT hB) (pu P ψ)
    have h2 : ∀ x : Fld D × Layer, cis ((rf P x.1) ψ) = cis (x.1 (pu P ψ)) := fun x => by rw [rf_apply]
    simp only [Function.comp_apply, h2]
    refine Eq.trans h1 (integral_congr_ae (ae_of_all _ fun x => ?_))
    exact rch_pu P (P.cor_toU x.2) ψ

end CriticalFK.P201
