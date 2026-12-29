import CriticalFK.P25TransferSet
import SupercriticalConformalCovariance.BiLip.Port.Inverse

/-! P25: uniqueness and monotonicity of the two-valued sets of a bounded simply connected domain. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint TopologicalSpace
open SupercriticalConformalCovariance (IsConformalBijection confPushTest)
open SupercriticalConformalCovariance.ZBConformal
open InteractingSLE (hittingSigma)
open LQGMetric (measurable_distOn_iff measurable_distOn_apply CondIndepEv)
open scoped ENNReal
namespace CriticalFK.P25
open S10

variable {φ : ℂ → ℂ} {U : Window}

/-- The field is a function of the field in the half-plane. -/
theorem comap_fieldH (hφ : IsConformalBijection φ (points hWin) (points U)) {Ω : Type}
    (X : Ω → Fld U) (c : ℝ) : MeasurableSpace.comap X inferInstance ≤
      MeasurableSpace.comap (fun ω => fieldH hφ c (X ω)) inferInstance := by
  letI : MeasurableSpace Ω := MeasurableSpace.comap (fun ω => fieldH hφ c (X ω)) inferInstance
  refine measurable_iff_comap_le.1 (measurable_distOn_iff.2 fun θ => ?_)
  obtain ⟨ψ, hψ⟩ : ∃ ψ : HTest, confPushTest hφ ψ = θ :=
    ⟨_, SupercriticalConformalCovariance.BiLip.PortRev.confPushTest_inverse_right hφ θ⟩
  have e : (fun ω => X ω θ) = fun ω => fieldH hφ c (X ω) ψ + ∫ z, c * θ z := by
    funext ω; rw [fieldH_apply, hψ]; ring
  rw [e]
  exact ((measurable_distOn_apply ψ).comp (comap_measurable _)).add_const _

theorem setH_union (T T' : Set ℂ) : setH φ T ∪ setH φ T' = setH φ (T ∪ T') := by
  ext x; simp only [setH, mem_union, mem_inter_iff, mem_preimage]; tauto

theorem compl_nonempty (hb : Bornology.IsBounded (points U)) : ((points U)ᶜ).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, compl_empty_iff] at h
  rw [h] at hb
  exact NoncompactSpace.noncompact_univ (X := ℂ) (isCompact_of_isClosed_isBounded isClosed_univ hb)

theorem trace_eq {A A' : Layer} (h : ValidLayer U A) (h' : ValidLayer U A')
    (hs : A.trace ∩ points U ⊆ A'.trace ∩ points U) : A.trace ⊆ A'.trace := by
  intro x hx
  by_cases hxU : x ∈ points U
  · exact (hs ⟨hx, hxU⟩).1
  · refine h'.1 ⟨h.2.1 hx, ?_⟩
    rwa [show interior (points U) = points U from U.isOpen.interior_eq]

section Two
variable (hφ : IsConformalBijection φ (points hWin) (points U)) (hbd : Bornology.IsBounded (points U))
  {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → Fld U} {L L' : Ω → Layer} {c a b a' b' : ℝ}
include hφ hbd

theorem two_cells (hX : Measurable X) (hL : Measurable L) (hL' : Measurable L')
    (hP : TwoValuedCoupling U c a b (P.map fun ω => (X ω, L ω)))
    (hP' : TwoValuedCoupling U c a' b' (P.map fun ω => (X ω, L' ω))) :
    ∀ᵐ ω ∂P, ∀ y ∈ H \ (setH φ (L ω).trace ∪ setH φ (L' ω).trace),
      IsSimplyConnected (connectedComponentIn
        (H \ (setH φ (L ω).trace ∪ setH φ (L' ω).trace)) y) := by
  filter_upwards [ae_layer hX hL hP, ae_layer hX hL' hP'] with ω h1 h2
  rw [setH_union]
  refine setH_cells hφ hbd ((L ω).closed.isClosed.union (L' ω).closed.isClosed) ?_
  have e : (L ω).trace ∪ (L' ω).trace ∪ (points U)ᶜ =
      ((L ω).trace ∪ (points U)ᶜ) ∪ ((L' ω).trace ∪ (points U)ᶜ) := by
    ext x; simp only [mem_union]; tauto
  rw [e]
  obtain ⟨x, hx⟩ := compl_nonempty hbd
  exact h1.2.2.1.union ⟨x, Or.inr hx, Or.inr hx⟩ h2.2.2.1

theorem two_indep (hX : Measurable X) (hL : Measurable L)
    (hd : MeasurableSpace.comap L' inferInstance ≤ MeasurableSpace.comap X inferInstance) :
    CondIndepEv (MeasurableSpace.comap (fun ω => fieldH hφ c (X ω)) inferInstance)
      (MeasurableSpace.comap (fun ω => setH φ (L ω).trace) hittingSigma)
      (MeasurableSpace.comap (fun ω => setH φ (L' ω).trace) hittingSigma) P := by
  have h1 : Measurable fun ω => fieldH hφ c (X ω) := by
    refine measurable_distOn_iff.2 fun ψ => ?_
    simp only [fieldH_apply]
    exact ((measurable_distOn_apply _).comp hX).sub_const _
  have h2 : Measurable[mΩ, hittingSigma] fun ω => setH φ (L ω).trace := (measurable_setH hφ).comp hL
  refine (InteractingSLE.Sec6.condIndepEv_of_le_aeSigma h1.comap_le h2.comap_le ?_).symm
  have h3 : MeasurableSpace.comap (fun ω => setH φ (L' ω).trace) hittingSigma ≤
      MeasurableSpace.comap L' inferInstance := by
    refine @measurable_iff_comap_le _ _ (MeasurableSpace.comap L' inferInstance) hittingSigma _ |>.1 ?_
    exact (measurable_setH hφ).comp (comap_measurable L')
  refine (h3.trans (hd.trans (comap_fieldH hφ X c))).trans fun s hs => ⟨s, hs, EventuallyEqSet.rfl⟩

theorem two_subset (hX : Measurable X) (h1 : P.map X = gffLaw U fun _ => c) (hL : Measurable L)
    (hL' : Measurable L') (ha : 0 < a) (hb : 0 < b) (haa : a ≤ a') (hbb : b ≤ b')
    (hd : MeasurableSpace.comap L' inferInstance ≤ MeasurableSpace.comap X inferInstance)
    (hP : TwoValuedCoupling U c a b (P.map fun ω => (X ω, L ω)))
    (hP' : TwoValuedCoupling U c a' b' (P.map fun ω => (X ω, L' ω))) :
    ∀ᵐ ω ∂P, (L ω).trace ⊆ (L' ω).trace := by
  set m := max a' b' with hm
  have m1 : a' ≤ m := le_max_left _ _
  have m2 : b' ≤ m := le_max_right _ _
  have hm0 : 0 < m := by linarith
  have q1 : |a| ≤ m := by rw [abs_of_pos ha]; linarith
  have q2 : |b| ≤ m := by rw [abs_of_pos hb]; linarith
  have q3 : |a'| ≤ m := by rw [abs_of_pos (by linarith)]; linarith
  have q4 : |b'| ≤ m := by rw [abs_of_pos (by linarith)]; linarith
  have hA := ae_layer hX hL hP
  have hB := ae_layer hX hL' hP'
  have key := subset_of (isGFF_fieldH hφ hbd hX h1) (lset hφ hbd hX hL hm0.le q1 q2 hP)
    (lset hφ hbd hX hL' hm0.le q3 q4 hP') (two_indep hφ hbd hX hL hd)
    (two_cells hφ hbd hX hL hL' hP hP') hm0 (fun δ hδ z => ae_of_all _ fun ω => pt_bound hφ hm0.le _ δ hδ z)
    (fun δ hδ z => ae_of_all _ fun ω => pt_bound hφ hm0.le _ δ hδ z) (α := -a') (β := b')
    (by linarith)
    (hA.mono fun ω h y hy => by
      rcases val_two hφ q1 q2 h.2.2.2 y hy with h | h <;> rw [h] <;> constructor <;> linarith)
    (hB.mono fun ω h y hy => val_two hφ q3 q4 h.2.2.2 y hy)
    (hA.mono fun ω h => setH_null hφ h.2.1) (hB.mono fun ω h => setH_null hφ h.2.1)
  filter_upwards [key, hA, hB] with ω k1 k2 k3
  refine trace_eq k2.1 k3.1 ?_
  rintro w ⟨h1, h2⟩
  obtain ⟨x, hx, rfl⟩ := hφ.2.surjOn h2
  exact ⟨(k1 ⟨hx, h1⟩).2, h2⟩

theorem two_eq (hX : Measurable X) (h1 : P.map X = gffLaw U fun _ => c) (hL : Measurable L)
    (hL' : Measurable L') (ha : 0 < a) (hb : 0 < b)
    (hd : MeasurableSpace.comap L' inferInstance ≤ MeasurableSpace.comap X inferInstance)
    (hP : TwoValuedCoupling U c a b (P.map fun ω => (X ω, L ω)))
    (hP' : TwoValuedCoupling U c a b (P.map fun ω => (X ω, L' ω))) :
    ∀ᵐ ω ∂P, (L ω).trace = (L' ω).trace ∧ ∀ n, CellIndex U (L ω) n → (L ω).label n = (L' ω).label n := by
  set m := max a b with hm
  have m1 : a ≤ m := le_max_left _ _
  have m2 : b ≤ m := le_max_right _ _
  have hm0 : 0 < m := by linarith
  have q1 : |a| ≤ m := by rw [abs_of_pos ha]; linarith
  have q2 : |b| ≤ m := by rw [abs_of_pos hb]; linarith
  have hA := ae_layer hX hL hP
  have hB := ae_layer hX hL' hP'
  have key := eq_of (isGFF_fieldH hφ hbd hX h1) (lset hφ hbd hX hL hm0.le q1 q2 hP)
    (lset hφ hbd hX hL' hm0.le q1 q2 hP') (two_indep hφ hbd hX hL hd)
    (two_cells hφ hbd hX hL hL' hP hP') hm0 (fun δ hδ z => ae_of_all _ fun ω => pt_bound hφ hm0.le _ δ hδ z)
    (fun δ hδ z => ae_of_all _ fun ω => pt_bound hφ hm0.le _ δ hδ z) (α := -a) (β := b)
    (by linarith)
    (hA.mono fun ω h y hy => val_two hφ q1 q2 h.2.2.2 y hy)
    (hB.mono fun ω h y hy => val_two hφ q1 q2 h.2.2.2 y hy)
    (hA.mono fun ω h => setH_null hφ h.2.1) (hB.mono fun ω h => setH_null hφ h.2.1)
  filter_upwards [key, hA, hB] with ω k1 k2 k3
  have ht : (L ω).trace = (L' ω).trace :=
    (trace_eq k2.1 k3.1 (setH_injOn hφ k1.1).le).antisymm (trace_eq k3.1 k2.1 (setH_injOn hφ k1.1).ge)
  refine ⟨ht, fun n hn => ?_⟩
  have hn' : CellIndex U (L' ω) n := by
    have := hn
    simp only [CellIndex, rawCell] at this ⊢
    rwa [ht] at this
  obtain ⟨x, hx, hxn⟩ := hφ.2.surjOn hn.1.1
  have hxA : x ∈ H \ setH φ (L ω).trace := ⟨hx, fun h => hn.1.2 (hxn ▸ h.2)⟩
  have hv := k1.2 x hxA
  have r1 : rationalPoint n ∈ points (cell U (L ω) n) := by
    rw [P202.points_cell hn]; exact mem_connectedComponentIn hn.1
  have r2 : rationalPoint n ∈ points (cell U (L' ω) n) := by
    rw [P202.points_cell hn']; exact mem_connectedComponentIn hn'.1
  rw [valH, valH, hxn, lm_val q1 q2 k2.2.2.2 hn.1, lm_val q1 q2 k3.2.2.2 hn'.1,
    P202.layerMean_of_mem r1, P202.layerMean_of_mem r2] at hv
  linarith

end Two

theorem unique (U : Window) (hU : BoundedDisk U) (c a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b)
    (F : Fld U → Layer) (hF : TwoValuedMap U c a b F)
    (P : Measure (Fld U × Layer)) (hP : TwoValuedCoupling U c a b P) :
    ∀ᵐ x ∂P, x.2.trace = (F x.1).trace ∧
      ∀ n, CellIndex U x.2 n → x.2.label n = (F x.1).label n := by
  obtain ⟨φ, hφ⟩ := exists_chart hU
  have : IsProbabilityMeasure P := hP.1
  have e1 : (P.map fun x : Fld U × Layer => (x.1, x.2)) = P := by
    simp only [Prod.mk.eta]; exact Measure.map_id
  have e2 : (P.map fun x : Fld U × Layer => (x.1, F x.1)) =
      (gffLaw U fun _ => c).map fun h => (h, F h) := by
    have hm : Measurable fun h : Fld U => (h, F h) := measurable_id.prodMk hF.1
    rw [← hP.2.1, Measure.map_map hm measurable_fst]; rfl
  refine two_eq hφ hU.2 (X := Prod.fst) (L := Prod.snd) (L' := fun x => F x.1) measurable_fst hP.2.1
    measurable_snd (hF.1.comp measurable_fst) ha hb ?_ (e1.symm ▸ hP) (e2.symm ▸ hF.2)
  exact measurable_iff_comap_le.1 (hF.1.comp (comap_measurable _))

theorem monotone (U : Window) (hU : BoundedDisk U) (c a b a' b' : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hab : 2 * heightGap ≤ a + b) (haa : a ≤ a') (hbb : b ≤ b')
    (F F' : Fld U → Layer) (hF : TwoValuedMap U c a b F) (hF' : TwoValuedMap U c a' b' F') :
    ∀ᵐ h ∂gffLaw U (fun _ => c), (F h).trace ⊆ (F' h).trace := by
  obtain ⟨φ, hφ⟩ := exists_chart hU
  have : IsProbabilityMeasure (gffLaw U fun _ => c) :=
    P202.isProbability_gff (LQGMetric.zbAdmissible_of_isBounded hU.2) c
  refine two_subset hφ hU.2 (X := id) measurable_id Measure.map_id hF.1 hF'.1 ha hb haa hbb ?_ hF.2 hF'.2
  exact measurable_iff_comap_le.1 (hF'.1.comp (comap_measurable _))

end CriticalFK.P25
