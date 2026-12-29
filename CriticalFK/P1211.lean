import CriticalFK.P1211Side
import CriticalFK.P1065Plan
import CriticalFK.P1210Record

/-! P1211: **STAR on the sphere** (`CriticalFK.P1065.Gap7`). The failure of the containment
of windows is a measurable event; its mass is tested under the laws with a constant base. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Metric IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1211
open S10 P801 P1018 P1065 IGBlueprint.Lib
open LQGMetric (AEDeterminedSigma CondIndepEv)

local instance : StandardBorelSpace S10.Wall := P206.wall_standardBorel

theorem measurable_le_pair : MeasurableSet {q : Window × Window | q.1 ≤ q.2} := by
  have h : ∀ n, MeasurableSet {V : Window | (P201.bl n : Set ℂ) ⊆ points V} := fun n => by
    have h1 := (gen_meas (P201.bl n).isOpen).compl
    refine h1.congr ?_
    ext V
    exact not_nonempty_iff_eq_empty.trans sdiff_eq_empty
  have e : {q : Window × Window | q.1 ≤ q.2} = ⋂ n, ({q : Window × Window |
      (P201.bl n : Set ℂ) ⊆ points q.1}ᶜ ∪ {q | (P201.bl n : Set ℂ) ⊆ points q.2}) := by
    ext q
    simp only [mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro hq n
      by_cases h1 : (P201.bl n : Set ℂ) ⊆ points q.1
      · exact Or.inr (h1.trans hq)
      · exact Or.inl h1
    · intro hq z hz
      obtain ⟨n, hn, hs⟩ := P201.exists_bl q.1.isOpen hz
      exact (hq n).resolve_left (not_not_intro hs) hn
  rw [e]
  exact MeasurableSet.iInter fun n => ((h n).preimage measurable_fst).compl.union
    ((h n).preimage measurable_snd)

/-- Under a trivial record a recorded variable is constant. -/
theorem ae_const {Ω X : Type} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (hle : m ≤ mΩ) (h : ∀ E : Set Ω, MeasurableSet[m] E → P E = 0 ∨ P E = 1) {f : Ω → X}
    (hf : Measurable[m] f) : ∃ x, ∀ᵐ ω ∂P, f ω = x := by
  obtain ⟨x, hx⟩ := Filter.exists_eventuallyEq_const_of_forall_separating (l := ae P) (f := f)
    MeasurableSet (fun B hB => by
      rcases h _ (hf hB) with h0 | h1
      · right
        exact measure_eq_zero_iff_ae_notMem.1 h0
      · left
        exact (prob_compl_eq_zero_iff (hle _ (hf hB))).2 h1)
  exact ⟨x, hx⟩

/-- A trivial record is determined by every other one. -/
theorem trivial_det {Ω : Type} {m G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hle : m ≤ mΩ)
    (h : ∀ E : Set Ω, MeasurableSet[m] E → P E = 0 ∨ P E = 1) : AEDeterminedSigma m G P := by
  intro E hE
  rcases h E hE with h0 | h1
  · exact ⟨∅, @MeasurableSet.empty _ G, ae_eq_empty.2 h0⟩
  · exact ⟨univ, @MeasurableSet.univ _ G, ae_eq_univ.2 ((prob_compl_eq_zero_iff (hle _ hE)).2 h1)⟩

/-- **On failure the whole field is revealed.** -/
theorem reveal {Ω : Type} (ℛ : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {G B : Set Ω} {K g : Ω → PlaneField} {O : Ω → Window}
    {W : Ω → Window} (hR : FullRecordOn ℛ P ⊤ G K g O) (hB : MeasurableSet[ℛ] B) (hBG : B ⊆ G)
    (hW : Measurable[ℛ] W) (hO : ∀ ω ∈ B, O ω = W ω)
    (hA : ∀ᵐ ω ∂P, ω ∈ B → N22_1Fin.Anch (W ω)) :
    FullRecord (ℛ ⊔ MeasurableSpace.comap (fun ω => if ω ∈ B then 0 else K ω) inferInstance)
      P ⊤ K (fun ω => if ω ∈ B then g ω else K ω) (fun ω => if ω ∈ B then W ω else ⊥) := by
  have hle := hR.le
  have hBm : MeasurableSet B := hle _ hB
  have hsup : ℛ ⊔ MeasurableSpace.comap (fun ω => if ω ∈ B then 0 else K ω) inferInstance ≤ mΩ :=
    sup_le hle (measurable_iff_comap_le.1 (Measurable.ite hBm measurable_const hR.hm))
  refine ⟨hsup, hR.hm, ?_, ?_, ae_of_all _ fun _ => le_top, fun E hE φ => ?_⟩
  · have e : (fun ω => if ω ∈ B then g ω else K ω) =
        fun ω => if ω ∈ B then g ω else (if ω ∈ B then 0 else K ω) := by
      funext ω; split_ifs <;> rfl
    rw [e]
    refine Measurable.ite ((le_sup_left : ℛ ≤ _) _ hB) (hR.gm.mono le_sup_left le_rfl) ?_
    exact (comap_measurable (fun ω => if ω ∈ B then 0 else K ω)).mono le_sup_right le_rfl
  · exact (Measurable.ite hB hW measurable_const).mono le_sup_left le_rfl
  · have hEm : MeasurableSet E := hsup _ hE
    have h1 : MeasurableSet[ℛ] (E ∩ B) :=
      P1070.measurableSet_inter_of_sup hB (fun ω hω => ite_eq_left hω) hE
    have hK : Measurable fun ω => cis (K ω φ) :=
      N27_1Fin.cis_cont.measurable.comp ((LQGMetric.measurable_distOn_apply φ).comp hR.hm)
    have hi : Integrable (fun ω => cis (K ω φ)) P :=
      Integrable.of_bound hK.aestronglyMeasurable 1
        (ae_of_all _ fun _ => (N27_1Fin.norm_cis_one _).le)
    let F : Ω → ℂ := fun ω => charGaussian ((if ω ∈ B then g ω else K ω) φ)
      (greenCov (points (if ω ∈ B then W ω else ⊥)) φ φ)
    have e1 : ∫ ω in E ∩ B, cis (K ω φ) ∂P = ∫ ω in E ∩ B, F ω ∂P := by
      rw [hR.cond _ h1 (inter_subset_right.trans hBG) φ]
      refine setIntegral_congr_fun (hle _ h1) fun ω hω => ?_
      simp only [F, ite_eq_left hω.2, hO ω hω.2]
    have hF : ∀ ω ∈ E \ B, F ω = cis (K ω φ) := fun ω hω => by
      have h0 : points (⊥ : Window) = ∅ := rfl
      simp only [F, ite_eq_right hω.2, h0, N29_8Plane.greenCov_empty, charGaussian, cis]
      congr 1; push_cast; ring
    have hdF : ∫ ω in E \ B, cis (K ω φ) ∂P = ∫ ω in E \ B, F ω ∂P :=
      setIntegral_congr_fun (hEm.diff hBm) fun ω hω => (hF ω hω).symm
    have hFi : IntegrableOn F (E ∩ B) P := by
      have h2 : Integrable (P1210.gch B g W φ) P :=
        Integrable.of_bound (P1210.measurable_gch hBm (hR.gm.mono hle le_rfl)
          (hW.mono hle le_rfl) φ).aestronglyMeasurable 1
          (hA.mono fun ω h => P1210.norm_gch g φ h)
      refine h2.integrableOn.congr_fun (fun ω hω => ?_) (hle _ h1)
      simp only [F, P1210.gch, indicator_of_mem hω.2, ite_eq_left hω.2]
    have hFd : IntegrableOn F (E \ B) P :=
      hi.integrableOn.congr_fun (fun ω hω => (hF ω hω).symm) (hEm.diff hBm)
    have hFE : IntegrableOn F E P := by
      rw [← inter_union_sdiff E B]; exact hFi.union hFd
    show _ = ∫ ω in E, F ω ∂P
    rw [← integral_inter_add_sdiff hBm hi.integrableOn, ← integral_inter_add_sdiff hBm hFE,
      e1, hdF]

/-- The event on which the statement says something. -/
def Con (d : Overlap) : Set d.Ω :=
  {ω | ω ∈ d.G ∧ d.V ω ≤ d.U ω ∧ 2 * heightGap ≤ |d.gap ω|}

section Meas
variable {d : Overlap} {P : Measure d.Ω} {ℛ : Unit → MeasurableSpace d.Ω} {g : d.Ω → PlaneField}
  {v : d.Ω → ℂ → ℝ}

theorem meas_V (hm : IsMeeting d P (ℛ ()) g v) : Measurable[ℛ ()] d.V :=
  (P206.measurable_sideWindow d.oside).comp hm.measurable_other

theorem meas_wall (hm : IsMeeting d P (ℛ ()) g v) : Measurable[ℛ ()] d.wall :=
  hm.isBase.measurable_wall.mono hm.base_le le_rfl

theorem meas_gap (hm : IsMeeting d P (ℛ ()) g v) : Measurable[ℛ ()] d.gap := by
  have h1 := hm.measurable_other
  have h2 := hm.measurable_shifts
  have h3 := meas_wall hm
  let _ : MeasurableSpace d.Ω := ℛ ()
  exact (((P202.measurable_datum d.oside).comp h1).add
    ((measurable_from_top.comp h2).mul_const _)).sub ((P202.measurable_datum d.side).comp h3)

theorem meas_con (hm : IsMeeting d P (ℛ ()) g v) : MeasurableSet[ℛ ()] (Con d) := by
  have h1 : MeasurableSet[ℛ ()] d.G := FullRecordOn.success (mΩ := d.mΩ) hm.full
  have hV := meas_V hm
  have hW := meas_wall hm
  have hg := meas_gap hm
  let _ : MeasurableSpace d.Ω := ℛ ()
  have h2 : MeasurableSet {ω | d.V ω ≤ d.U ω} :=
    (hV.prodMk ((P206.measurable_sideWindow d.side).comp hW)) measurable_le_pair
  have h3 : MeasurableSet {ω | 2 * heightGap ≤ |d.gap ω|} := hg.abs measurableSet_Ici
  exact h1.inter (h2.inter h3)

/-- The containment for a constant base. -/
theorem frozen_star (hJ : FullRecordUnion) (hm : IsMeeting d P (ℛ ()) g v)
    (hb : MeetingBounds d P g v) (hf : Frozen d P) :
    ∀ᵐ ω ∂P, ω ∈ Con d → d.V ω ≤ d.childOpen ω := by
  have hB := hm.isBase
  have : IsProbabilityMeasure P := hB.probability
  have hbl : d.base ≤ d.mΩ := FullRecord.le (mΩ := d.mΩ) hB.full_base
  have hcl : d.child ≤ d.mΩ := FullRecord.le (mΩ := d.mΩ) hB.full_child
  have hRl : ℛ () ≤ d.mΩ := FullRecordOn.le (mΩ := d.mΩ) hm.full
  have hK : Measurable d.K := FullRecord.hm (mΩ := d.mΩ) hB.full_base
  obtain ⟨W, hW⟩ := ae_const (mΩ := d.mΩ) hbl hf hB.measurable_wall
  obtain ⟨m, hm0⟩ := ae_const (mΩ := d.mΩ) hbl hf (FullRecord.gm (mΩ := d.mΩ) hB.full_base)
  have hWv : W.Valid := by
    obtain ⟨ω, h1, h2⟩ := (hB.valid.and hW).exists
    exact h2 ▸ (h1.1.1 _ h1.2).1
  have hc : ∀ φ : PlaneTest, ∫ ω, cis (d.K ω φ) ∂P =
      charGaussian (m φ) (greenCov (points (sideWindow W d.side)) φ φ) := fun φ => by
    have h1 := FullRecord.cond (mΩ := d.mΩ) hB.full_base univ (@MeasurableSet.univ _ d.base) φ
    rw [setIntegral_univ, setIntegral_univ] at h1
    rw [h1, integral_congr_ae (g := fun _ =>
      charGaussian (m φ) (greenCov (points (sideWindow W d.side)) φ φ))]
    · simp
    · filter_upwards [hW, hm0] with ω h2 h3
      show charGaussian (d.baseMean ω φ) (greenCov (points (sideWindow (d.wall ω) d.side)) φ φ) = _
      rw [h2, h3]
  have hmc : ∀ φ : PlaneTest, tsupport φ ⊆ points (sideWindow W d.side) →
      m φ = W.datum d.side * mass φ := fun φ hφ => by
    obtain ⟨ω, h1, h2, h3⟩ := (hB.mean.and (hW.and hm0)).exists
    have := (h1 φ (by
      show tsupport φ ⊆ points (sideWindow (d.wall ω) d.side)
      rw [h2]; exact hφ)).1
    rwa [h2, h3] at this
  let 𝒦 : Unit → MeasurableSpace d.Ω := fun _ =>
    ℛ () ⊔ MeasurableSpace.comap (fun ω => if ω ∈ Con d then 0 else d.K ω) inferInstance
  have hRK : ℛ () ≤ 𝒦 () := le_sup_left
  have hrev : FullRecord (mΩ := d.mΩ) (𝒦 ()) P ⊤ d.K (fun ω => if ω ∈ Con d then g ω else d.K ω)
      (fun ω => if ω ∈ Con d then sideWindow (d.other ω) d.oside else ⊥) :=
    reveal (ℛ ()) (mΩ := d.mΩ) (W := d.V) hm.full (meas_con hm) (fun ω h => h.1) (meas_V hm)
      (fun ω h => inf_eq_right.2 h.2.1) (by
        filter_upwards [hm.valid] with ω h1 h2
        exact P1210.anch_of_le (P206.side_admissible (h1 h2.1) d.oside) le_rfl)
  have hi : CondIndepEv (MeasurableSpace.comap d.K inferInstance) d.child (𝒦 ()) P := by
    have h1 : CondIndepEv (MeasurableSpace.comap d.K inferInstance) d.child (ℛ ()) P :=
      condIndep_change (mΩ := d.mΩ) (sup_le hK.comap_le hbl) hK.comap_le hcl hRl
        (InteractingSLE.Sec7.Aux125Kernel.aeDeterminedSigma_sup
          (InteractingSLE.Sec7.Aux125Kernel.aeDeterminedSigma_of_le le_rfl)
          (trivial_det (mΩ := d.mΩ) hbl hf))
        (InteractingSLE.Sec7.Aux125Kernel.aeDeterminedSigma_of_le le_sup_left) hm.independent
    refine InteractingSLE.Sec7.Aux125Kernel.CondIndepEv.of_aeDeterminedSigma_right hK.comap_le
      hcl hRl h1 (InteractingSLE.Sec7.Aux125Kernel.aeDeterminedSigma_of_le (sup_le le_sup_left ?_))
    refine measurable_iff_comap_le.1 (Measurable.ite ((le_sup_left : ℛ () ≤ _) _ (meas_con hm))
      measurable_const ((comap_measurable d.K).mono le_sup_right le_rfl))
  refine frozen_le hJ (fun _ => d.child) 𝒦 (mΩ := d.mΩ) (t := d.oside) (S := d.system)
    (κ := d.heights) (V := d.other) (B := Con d) (A := d.childOpen)
    (e := fun ω => W.datum d.side + d.gap ω) hWv m hK hc hmc hB.full_child ?_ ?_ ?_ hrev
    (hRK _ (meas_con hm)) (hm.measurable_other.mono hRK le_rfl)
    (((meas_gap hm).const_add _).mono hRK le_rfl) ?_ hi
  · filter_upwards [hB.valid, hW] with ω h1 h2
    exact ⟨h1.1, h2 ▸ h1.2⟩
  · filter_upwards [hB.layer, hW] with ω h1 h2
    have h3 : d.U ω = sideWindow W d.side := by show sideWindow (d.wall ω) d.side = _; rw [h2]
    rw [h2, h3] at h1
    exact h1
  · filter_upwards [hB.mean, hW] with ω h1 h2 φ hφ
    have h3 : d.U ω = sideWindow W d.side := by show sideWindow (d.wall ω) d.side = _; rw [h2]
    have h4 := (h1 φ (by rw [h3]; exact hφ)).2
    rwa [h2] at h4
  · filter_upwards [hm.valid, hm.mean, hb, hW] with ω h1 h2 h3 h4 hω
    have h5 : d.U ω = sideWindow W d.side := by show sideWindow (d.wall ω) d.side = _; rw [h4]
    refine ⟨h1 hω.1, h5 ▸ hω.2.1, ?_, fun φ hφ => ?_⟩
    · rw [add_sub_cancel_left]; exact hω.2.2
    · have h6 := (h3 hω.1).2.1 hω.2.1
      rw [ite_eq_left hω, (h2 hω.1).2 φ fun z hz => ⟨hω.2.1 (hφ hz), hφ hz⟩]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      by_cases hz : z ∈ points (d.V ω)
      · show v ω z * φ z = _
        rw [h6 z hz, h4]
      · have : φ z = 0 := image_eq_zero_of_notMem_tsupport fun h => hz (hφ h)
        simp only [this, mul_zero]

end Meas

/-- **STAR on the sphere.** -/
theorem Gap7_of : CriticalFK.P1065.Gap7 := by
  intro _ hJ hfr d P ℛ g v hm hb
  let ℛ' : Unit → MeasurableSpace d.Ω := fun _ => ℛ
  have hm' : IsMeeting d P (ℛ' ()) g v := hm
  let N : Set d.Ω := {ω | ω ∈ Con d ∧ ¬ d.V ω ≤ d.childOpen ω}
  have hle : ℛ ≤ d.mΩ := FullRecordOn.le (mΩ := d.mΩ) hm.full
  have hco : Measurable[d.mΩ] d.childOpen :=
    (FullRecord.om (mΩ := d.mΩ) hm.isBase.full_child).mono
      (FullRecord.le (mΩ := d.mΩ) hm.isBase.full_child) le_rfl
  have hN : MeasurableSet[d.mΩ] N :=
    (hle _ (meas_con hm')).inter
      (((((meas_V hm').mono hle le_rfl).prodMk hco) measurable_le_pair).compl)
  have h0 : P N = 0 := by
    by_contra hne
    obtain ⟨P', h1, h2, h3, h4⟩ := hfr d P ℛ g v hm hb N hN (pos_iff_ne_zero.2 hne)
    have h5 := frozen_star (ℛ := ℛ') hJ.1 h1 h2 h3
    refine h4.ne' (measure_mono_null (fun ω hω => ?_) (ae_iff.1 h5))
    exact fun h => hω.2 (h hω.1)
  have h1 : ∀ᵐ ω ∂P, ω ∉ N := measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [h1, hm.isBase.valid, hm.isBase.layer, hm.valid] with ω h2 h3 h4 h5 hG hsub hgap
  have hsub' : d.V ω ≤ d.U ω := fun z hz => by
    have hz' : z ∈ points (sideWindow (d.other ω) d.oside) := hz
    rw [P206.points_side] at hz'
    show z ∈ points (sideWindow (d.wall ω) d.side)
    rw [P206.points_side]
    exact hsub hz'
  have h6 : d.V ω ≤ d.childOpen ω := by
    by_contra hn
    exact h2 ⟨⟨hG, hsub', hgap⟩, hn⟩
  rw [h4.1] at h6
  exact star_of_window h3.1 h3.2 (h5 hG) h6

#print axioms Gap7_of

end CriticalFK.P1211
