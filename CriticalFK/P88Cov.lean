import CriticalFK.P88Mix
import CriticalFK.P88Resample
import CriticalFK.P88Fin
import CriticalFK.P88Pull

/-! P88, part J: for almost every automorphism the boundary measure read in the moved
chart is the boundary measure read in the given chart. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P88
open S04

/-! ### The moved field is in the class up to both rays -/

theorem edge_glue {μ : Measure HField} (h : ∀ u v : ℝ, LocGFFEdge hWin (Ioo u v) μ) (J : Set ℝ) : LocGFFEdge hWin J μ := by
  refine S03S2.locGFFEdge_of fun x _ => ?_
  obtain ⟨ρ, hρ, h1⟩ := S03S2.edge_pt (h (x - 1) (x + 1)) (x := x) ⟨by linarith, by linarith⟩
  exact ⟨ρ, hρ, h1 ρ le_rfl⟩

theorem edge_anti {U : Window} {μ : Measure (Fld U)} {I J : Set ℝ} (h : LocGFFEdge U J μ) (hI : I ⊆ J) : LocGFFEdge U I μ := by
  obtain ⟨x, r, h1, h2, h3⟩ := h
  exact ⟨x, r, h1, hI.trans h2, h3⟩

/-- The law of the disk field moved by a random automorphism. -/
def movedLaw (γ s : ℝ) : Measure HField := (automorphismLaw.prod (diskHalfLaw γ s)).map fun p => moved γ p.1 p.2

variable {γ s : ℝ}

theorem moved_prob [IsProbabilityMeasure (diskHalfLaw γ s)] : IsProbabilityMeasure (movedLaw γ s) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_moved γ).aemeasurable).2 inferInstance

theorem moved_edge (hs : 0 < s) [IsProbabilityMeasure (diskHalfLaw γ s)] (hM : MarkingIdentity γ s)
    (hk : ∀ᵐ k ∂diskHalfLaw γ s, GoodLen γ s k) (J : Set ℝ) : LocGFFEdge hWin J (movedLaw γ s) := by
  refine edge_glue (fun u v => ?_) J
  have hb : Ioo u v ⊆ Icc u v := Ioo_subset_Icc_self
  have mJ : MeasurableSet (NoMark (Ioo u v)) := measurable_noMark measurableSet_Ioo
  have hv := measurable_moved γ
  have key : ∀ S, MeasurableSet S → automorphismLaw.prod (diskHalfLaw γ s) {p | p.1 ∈ NoMark (Ioo u v) ∧ moved γ p.1 p.2 ∈ S} = 0 →
      automorphismLaw.prod (diskHalfLaw γ s) {p | moved γ p.1 p.2 ∈ S} = 0 := fun S hS h =>
    mark_ac hs hM hk hS measurableSet_Ioo hb h
  have h0 : automorphismLaw (NoMark (Ioo u v)) ≠ 0 := fun h => by
    have h1 := key univ MeasurableSet.univ (by
      have e : {p : DiskAut × HField | p.1 ∈ NoMark (Ioo u v) ∧ moved γ p.1 p.2 ∈ univ} = NoMark (Ioo u v) ×ˢ univ := by
        ext p; simp
      rw [e, Measure.prod_prod, h, zero_mul])
    simp at h1
  have : IsProbabilityMeasure (cond automorphismLaw (NoMark (Ioo u v))) := cond_isProbabilityMeasure h0
  have hm : ∀ᵐ g ∂cond automorphismLaw (NoMark (Ioo u v)), g ∈ NoMark (Ioo u v) := ae_cond_mem mJ
  refine S03S2.edge_mono (mix_edge γ s isOpen_Ioo hm) ?_
  refine Measure.AbsolutelyContinuous.mk fun S hS h => ?_
  unfold movedLaw
  rw [Measure.map_apply hv hS] at h ⊢
  refine key S hS ?_
  have e1 : (cond automorphismLaw (NoMark (Ioo u v))).prod (diskHalfLaw γ s) =
      (automorphismLaw (NoMark (Ioo u v)))⁻¹ • (automorphismLaw.prod (diskHalfLaw γ s)).restrict (NoMark (Ioo u v) ×ˢ univ) := by
    unfold ProbabilityTheory.cond
    rw [Measure.prod_smul_left, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [e1, Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h
  have h2 := h.resolve_left (ENNReal.inv_ne_zero.2 (measure_ne_top _ _))
  rw [Measure.restrict_apply (hv hS)] at h2
  refine measure_mono_null (fun p hp => ?_) h2
  exact ⟨hp.2, hp.1, mem_univ _⟩

theorem one_edge {g : DiskAut} {J : Set ℝ} (hJ : IsOpen J) (hg : g ∈ NoMark J) :
    LocGFFEdge hWin J ((diskHalfLaw γ s).map (moved γ g)) := by
  have := half_fin γ s
  have h := mix_edge (m' := Measure.dirac g) γ s hJ ((ae_dirac_iff (by
    have e : {x : DiskAut | x ∈ NoMark J} = NoMark J := rfl
    exact e ▸ measurable_noMark hJ.measurableSet)).2 hg)
  rw [Measure.dirac_prod, Measure.map_map (measurable_moved γ) measurable_prodMk_left] at h
  exact h

theorem half_edge_law (γ s : ℝ) : LocGFFEdge hWin {0}ᶜ (diskHalfLaw γ s) := by
  refine S03S2.edge_mono (P91.edge_law γ (measurable_shiftConst γ s)) ?_
  exact (shape_ac γ).map (measurable_halfSample γ s)

/-! ### Two packets of L4.5 in one form -/

def lenOn (γ : ℝ) (I : Set ℝ) (h : HField) : Measure ℝ := ENNReal.ofReal (boundaryScale γ) • boundaryInitial γ I h

theorem mob_packet (hγ : S04.Subcritical γ ∨ γ = 2) (hc : U4_3_critical_covariance) {P : Measure HField}
    (hP : IsProbabilityMeasure P) {a b c d : ℝ} (hdet : a * d - b * c = 1) {I : Set ℝ} (hI : IsOpen I)
    (h1 : I ⊆ okSet a b c d) (hL : LocGFFEdge hWin {0}ᶜ P) (hK : LocGFFEdge hWin I (P.map (chg γ hWin (mob a b c d)))) :
    ∀ᵐ k ∂P, ∀ B ⊆ I, MeasurableSet B →
      lenOn γ I (chg γ hWin (mob a b c d) k) B = halfLength γ k ((fun x => (a * x + b) / (c * x + d)) '' B) := by
  let C : Collar hWin hWin I {0}ᶜ := mobCollar hdet hI (fun x hx => (h1 hx).2.1) (fun x hx => (h1 hx).2.2)
  have hC : MeasurableCollar fun _ : HField => C := mobCollar_meas hdet hI _ _
  have hf : Conf (mob a b c d) hWin hWin := mob_conf hdet
  have mK : Measurable (chg γ hWin (mob a b c d) : HField → HField) := measurable_chg γ hf
  have h0 : FlatEdge hWin ({0}ᶜ : Set ℝ) := half_edge_open isOpen_compl_singleton
  have hL' : LocGFFEdge hWin {0}ᶜ (P.map id) := by rw [Measure.map_id]; exact hL
  have hp : ∀ᵐ k ∂P, PullAdd C.map (corr γ C.map) (id k) (chg γ hWin (mob a b c d) k) :=
    Eventually.of_forall fun k => pullAdd_chg γ hf k
  have key : ∀ᵐ k ∂P, lenOn γ I (chg γ hWin (mob a b c d) k) = boundaryPull C (halfLength γ k) := by
    rcases hγ with hγ | rfl
    · exact L4_5_boundary_subcritical_of γ hγ HField _ P hP hWin hWin I {0}ᶜ id (chg γ hWin (mob a b c d)) (fun _ => C)
        h0 measurable_id mK hC hL' hK hp
    · have hq : corr 2 C.map = fun z => 2 * Real.log ‖deriv C.map z‖ := by
        funext z; unfold corr Q QuantumZipper.Qc; norm_num
      rw [hq] at hp
      have h2 := L4_5_boundary_critical_of hc HField _ P hP hWin hWin I {0}ᶜ id (chg 2 hWin (mob a b c d)) (fun _ => C)
        h0 measurable_id mK hC hL' hK hp
      have e1 : boundaryScale 2 = boundaryScaleCritical := ite_eq_left rfl
      have e2 : ∀ (I' : Set ℝ) (k' : HField), boundaryInitial 2 I' k' = boundaryCritical hWin I' k' := fun I' k' => ite_eq_left rfl
      filter_upwards [h2] with k hk
      unfold lenOn halfLength
      rw [e1, e2, e2]; exact hk
  filter_upwards [key] with k hk B hB mB
  rw [hk]
  exact boundaryPull_apply h0 C _ mB hB

/-- The edge measure of a small edge is the restriction. -/
theorem id_packet (hγ : S04.Subcritical γ ∨ γ = 2) (hc : U4_3_critical_covariance) {P : Measure HField}
    (hP : IsProbabilityMeasure P) {I : Set ℝ} (hI : IsOpen I) (h1 : I ⊆ {0}ᶜ) (hL : LocGFFEdge hWin {0}ᶜ P) :
    ∀ᵐ k ∂P, ∀ B ⊆ I, MeasurableSet B → lenOn γ I k B = halfLength γ k B := by
  have hdet : (1:ℝ) * 1 - 0 * 0 = 1 := by norm_num
  have e : (chg γ hWin (mob 1 0 0 1) : HField → HField) = id := by
    funext k; rw [mob_id]; exact MoT.chg_id γ k
  have h := mob_packet hγ hc hP hdet hI (fun x hx => ⟨h1 hx, by norm_num, by simpa using h1 hx⟩) hL
    (by rw [e, Measure.map_id]; exact edge_anti hL h1)
  filter_upwards [h] with k hk B hB mB
  have h2 := hk B hB mB
  rw [e] at h2
  rw [show lenOn γ I k B = lenOn γ I (id k) B from rfl, h2]
  congr 1
  simp

/-- No atoms, for every law of the class. -/
theorem no_atoms (hγ : S04.Subcritical γ ∨ γ = 2) (hu : U4_2_local_chaos) {P : Measure HField} (hP : IsProbabilityMeasure P)
    (hL : LocGFFEdge hWin {0}ᶜ P) : ∀ᵐ k ∂P, ∀ x, halfLength γ k {x} = 0 := by
  have h0 : FlatEdge hWin ({0}ᶜ : Set ℝ) := half_edge_open isOpen_compl_singleton
  rcases hγ with hγ | rfl
  · filter_upwards [(S03A5.diffuse_support (P90.sub_mem hγ)).2 hWin {0}ᶜ P h0 hL] with k hk x
    unfold halfLength boundaryInitial boundaryBelow
    rw [ite_eq_right hγ.2.ne, Measure.smul_apply, Measure.smul_apply, hk.1 x, smul_zero, smul_zero]
  · filter_upwards [(hu.1 hWin {0}ᶜ h0).2 P hP hL] with k hk x
    unfold halfLength boundaryInitial
    rw [ite_eq_left rfl, Measure.smul_apply, hk.1 x, smul_zero]

/-- **The reading in almost every moved chart.** -/
theorem reading_moved (hγ : S04.Subcritical γ ∨ γ = 2) (hs : 0 < s) (hc : U4_3_critical_covariance) (hu : U4_2_local_chaos)
    (hM : MarkingIdentity γ s) (hk : ∀ᵐ k ∂diskHalfLaw γ s, GoodLen γ s k) :
    ∀ᵐ g ∂automorphismLaw, ∀ᵐ k ∂diskHalfLaw γ s,
      (halfLength γ (moved γ g k)).map (fun x : ℝ => autMap g (S04.cayley x)) = (halfLength γ k).map fun x : ℝ => S04.cayley x := by
  have hP := half_prob hγ s
  have hP' : IsProbabilityMeasure (movedLaw γ s) := moved_prob
  have hE := moved_edge hs hM hk {0}ᶜ
  have hv := measurable_moved γ
  have h1 : ∀ᵐ k' ∂movedLaw γ s, ∀ p q : ℚ, Ioo (p:ℝ) q ⊆ {0}ᶜ → ∀ B ⊆ Ioo (p:ℝ) q, MeasurableSet B →
      lenOn γ (Ioo (p:ℝ) q) k' B = halfLength γ k' B :=
    ae_all_iff.2 fun p => ae_all_iff.2 fun q => by
      by_cases h : Ioo (p:ℝ) q ⊆ {0}ᶜ
      · exact (id_packet hγ hc hP' isOpen_Ioo h hE).mono fun k' h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' h
  have h2 := no_atoms hγ hu hP' hE
  have h3 := Measure.ae_ae_of_ae_prod (ae_of_ae_map hv.aemeasurable (h1.and h2))
  have h4 := no_atoms hγ hu hP (half_edge_law γ s)
  filter_upwards [h3] with g hg
  obtain ⟨a, b, c, d, hdet, rfl⟩ := exists_mat g
  have e : (moved γ (ofMat hdet) : HField → HField) = chg γ hWin (mob a b c d) :=
    funext fun k => S03S2.chg_congr' γ (act_ofMat hdet) k
  have h5 : ∀ᵐ k ∂diskHalfLaw γ s, ∀ p q : ℚ, Ioo (p:ℝ) q ⊆ okSet a b c d → ∀ B ⊆ Ioo (p:ℝ) q, MeasurableSet B →
      lenOn γ (Ioo (p:ℝ) q) (moved γ (ofMat hdet) k) B = halfLength γ k ((fun x => (a * x + b) / (c * x + d)) '' B) :=
    ae_all_iff.2 fun p => ae_all_iff.2 fun q => by
      by_cases h : Ioo (p:ℝ) q ⊆ okSet a b c d
      · have h6 := one_edge (γ := γ) (s := s) (g := ofMat hdet) isOpen_Ioo (J := Ioo (p:ℝ) q) fun x hx => reg_of_ok hdet (h hx)
        rw [e] at h6 ⊢
        exact (mob_packet hγ hc hP hdet isOpen_Ioo h (half_edge_law γ s) h6).mono fun k' h' _ => h'
      · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [hg, h4, h5] with k h6 h7 h8
  refine same_image hdet h7 h6.2 fun p q hpq B hB mB => ?_
  rw [← h6.1 p q (hpq.trans fun x hx => hx.1) B hB mB, h8 p q hpq B hB mB]

end CriticalFK.P88
