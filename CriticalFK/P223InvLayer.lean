import CriticalFK.P223InvTopo
import CriticalFK.P212Invariance
import CriticalFK.P214Point
import CriticalFK.P202Lift
import CriticalFK.P223Standard

/-! P223: two-valued sets and the inversion. The image of the two-valued set of a bounded window is the two-valued set
of the image window for the image field (from the uniqueness clause). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric LQGMetric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10
variable {w : ℂ}

/-- The image of a layer. -/
def pushK (w : ℂ) (F : Window) (A : Layer) : Layer :=
  ⟨⟨closure (ret w '' (A.trace \ {0})), isClosed_closure⟩, fun n => layerMean F A (inv w (rationalPoint n))⟩

theorem measurable_pushK (F : Window) : Measurable (pushK w F) := by
  refine P212.measurable_layer_of (fun O hO => ?_) fun n => ?_
  · have : {A : Layer | ((pushK w F A).trace ∩ O).Nonempty} =
        {A : Layer | (A.trace ∩ ({0}ᶜ ∩ ret w ⁻¹' O)).Nonempty} := by
      ext A
      show (closure (ret w '' (A.trace \ {0})) ∩ O).Nonempty ↔ _
      rw [closure_inter_open_nonempty_iff hO]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, h⟩; exact ⟨z, hz.1, hz.2, h⟩
      · rintro ⟨z, hz, h0, h⟩; exact ⟨_, ⟨z, ⟨hz, h0⟩, rfl⟩, h⟩
    rw [this]
    exact P202.measurable_layer_hit (ContinuousOn.isOpen_inter_preimage
      (fun z hz => (diff_ret hz).continuousAt.continuousWithinAt) isClosed_singleton.isOpen_compl hO)
  · have h : Measurable fun A : Layer => (((F, A), inv w (rationalPoint n)) : (Window × Layer) × ℂ) :=
      ((measurable_const (a := F)).prodMk measurable_id).prodMk measurable_const
    have h2 := P202.measurable_layerMean
    generalize hg : (fun p : (Window × Layer) × ℂ => layerMean p.1.1 p.1.2 p.2) = g at h2
    have e : (fun A : Layer => (pushK w F A).label n) = fun A => g ((F, A), inv w (rationalPoint n)) := by
      rw [← hg]; rfl
    rw [e]
    exact h2.comp h

/-- The complement of a layer in its window. -/
def offW (F : Window) (A : Layer) : Window := ⟨points F \ A.trace, P202.off_open F A⟩

theorem cell_congr {U : Window} {A B : Layer} (h : A.trace = B.trace) (n : ℕ) :
    (CellIndex U A n ↔ CellIndex U B n) ∧ cell U A n = cell U B n := by
  have e : ∀ m, rawCell U A m = rawCell U B m := fun m => by unfold rawCell; rw [h]
  have e1 : CellIndex U A n ↔ CellIndex U B n := by unfold CellIndex; simp only [h, e]
  refine ⟨e1, ?_⟩
  unfold cell; simp only [e1, e]

theorem mean_zero {V : Window} {A : Layer} {z : ℂ} (h : z ∈ A.trace) : layerMean V A z = 0 := by
  unfold layerMean
  rw [ite_eq_right]
  rintro ⟨n, hn⟩
  exact (interior_subset (P202.cell_le V A n hn).2 : z ∈ A.traceᶜ) h

section
variable {F : Window} {A : Layer} (hb : Bornology.IsBounded (points F)) (hcl : A.trace ⊆ closure (points F))
  (h0 : (0 : ℂ) ∉ A.trace)
include hb hcl h0

theorem mem_push {z : ℂ} : z ∈ (pushK w F A).trace ↔ inv w z ∈ A.trace := by
  have hc : IsCompact A.trace := Metric.isCompact_of_isClosed_isBounded A.closed.isClosed (hb.closure.subset hcl)
  have e : A.trace \ {0} = A.trace := sdiff_singleton_eq_self h0
  have h1 : IsClosed (ret w '' A.trace) :=
    (hc.image_of_continuousOn fun u hu => (diff_ret fun h => h0 (h ▸ hu)).continuousAt.continuousWithinAt).isClosed
  show z ∈ closure (ret w '' (A.trace \ {0})) ↔ _
  rw [e, h1.closure_eq]
  constructor
  · rintro ⟨u, hu, rfl⟩; rwa [inv_ret]
  · intro h; exact ⟨_, h, ret_inv w z⟩

theorem push_off : points (dn w F) \ (pushK w F A).trace = points (dn w (offW F A)) := by
  ext z
  exact ⟨fun h => ⟨h.1.1, h.1.2, fun h' => h.2 ((mem_push hb hcl h0).2 h')⟩,
    fun h => ⟨⟨h.1, h.2.1⟩, fun h' => h.2.2 ((mem_push hb hcl h0).1 h')⟩⟩

theorem cell_push {n : ℕ} (hn : CellIndex (dn w F) (pushK w F A) n) : ∃ j, CellIndex F A j ∧
    cell (dn w F) (pushK w F A) n = dn w (cell F A j) ∧ (pushK w F A).label n = A.label j := by
  have h1 := hn.1
  rw [push_off hb hcl h0] at h1
  obtain ⟨j, hj⟩ := P202.exists_cell (V := F) (A := A) h1.2
  have hi := P202.index_of_mem hj
  refine ⟨j, hi, TopologicalSpace.Opens.ext ?_, P202.layerMean_of_mem hj⟩
  show points (cell (dn w F) (pushK w F A) n) = points (dn w (cell F A j))
  rw [P202.points_cell hn, push_off hb hcl h0, dn_comp _ h1]
  have hj' := hj
  rw [P202.points_cell hi] at hj'
  ext x
  show _ ↔ x ≠ w ∧ inv w x ∈ points (cell F A j)
  rw [P202.points_cell hi, connectedComponentIn_eq hj']; rfl

theorem mean_push {z : ℂ} (hz : z ∈ points (dn w F)) :
    layerMean (dn w F) (pushK w F A) z = layerMean F A (inv w z) := by
  by_cases h : inv w z ∈ A.trace
  · rw [mean_zero h, mean_zero ((mem_push hb hcl h0).2 h)]
  · obtain ⟨n, hn⟩ := P202.exists_cell (V := dn w F) (A := pushK w F A) ⟨hz, fun h' => h ((mem_push hb hcl h0).1 h')⟩
    obtain ⟨j, hj, e1, e2⟩ := cell_push hb hcl h0 (P202.index_of_mem hn)
    have h2 : inv w z ∈ points (cell F A j) := by
      rw [e1] at hn; exact hn.2
    rw [P202.layerMean_of_mem hn, P202.layerMean_of_mem h2, e2]

theorem lawC_push (φ : Test (dn w F)) : P212.lawC F (tst w F φ) A = P212.lawC (dn w F) φ (pushK w F A) := by
  unfold P212.lawC
  rw [int_tst, push_off hb hcl h0]
  have h1 := green_tst (F := F) (G := offW F A) (fun _ h => h.1) φ
  rw [show points F \ A.trace = points (offW F A) from rfl, h1]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ points (dn w F)
  · show _ * φ x = _ * φ x
    rw [mean_push hb hcl h0 hx]
  · show _ * φ x = _ * φ x
    rw [P212.test_zero φ hx, mul_zero, mul_zero]

theorem good_push {m a b : ℝ} (hA : P212.GoodL F m a b A) : P212.GoodL (dn w F) m a b (pushK w F A) := by
  have h0F : (0 : ℂ) ∈ points F ∨ (0 : ℂ) ∉ closure (points F) := by
    by_cases h : (0 : ℂ) ∈ points F
    · exact Or.inl h
    · refine Or.inr fun h2 => h0 (hA.1.1 ?_)
      rw [frontier, show interior (points F) = points F from F.isOpen.interior_eq]; exact ⟨h2, h⟩
  have hwc : ∀ x ∈ closure (points (dn w F)), x ≠ w := by
    rintro x hx rfl
    obtain ⟨R, hR0, hR⟩ := hb.subset_ball_lt 0 0
    obtain ⟨z, hz1, hz2⟩ := Metric.mem_closure_iff.1 hx R⁻¹ (by positivity)
    have h1 := hR hz1.2
    unfold inv at h1
    rw [mem_ball_zero_iff, norm_inv] at h1
    rw [dist_comm, dist_eq_norm] at hz2
    have h2 : 0 < ‖z - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hz1.1)
    exact absurd ((inv_lt_comm₀ h2 hR0).1 h1) (not_lt.2 hz2.le)
  have hfr : frontier (points (dn w F)) ⊆ (pushK w F A).trace := by
    intro x hx
    rw [frontier, show interior (points (dn w F)) = points (dn w F) from (dn w F).isOpen.interior_eq] at hx
    have hxw := hwc x hx.1
    refine (mem_push hb hcl h0).2 (hA.1.1 ?_)
    rw [frontier, show interior (points F) = points F from F.isOpen.interior_eq]
    refine ⟨?_, fun h => hx.2 ⟨hxw, h⟩⟩
    have h1 := (diff_inv hxw).continuousAt.continuousWithinAt.mem_closure_image (s := points (dn w F)) hx.1
    exact closure_mono (by rintro _ ⟨z, hz, rfl⟩; exact hz.2) h1
  refine ⟨P212.valid_of hfr ?_, ?_, ?_, fun n hn => ?_⟩
  · intro x hx
    have h1 := (mem_push hb hcl h0).1 hx
    have hne : inv w x ≠ 0 := fun h => h0 (h ▸ h1)
    have h2 : inv w x ∈ closure (points F \ {0}) := by
      rw [Set.sdiff_eq]
      exact isOpen_compl_singleton.closure_inter ⟨hcl h1, hne⟩
    have h3 := (diff_ret (w := w) hne).continuousAt.continuousWithinAt.mem_closure_image h2
    rwa [ret_inv, ← dn_image] at h3
  · have e : (pushK w F A).trace ∩ points (dn w F) ⊆ ret w '' (A.trace ∩ points F) := by
      rintro x ⟨h1, h2⟩
      exact ⟨inv w x, ⟨(mem_push hb hcl h0).1 h1, h2.2⟩, ret_inv w x⟩
    refine measure_mono_null e (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun u hu => ?_) hA.2.1)
    exact ((diff_ret fun h => h0 (h ▸ hu.1)).restrictScalars ℝ).differentiableWithinAt
  · have e1 : ∀ S T : Set ℂ, T ∪ Sᶜ = (S \ T)ᶜ := fun S T => by
      rw [Set.sdiff_eq, compl_inter, compl_compl, union_comm]
    rw [e1, push_off hb hcl h0]
    refine dn_compl (G := offW F A) (hb.subset fun _ h => h.1) ?_ ?_
    · have h2 := hA.2.2.1.isPreconnected
      rw [e1] at h2; exact h2
    · exact h0F.imp (fun h => ⟨h, h0⟩) fun h h2 => h (closure_mono (fun _ h => h.1) h2)
  · obtain ⟨j, hj, -, hl⟩ := cell_push hb hcl h0 hn
    rw [hl]; exact hA.2.2.2 j hj
end

/-- The image of the coupling. -/
theorem push_coupling {F : Window} (hF : ZBAdmissible F) (hb : Bornology.IsBounded (points F)) {m a b : ℝ}
    {H : Fld F → Layer} (hH : TwoValuedMap F m a b H) (h0 : ∀ᵐ T ∂gffLaw F (fun _ => m), (0 : ℂ) ∉ (H T).trace) :
    TwoValuedCoupling (dn w F) m a b ((gffLaw F fun _ => m).map fun T => (Ph w F T, pushK w F (H T))) := by
  let _ : StandardBorelSpace (Fld F) := LQGMetric.standardBorelSpace_distOn _
  have hP := P202.isProbability_gff hF m
  have hne : Nonempty (Fld F) := ⟨0⟩
  have := layer_standardBorel
  have h2 : Measurable fun T => pushK w F (H T) := (measurable_pushK F).comp hH.1
  have hr : Measurable fun T => (Ph w F T, pushK w F (H T)) := (measurable_Ph F).prodMk h2
  obtain ⟨ha, hc⟩ := P212.map_spec hH
  refine ⟨(Measure.isProbabilityMeasure_map_iff hr.aemeasurable).2 hP, ?_, ?_, fun B hB φ => ?_⟩
  · rw [Measure.map_map measurable_fst hr]; exact Ph_law hF m
  · refine P202.ae_map_of hr (G := fun x => P212.GoodL (dn w F) m a b x.2) ?_
    filter_upwards [ha, h0] with T h3 h4 using good_push hb h3.1.2.1 h4 h3
  · have e1 : ∫ x in Prod.snd ⁻¹' B, cis (x.1 φ) ∂((gffLaw F fun _ => m).map fun T => (Ph w F T, pushK w F (H T))) =
        ∫ T in (fun T => pushK w F (H T)) ⁻¹' B, cis (Ph w F T φ) ∂gffLaw F fun _ => m :=
      setIntegral_map (measurable_snd hB) ((P212.meas_char φ).comp measurable_fst).aestronglyMeasurable hr.aemeasurable
    have e2 : ∫ x in Prod.snd ⁻¹' B, P212.lawC (dn w F) φ x.2 ∂((gffLaw F fun _ => m).map fun T =>
          (Ph w F T, pushK w F (H T))) =
        ∫ T in (fun T => pushK w F (H T)) ⁻¹' B, P212.lawC (dn w F) φ (pushK w F (H T)) ∂gffLaw F fun _ => m :=
      setIntegral_map (measurable_snd hB) ((P212.aesm_lawC _ φ).comp_measurable measurable_snd) hr.aemeasurable
    refine e1.trans (Eq.trans ?_ e2.symm)
    have h5 := hc _ (measurable_pushK (w := w) F hB) (tst w F φ)
    simp_rw [Ph_apply]
    refine h5.trans (integral_congr_ae (ae_restrict_of_ae ?_))
    filter_upwards [ha, h0] with T h3 h4 using lawC_push hb h3.1.2.1 h4 φ

theorem ae_no_origin {F : Window} (hF : IsDirichletDomain F) {m a b : ℝ} {H : Fld F → Layer} (hH : TwoValuedMap F m a b H)
    (h0 : (0 : ℂ) ∈ points F ∨ (0 : ℂ) ∉ closure (points F)) : ∀ᵐ T ∂gffLaw F (fun _ => m), (0 : ℂ) ∉ (H T).trace := by
  have hr : Measurable fun T : Fld F => (T, H T) := measurable_id.prodMk hH.1
  rcases h0 with h0 | h0
  · have h := P214.trace_null (P202.admissible_of_dirichlet hF) (P202.ne_univ_of_dirichlet hF) hH.2 h0
    have h2 : ∀ᵐ x ∂((gffLaw F fun _ => m).map fun T => (T, H T)), (0 : ℂ) ∉ x.2.trace :=
      measure_eq_zero_iff_ae_notMem.1 h
    exact ae_of_ae_map hr.aemeasurable h2
  · filter_upwards [(P212.map_spec hH).1] with T hT h
    exact h0 (hT.1.2.1 h)

/-- **Covariance.** -/
theorem two_push (h1 : U6_1a) {F : Window} (hF : IsDirichletDomain F) (hb : Bornology.IsBounded (points F))
    (h0 : (0 : ℂ) ∈ points F ∨ (0 : ℂ) ∉ closure (points F)) {m a b : ℝ} (ha : 0 < a) (hb' : 0 < b)
    (hab : 2 * heightGap ≤ a + b) :
    ∀ᵐ T ∂gffLaw F (fun _ => m),
      (0 : ℂ) ∉ (twoValued F m a b T).trace ∧
      (∀ z, z ∈ (twoValued (dn w F) m a b (Ph w F T)).trace ↔ inv w z ∈ (twoValued F m a b T).trace) ∧
      ∀ i, CellIndex (dn w F) (twoValued (dn w F) m a b (Ph w F T)) i → ∃ j, CellIndex F (twoValued F m a b T) j ∧
        cell (dn w F) (twoValued (dn w F) m a b (Ph w F T)) i = dn w (cell F (twoValued F m a b T) j) ∧
        (twoValued (dn w F) m a b (Ph w F T)).label i = (twoValued F m a b T).label j := by
  have hH := (h1.2.1 F hF m a b ha hb' hab).1
  have h3 := ae_no_origin hF hH h0
  have h4 := (h1.2.1 (dn w F) (dn_dirichlet hF hb h0) m a b ha hb' hab).2 _
    (push_coupling (P202.admissible_of_dirichlet hF) hb hH h3)
  have hr : Measurable fun T => (Ph w F T, pushK w F (twoValued F m a b T)) :=
    (measurable_Ph F).prodMk ((measurable_pushK F).comp hH.1)
  filter_upwards [h3, (P212.map_spec hH).1, ae_of_ae_map hr.aemeasurable h4] with T t1 t2 t3
  have hcl := t2.1.2.1
  refine ⟨t1, fun z => ?_, fun i hi => ?_⟩
  · rw [← t3.1]; exact mem_push hb hcl t1
  · have hi' := (cell_congr t3.1 i).1.2 hi
    obtain ⟨j, j1, j2, j3⟩ := cell_push hb hcl t1 hi'
    exact ⟨j, j1, by rw [← (cell_congr t3.1 i).2]; exact j2, by rw [← t3.2 i hi']; exact j3⟩

end CriticalFK.P223
