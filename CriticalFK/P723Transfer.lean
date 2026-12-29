import CriticalFK.P723Lateral
import CriticalFK.P626Transfer
import CriticalFK.P626Inversion
import CriticalFK.P606Within
import CriticalFK.P38FilteredOccurrences
import CriticalFK.P611Loop

/-! P723 (8): from large disks to the plane. A property of (field, loop) which
is stable under rotations and continuous additions passes from the marked disk to
the reference law of the punctured plane, for all loops around 0 at once. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint MoT
open scoped ENNReal Classical

namespace CriticalFK.P723
open S49 ST3 P626 MoT.Anc

local instance : PolishSpace LoopCollection := collection_polish
local instance : SecondCountableTopology LoopCollection := collection_secondCountable
local instance (W : Window) : StandardBorelSpace (Fld W) := LQGMetric.standardBorelSpace_distOn W

/-- An independent probability factor does not change a comparison by bounded tests. -/
theorem within_prod {X Z : Type*} [MeasurableSpace X] [MeasurableSpace Z] {μ : Measure X}
    [IsProbabilityMeasure μ] {ν ρ : Measure Z} [SFinite ν] [SFinite ρ] {ε : ℝ}
    (ht : ∀ F : Z → ℝ≥0∞, Measurable F → (∀ z, F z ≤ 1) →
      S41.Within (∫⁻ z, F z ∂ν) (∫⁻ z, F z ∂ρ) ε)
    {F : X × Z → ℝ≥0∞} (hF : Measurable F) (hb : ∀ x, F x ≤ 1) :
    S41.Within (∫⁻ x, F x ∂μ.prod ν) (∫⁻ x, F x ∂μ.prod ρ) ε := by
  rw [lintegral_prod_symm _ hF.aemeasurable, lintegral_prod_symm _ hF.aemeasurable]
  refine ht _ hF.lintegral_prod_left' fun z => ?_
  calc
    ∫⁻ x, F (x, z) ∂μ ≤ ∫⁻ _ : X, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun x => hb (x, z)
    _ = 1 := by simp

theorem within_loops {A : Set Sphere} {Γ : LoopCollection} (i : Occurrence (within A Γ)) :
    ∃ j : Occurrence Γ, (occurrenceLoop j).trace ⊆ A ∧ occurrenceLoop i = occurrenceLoop j := by
  let e := P38.filterOccurrenceEquiv {L : Loop | L.trace ⊆ A} Γ
  have hh := P38.filterOccurrenceEquiv_loop {L : Loop | L.trace ⊆ A} Γ (e.symm i)
  refine ⟨(e.symm i).1, (e.symm i).2, ?_⟩
  have he : e (e.symm i) = i := e.apply_symm_apply i
  exact (congrArg occurrenceLoop he).symm.trans hh

theorem local_ae (hN : S43.NestedDisk) (hE : S49.E1_polar) (hl : E1_loops)
    {P : PField → Loop → Prop} (hR : RotOK P) (hA : AddOK P) (H : DiskAE P) {K : ℝ} (hK : 0 < K) :
    ∀ᵐ x ∂(gaussField ⊤ latC).prod whole,
      ScaledIn P x.1 (within (S43.disk (Real.exp K)) x.2) := by
  have hm := P606.within_measurable (P606.disk_isOpen (Real.exp K))
  have hm2 : Measurable (Prod.map (id : PlaneField → PlaneField)
      (within (S43.disk (Real.exp K)))) := measurable_id.prodMap hm
  haveI : Nonempty LoopCollection := nonempty_of_isProbabilityMeasure nest
  have key : ∀ᵐ x ∂(gaussField ⊤ latC).prod (whole.map (within (S43.disk (Real.exp K)))),
      ScaledIn P x.1 x.2 := by
    apply ae_of_approximate_tests
    intro ε hε
    obtain ⟨R₀, hR₀, hlim⟩ := hl K ε hK hε
    let T := max (Real.log R₀) K
    have hT : R₀ ≤ Real.exp T := by
      rw [← Real.exp_log hR₀]; exact Real.exp_le_exp.2 (le_max_left _ _)
    obtain ⟨ν, hν, -⟩ := hN.1 _ (P38.roundWindow_boundedDisk (Real.exp_pos T))
    refine ⟨(gaussField ⊤ latC).prod
      ((ν : Measure LoopCollection).map (within (S43.disk (Real.exp K)))), ?_, ?_⟩
    · rw [← Measure.map_id (μ := gaussField ⊤ latC), Measure.map_prod_map _ _ measurable_id hm]
      apply S15O3.ae_map_law hm2.aemeasurable
      filter_upwards [large_ae hN hE hR hA H T hν] with x hx
      intro i hs _ h0
      obtain ⟨j, hj, he⟩ := within_loops i
      rw [he] at hs h0 ⊢
      exact hx j hs (hj.trans (image_mono (Metric.ball_subset_ball
        (Real.exp_le_exp.2 (le_max_right _ _))))) h0
    · intro F hF hb
      refine within_prod (fun G hG hGb => ?_) hF hb
      rw [lintegral_map hG hm, lintegral_map hG hm]
      exact hlim _ hT ν hν G hG hGb
  rw [← Measure.map_id (μ := gaussField ⊤ latC), Measure.map_prod_map _ _ measurable_id hm] at key
  exact ae_of_ae_map hm2.aemeasurable key

theorem loop_in_disk {L : Loop} (hs : L.IsSimple) (hp : pole ∉ L.trace) :
    ∃ n : ℕ, L.trace ⊆ S43.disk (Real.exp (n + 1 : ℝ)) := by
  obtain ⟨M, hM⟩ := ((P611.pole_compact hs).1 hp).isBounded.exists_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt M
  refine ⟨n, fun a ha => ?_⟩
  induction a using OnePoint.rec with
  | infty => exact (hp ha).elim
  | coe a =>
    refine ⟨a, mem_ball_zero_iff.2 ?_, rfl⟩
    have he := Real.add_one_le_exp (n + 1 : ℝ)
    linarith [hM a ha]

theorem plane_lateral (hN : S43.NestedDisk) (hE : S49.E1_polar) (hl : E1_loops)
    {P : PField → Loop → Prop} (hR : RotOK P) (hA : AddOK P) (H : DiskAE P) :
    ∀ᵐ x ∂(gaussField ⊤ latC).prod whole, ScaledIn P x.1 x.2 := by
  have h (n : ℕ) := local_ae hN hE hl hR hA H (show (0 : ℝ) < n + 1 by positivity)
  filter_upwards [ae_all_iff.2 h] with x hx
  intro i hs hp h0
  obtain ⟨n, hn⟩ := loop_in_disk hs hp
  exact hx n (P38.filterOccurrenceEquiv
    {L : Loop | L.trace ⊆ S43.disk (Real.exp (n + 1 : ℝ))} x.2 ⟨i, hn⟩) hs hp h0

/-- The reference field on its sample space. -/
def readRef (p : TwoSided × PlaneField) : Fld deletedPlane :=
  restrictField deletedPlane (beadOf 2 0 1 (p, 0))

theorem readRef_law : AEMeasurable readRef (fieldSample ⊤ latC) ∧
    referenceField = (fieldSample ⊤ latC).map readRef := by
  have hb : AEMeasurable (fun p : TwoSided × PlaneField => beadOf 2 0 1 (p, 0))
      (fieldSample ⊤ latC) := P11.fixedMaximum_measurable 2 0 (gaussField ⊤ latC)
  refine ⟨measurable_reference_restriction.comp_aemeasurable hb, ?_⟩
  unfold referenceField maxZeroC
  rw [AEMeasurable.map_map_of_aemeasurable measurable_reference_restriction.aemeasurable hb]
  rfl

/-- **Transfer from the marked disk to the plane.** -/
theorem transfer (hN : S43.NestedDisk) (hE : S49.E1_polar) (hl : E1_loops)
    {P : PField → Loop → Prop} (hR : RotOK P) (hA : AddOK P) (H : DiskAE P) :
    PlaneAE (Scaled P) := by
  obtain ⟨hm, he⟩ := readRef_law
  obtain ⟨e, hm'⟩ := map_left (ν := whole) hm
  unfold PlaneAE
  rw [he, e]
  haveI : Nonempty LoopCollection := nonempty_of_isProbabilityMeasure nest
  apply S15O3.ae_map_law hm'
  have h1 : ∀ᵐ x ∂(fieldSample ⊤ latC).prod whole, ScaledIn P x.1.2 x.2 :=
    (((measurePreserving_snd (μ := twoSided) (ν := gaussField ⊤ latC)).prod
      (MeasurePreserving.id whole)).quasiMeasurePreserving).ae (plane_lateral hN hE hl hR hA H)
  have h2 : ∀ᵐ x ∂(fieldSample ⊤ latC).prod whole, S06O2.GoodTwo x.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae
      (Measure.quasiMeasurePreserving_fst.ae S06O2.ae_goodTwo)
  filter_upwards [h1, h2] with x hx hg
  intro i hs hp h0
  have hc := MoT.S04C1.good_max zero_le_one 0 0 hg
  change Scaled P (restrictField deletedPlane
    (radField 2 (fun t => 0 + MoT.hat 1 0 x.1.1 t) x.1.2)) (occurrenceLoop i)
  rw [MoT.S04C1.rest_rad le_top hc]
  refine scaled_add hA hs ?_ (hx i hs hp h0)
  rw [points_deleted]
  exact MoT.S03S2.rad_cont hc.1 _

end CriticalFK.P723
#print axioms CriticalFK.P723.transfer
