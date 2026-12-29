import CriticalFK.P1309Tests

noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical
namespace CriticalFK.P1309
open S10 P801 P1171 P1081 P1183 P201

def newLayer (D : SphereSample) {a : ℂ}
    (ha : pt a ∉ closure (D.wall.side D.side)) (ω : D.Ω) : Layer :=
  P38.rootLayer (smp D ha).U D.c ((smp D ha).h ω)

theorem back_coupling (hF : S43.U6_1a) (D : SphereSample)
    (hp : pole ∈ D.wall.side D.side) {a : ℂ}
    (ha : pt a ∉ closure (D.wall.side D.side)) :
    TwoValuedCoupling D.U D.c (2 * heightGap) (2 * heightGap)
      (D.P.map fun ω => (D.h ω, backLayer D ha (newLayer D ha ω))) := by
  letI := D.probability
  let L := newLayer D ha
  let h' : D.Ω → Fld (smp D ha).U := (smp D ha).h
  have hm : TwoValuedMap (smp D ha).U D.c (2 * heightGap) (2 * heightGap)
      (P38.rootLayer (smp D ha).U D.c) :=
    P38.rootLayer_map hF.1 (mv_bounded D.valid ha) D.c
  have hhm : Measurable h' := (smp D ha).measurable_h
  have hLm : Measurable L := hm.1.comp hhm
  have htm := meas_tr (chart D ha)
  have hl : D.P.map h' = gffLaw (smp D ha).U (fun _ => D.c) := (smp D ha).law_h
  have hQ : TwoValuedCoupling (smp D ha).U D.c (2 * heightGap) (2 * heightGap)
      (D.P.map fun ω => (h' ω, L ω)) := by
    have he : D.P.map (fun ω => (h' ω, L ω)) =
        (gffLaw (smp D ha).U (fun _ => D.c)).map
          (fun k => (k, P38.rootLayer (smp D ha).U D.c k)) := by
      rw [← hl]
      exact (Measure.map_map (measurable_id.prodMk hm.1) hhm).symm
    rw [he]
    exact hm.2
  have hgeo := P25.ae_layer (P := D.P) hhm hLm hQ
  have hpos : 0 < 2 * heightGap := by linarith [heightGap_pos]
  have hmiss := ae_of_ae_map (hhm.prodMk hLm).aemeasurable
    (point_null (mv_bounded D.valid ha) hpos hpos hQ (zero_mem D ha hp))
  refine coup_of D.measurable_h (htm.comp hLm) D.law_h ?_ ?_
  · filter_upwards [hgeo, hmiss] with ω hg hq
    exact ⟨(tr_valid (chart D ha)).1, (tr_valid (chart D ha)).2,
      tr_null (chart D ha) hg.2.1, back_ring D ha hp hq hg.2.2.1,
      fun n hn => tr_label (chart D ha)
        (P := fun t => t = D.c - 2 * heightGap ∨ t = D.c + 2 * heightGap) hg.2.2.2 hn⟩
  · intro B hB ψ
    have h1 := hQ.2.2.2 (backLayer D ha ⁻¹' B) (htm hB) (backTest D ha ψ)
    change (∫ x in Prod.snd ⁻¹' (backLayer D ha ⁻¹' B),
        cis (x.1 (backTest D ha ψ)) ∂D.P.map (fun ω => (h' ω, L ω))) =
      ∫ x in Prod.snd ⁻¹' (backLayer D ha ⁻¹' B),
        rch (smp D ha).U x.2 (backTest D ha ψ) ∂D.P.map (fun ω => (h' ω, L ω)) at h1
    rw [setIntegral_map (μ := D.P)
      (f := fun x : Fld (smp D ha).U × Layer => cis (x.1 (backTest D ha ψ)))
      (measurable_snd (htm hB))
      (cis_meas.comp ((meas_ev (backTest D ha ψ)).comp measurable_fst)).aestronglyMeasurable
      (hhm.prodMk hLm).aemeasurable,
      setIntegral_map (μ := D.P)
      (f := fun x : Fld (smp D ha).U × Layer => rch (smp D ha).U x.2 (backTest D ha ψ))
      (measurable_snd (htm hB))
      ((meas_rch (backTest D ha ψ)).comp measurable_snd).aestronglyMeasurable
      (hhm.prodMk hLm).aemeasurable] at h1
    change (∫ ω in (fun ω => backLayer D ha (L ω)) ⁻¹' B,
        cis (h' ω (backTest D ha ψ)) ∂D.P) =
      ∫ ω in (fun ω => backLayer D ha (L ω)) ⁻¹' B,
        rch (smp D ha).U (L ω) (backTest D ha ψ) ∂D.P at h1
    have he : (∫ ω in (fun ω => backLayer D ha (L ω)) ⁻¹' B,
        cis (D.h ω ψ) ∂D.P) =
      ∫ ω in (fun ω => backLayer D ha (L ω)) ⁻¹' B,
        cis (h' ω (backTest D ha ψ)) ∂D.P := by
      refine integral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [backTest_field D ha] with ω hω
      rw [hω ψ]
    exact he.trans (h1.trans (integral_congr_ae (ae_of_all _ fun ω => backTest_rch D ha (L ω) ψ)))

theorem trace_back (hF : S43.U6_1a) (D : SphereSample)
    (hp : pole ∈ D.wall.side D.side) {a : ℂ}
    (ha : pt a ∉ closure (D.wall.side D.side)) :
    ∀ᵐ ω ∂D.P, (backLayer D ha (newLayer D ha ω)).trace =
      (P38.rootLayer D.U D.c (D.h ω)).trace := by
  have hpos : 0 < 2 * heightGap := by linarith [heightGap_pos]
  have hq := (hF.2.1 D.U (Or.inr (exterior D hp)) D.c _ _ hpos hpos (by linarith)).2
    _ (back_coupling hF D hp ha)
  have hm := (meas_tr (chart D ha)).comp
    ((P38.rootLayer_map hF.1 (mv_bounded D.valid ha) D.c).1.comp (smp D ha).measurable_h)
  exact (ae_of_ae_map (D.measurable_h.prodMk hm).aemeasurable hq).mono fun _ h => h.1

end CriticalFK.P1309
