import CriticalFK.P468Boundary
import CriticalFK.P88Main
import CriticalFK.P430Int

/-! P468: almost every critical disk admits all boundary charts simultaneously. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P468
open S04 P88 MoT.S34J1

theorem critical_boundary_full_ae {P : Measure HField} [IsProbabilityMeasure P]
    (hP : LocGFFEdge hWin univ P) : ∀ᵐ h ∂P, CriticalBoundaryFull1 h := by
  filter_upwards [P291.cg_ae (flat isOpen_univ) hP,
    (P149.local_chaos.1 hWin univ (flat isOpen_univ)).2 P inferInstance hP] with h h1 h2
  exact ⟨h1, h2.1⟩

theorem moved_inverse (γ : ℝ) (g : DiskAut) (h : HField) :
    moved γ (autI g) (moved γ g h) = h := by
  unfold moved
  rw [chg_comp γ (conf_act g) (conf_act (autI g))]
  calc
    chg γ hWin (act g ∘ act (autI g)) h = chg γ hWin id h := by
      apply MoT.S03S2.chg_congr' γ
      intro z hz
      change uncayley (autMap g (S04.cayley (act (autI g) z))) = z
      rw [cayley_act hz, autMap_autI g (cayley_lt hz).le, uncayley_cayley hz.le]
    _ = h := chg_id γ h

theorem critical_boundary_full_moved {h : HField} (H : CriticalBoundaryFull2 h) (g : DiskAut) :
    CriticalBoundaryFull2 (moved 2 g h) := by
  obtain ⟨a, b, c, d, hd, rfl⟩ := exists_mat g
  have he : moved 2 (ofMat hd) h = chg 2 hWin (QuantumZipper.CA.realMobius a b c d) h :=
    MoT.S03S2.chg_congr' 2 (act_ofMat hd) h
  rw [he]
  exact critical_boundary_full_chart H (by rw [hd]; norm_num)

theorem critical_disk_full_boundary {s : ℝ} (hs : 0 < s) :
    ∀ᵐ h ∂diskHalfLaw 2 s, CriticalBoundaryFull2 h := by
  haveI := half_prob (γ := 2) (Or.inr rfl) s
  haveI : IsProbabilityMeasure (movedLaw 2 s) := moved_prob
  have hk := half_good (Or.inr rfl) hs ((P430.disk_limit s hs).2.1.mono fun d hd => hd.1)
  have hm := P99.marking P149.local_chaos P149.untilted_limit P149.vanishing_tilt hs
  have h1 := ae_of_ae_map (measurable_moved 2).aemeasurable
    (critical_boundary_full_ae (moved_edge hs hm hk univ))
  let g : DiskAut := ofMat (a := 0) (b := -1) (c := 1) (d := 0) (by norm_num)
  have hg (h : HField) : moved 2 g h = turned 2 h :=
    MoT.S03S2.chg_congr' 2 (act_ofMat (by norm_num)) h
  have h2 := (QuasiMeasurePreserving.prodMap (qmp_right g)
    (Measure.QuasiMeasurePreserving.id (diskHalfLaw 2 s))).ae h1
  have h12 : ∀ᵐ p ∂automorphismLaw.prod (diskHalfLaw 2 s),
      CriticalBoundaryFull2 (moved 2 p.1 p.2) := by
    filter_upwards [h1, h2] with p hp hq
    refine ⟨hp, ?_⟩
    simpa only [Prod.map_fst, Prod.map_snd, id_eq, ← moved_moved, hg] using hq
  have h21 := Measure.ae_ae_of_ae_prod
    (Measure.measurePreserving_swap.quasiMeasurePreserving.ae h12)
  filter_upwards [h21] with h hh
  obtain ⟨a, ha⟩ := hh.exists
  have hback := critical_boundary_full_moved ha (autI a)
  change CriticalBoundaryFull2 (moved 2 (autI a) (moved 2 a h)) at hback
  rwa [moved_inverse] at hback

theorem critical_boundary_puncture {h : HField} (H : CriticalBoundaryFull1 h) :
    boundaryCritical hWin {0}ᶜ h = boundaryCritical hWin univ h := by
  rw [critical_boundary_restrict isOpen_compl_singleton isOpen_univ (subset_univ _) H.1]
  apply Measure.restrict_eq_self_of_ae_mem
  exact measure_eq_zero_iff_ae_notMem.1 (H.2 0)

theorem critical_half_boundary_cov {h : HField} (H : CriticalBoundaryFull2 h) (g : DiskAut) :
    (halfLength 2 (moved 2 g h)).map (fun x : ℝ => autMap g (S04.cayley x)) =
      (halfLength 2 h).map (fun x : ℝ => S04.cayley x) := by
  obtain ⟨a, b, c, d, hd, rfl⟩ := exists_mat g
  have hpos : 0 < a * d - b * c := by rw [hd]; norm_num
  have he : moved 2 (ofMat hd) h = chg 2 hWin (QuantumZipper.CA.realMobius a b c d) h :=
    MoT.S03S2.chg_congr' 2 (act_ofMat hd) h
  have H' := critical_boundary_full_moved H (ofMat hd)
  have hmmap : Measurable (fun x : ℝ => autMap (ofMat hd) (S04.cayley x)) :=
    (measurable_autMap (ofMat hd)).comp measurable_circleMap
  unfold halfLength boundaryInitial
  rw [ite_eq_left rfl, ite_eq_left rfl, critical_boundary_puncture H.1,
    critical_boundary_puncture H'.1, he, (critical_boundary_mob H hpos).2,
    Measure.map_smul, Measure.map_smul,
    Measure.map_map hmmap (lineMob_meas d (-b) (-c) a)]
  congr 1
  apply Measure.map_congr
  have hcp : -c ≠ 0 ∨ a ≠ 0 := by
    by_contra hn
    push Not at hn
    rw [neg_eq_zero.1 hn.1, hn.2] at hd
    norm_num at hd
  have hm : ∀ᵐ x ∂boundaryCritical hWin univ h, -c * x + a ≠ 0 := by
    rw [ae_iff]
    exact null_root H.1.2 hcp
  filter_upwards [hm] with x hx
  have hi := inv_den (p := d) (q := -b) (r := -c) (s := a) (by linarith) hx
  simp only [neg_neg] at hi
  change autMap (ofMat hd) (S04.cayley (lineMob d (-b) (-c) a x)) = S04.cayley x
  rw [ofMat_edge hd hi.1]
  change S04.cayley (lineMob a b c d (lineMob d (-b) (-c) a x)) = S04.cayley x
  rw [hi.2]
  all_goals first | exact measurable_circleMap.aemeasurable | exact hmmap.aemeasurable

#print axioms critical_disk_full_boundary
#print axioms critical_boundary_puncture
#print axioms critical_half_boundary_cov
end CriticalFK.P468
