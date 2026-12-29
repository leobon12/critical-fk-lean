import CriticalFK.P471Labels
import CriticalFK.P471MixSource

/-! All nearby prescribed targets are read from one rooted disk and one field. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S44

def labelSample (c u : ℝ) (w : S05.D × Fld dWin) : S07.CutSample :=
  signedSample c (S07.freshMarked w.1 u, w.2)

theorem measurable_labelSample (htransport : Q13_transport) (c u : ℝ) :
    Measurable (labelSample c u) := by
  have hm : Measurable fun w : S05.D × Fld dWin => S07.freshMarked w.1 u :=
    (P91.measurable_mark u).comp measurable_fst
  exact hm.prodMk ((measurable_geo htransport).comp
    (measurable_const.prodMk (hm.fst.snd.prodMk (hm.snd.prodMk measurable_snd))))

theorem split_fraction {s : ℝ} (hs : 0 < s) (u : ℝ) :
    total (s * u, s * (1 - u)) = s ∧
      (s * u) / total (s * u, s * (1 - u)) = u := by
  have ht : total (s * u, s * (1 - u)) = s := by unfold total; dsimp; ring
  exact ⟨ht, by rw [ht, mul_div_cancel_left₀ _ hs.ne']⟩

theorem fixed_input_map {s : ℝ} (hs : 0 < s) (u c : ℝ) :
    ((K 2 s).prod (levelLaw c)).map (fun w => (S07.freshMarked w.1 u, w.2)) =
      S07.signedInputLaw (s * u, s * (1 - u)) c := by
  have := K_probability hs
  have := P202.isProbability_gff Lib.N31_1Fin.dwin_adm c
  rw [S07.signedInputLaw, S05.J, S04.prescribedTargetLaw,
    (split_fraction hs u).2, (split_fraction hs u).1]
  have e : (fun w : S05.D × Fld dWin => (S07.freshMarked w.1 u, w.2)) =
      Prod.map (fun p : S05.D => (p, S04.boundaryLabel p.1.2.2 p.2 u)) id := by
    funext w
    rfl
  rw [e]
  exact (Measure.map_prod_map (K 2 s) (levelLaw c)
    (P91.measurable_mark u) measurable_id).symm.trans (by rw [Measure.map_id])

theorem fixed_sample_map (htransport : Q13_transport) {s u : ℝ}
    (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    ((K 2 s).prod (levelLaw c)).map (labelSample c u) =
      cutLaw (s * u, s * (1 - u)) := by
  have hz : (s * u, s * (1 - u)) ∈ F04.positiveQuadrant :=
    ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩
  have hm : Measurable fun w : S05.D × Fld dWin => (S07.freshMarked w.1 u, w.2) :=
    ((P91.measurable_mark u).comp measurable_fst).prodMk measurable_snd
  have h := htransport.2.2 _ hz c
  rw [← fixed_input_map hs u c] at h
  have hsm : Measurable (signedSample c) :=
    measurable_fst.prodMk ((measurable_geo htransport).comp
      (measurable_const.prodMk (measurable_fst.fst.snd.prodMk
        (measurable_fst.snd.prodMk measurable_snd))))
  rw [← h.2, Measure.map_map hsm hm]
  rfl

theorem fixed_sample_ae (htransport : Q13_transport) {s u : ℝ}
    (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) (c : ℝ)
    {R : S07.CutSample → Prop} (hR : ∀ᵐ p ∂cutLaw (s * u, s * (1 - u)), R p) :
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c), R (labelSample c u w) := by
  rw [← fixed_sample_map htransport hs hu c] at hR
  exact ae_of_ae_map (measurable_labelSample htransport c u).aemeasurable hR

#print axioms fixed_sample_map
end CriticalFK.P471
