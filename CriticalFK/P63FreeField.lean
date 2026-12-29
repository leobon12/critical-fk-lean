import CriticalFK.P63AreaMark

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Real

namespace CriticalFK.P63
open MoT MoT.Anc MoT.S06O2 MoT.Pf.S24_N7

abbrev fr : Measure PlaneField := CriticalFK.S01.wholePlaneLaw

theorem radLaw_one : MoT.S03F3.radLaw 1 = muW := by
  rw [← MoT.S24N8A.mp_ln.map_eq]
  unfold MoT.S03F3.radLaw
  refine Measure.map_congr ?_
  filter_upwards [ae_goodTwo] with b hb
  ext t
  change √1 * ((b.1 t.toNNReal - b.1 0) +
    (b.2.1 0 (-t).toNNReal - b.2.1 0 0)) = gc (prj b) t
  rw [gc_apply (hb.1.1.trans (hb.2.1 0).1.symm), Real.sqrt_one,
    one_mul, hb.1.1, (hb.2.1 0).1, sub_zero, sub_zero]
  unfold val prj
  split_ifs with ht
  · rw [Real.toNNReal_of_nonpos (by linarith : -t ≤ 0), (hb.2.1 0).1, add_zero]
  · rw [Real.toNNReal_of_nonpos (not_le.1 ht).le, hb.1.1, zero_add]

def frl (p : C(ℝ, ℝ) × PlaneField) : PlaneField :=
  p.2 + regular ⊤ (fun z => p.1 (Real.log ‖z‖))

theorem law_frl {Φ : PlaneField → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ G, Φ G ∂fr = ∫⁻ p, Φ (frl p) ∂muW.prod Lt := by
  have h := MoT.S04L4.pinned_law .cylinder (Or.inl ⟨rfl, rfl, rfl⟩)
  rw [radLaw_one] at h
  have he := lintegral_map' hΦ.aemeasurable h.1
  rw [h.2] at he
  exact he

theorem locInt_path {w : ℝ → ℝ} (hw : GoodPath w) :
    LocallyIntegrable (fun z : ℂ => w (Real.log ‖z‖)) := by
  have h := MoT.SRO3.locInt_rad 0 hw
  convert h using 1
  funext z
  simp [MoT.SRO3.rad, MoT.Q, QuantumZipper.Qc]

def mean (γ a u : ℝ) (z : ℂ) : ℝ :=
  u - a * |Real.log ‖z‖| - Q γ * Real.log ‖z‖

theorem good_mean_path (a u : ℝ) : GoodPath (fun t => u - a * |t|) := by
  simpa only [sub_eq_add_neg, neg_mul] using
    MoT.SRO3.GoodPath.add_const (good_mul good_abs (-a)) u

theorem locInt_mean (γ a u : ℝ) : LocallyIntegrable (mean γ a u) :=
  MoT.SRO3.locInt_rad γ (good_mean_path a u)

theorem continuousOn_mean (γ a u : ℝ) : ContinuousOn (mean γ a u) (points deletedPlane) := by
  have hl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points deletedPlane) :=
    continuous_norm.continuousOn.log (fun z hz => norm_ne_zero_iff.2
      ((MoT.S03F3.mem_deleted z).1 hz))
  exact (continuousOn_const.sub (hl.abs.const_mul _)).sub (hl.const_mul _)

theorem fl_frl (γ a u : ℝ) {w : C(ℝ, ℝ)} (hw : GoodPath w) (Y : PlaneField) :
    fl γ (scalePath (chi (tri (√2 * a)) (u, w)), Y) =
      frl (w, Y) + regular ⊤ (mean γ a (u / √2)) := by
  rw [fl_eq γ (good_scale (good_chi hw _ _))]
  unfold radField frl
  rw [add_assoc, ← MoT.S03S2.reg_add ((locInt_path hw).locallyIntegrableOn _)
    ((locInt_mean γ a (u / √2)).locallyIntegrableOn _)]
  congr 2
  funext z
  rw [scaled_chi]
  unfold mean
  ring

def gp (z w : ℂ) : ℝ := Real.posLog ‖z‖ + Real.posLog ‖w‖

theorem ker_gp : bulkKer gp = MoT.S03F1.pinKer MoT.S03F1.kerC MoT.S03F1.circ := by
  funext z w
  exact (MoT.S03F1.circ_pin.2 z w).symm

theorem gauss_fr : IsGaussField ⊤ (bulkKer gp) fr := by
  rw [ker_gp]
  exact MoT.S03F1.isGaussField_pin .plane MoT.S03F1.circ_pin.1

theorem loc_fr {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : LocGFF ⊤ fr :=
  (MoT.S03S2.fields hγ).1 _ _ _ .plane MoT.S03F1.circ_pin.1

theorem cont_gp : Cont2 gp (points ⊤) := by
  unfold Cont2 gp
  fun_prop

end CriticalFK.P63
