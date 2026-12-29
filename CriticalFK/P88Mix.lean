import CriticalFK.P88Class
import CriticalFK.P88Moved
import CriticalFK.P88Rep

/-! P88, part G: the disk field, moved by a random automorphism which brings no mark
into the interval `J`, is locally a free field up to the edge `J`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal Classical

namespace CriticalFK.P88
open S04

theorem Q_zero : Q 0 = 0 := by unfold Q QuantumZipper.Qc; simp

theorem comp_eq (g : DiskAut) (k : HField) : S03F1.comp hWin (act g) k = moved 0 g k := by
  unfold moved S03F1.comp chg
  congr 1
  funext z; unfold corr; rw [Q_zero, zero_mul]

theorem free_one (g : DiskAut) {φ : Test hWin} (hφ : ∫ z, φ z = 0) :
    ∫ ω, cis (moved 0 g ω.2 φ) ∂freeNoise = charGaussian 0 (S03F1.pair S03F1.kerH φ φ) := by
  obtain ⟨a, b, c, d, hdet, rfl⟩ := exists_mat g
  have h := (S03F1.free_half_half (a := a) (b := b) (c := c) (d := d) (by rw [hdet]; exact one_pos) free_noise).char φ hφ
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_)) h
  show cis (moved 0 _ ω.2 φ) = cis (S03F1.comp hWin (mob a b c d) ω.2 φ)
  have e : moved 0 (ofMat hdet) ω.2 = S03F1.comp hWin (mob a b c d) ω.2 := by
    have h1 : moved 0 (ofMat hdet) ω.2 = chg 0 hWin (mob a b c d) ω.2 := S03S2.chg_congr' 0 (act_ofMat hdet) ω.2
    rw [h1]
    unfold S03F1.comp chg
    congr 1
    funext z; unfold corr; rw [Q_zero, zero_mul]
  rw [e]

variable {m' : Measure DiskAut} [IsProbabilityMeasure m']

/-- A free field moved by an independent automorphism is free. -/
theorem free_mix : S03F1.IsFree hWin S03F1.kerH (m'.prod freeNoise) fun p => moved 0 p.1 p.2.2 := by
  have hm : Measurable fun p : DiskAut × StripNoise => moved 0 p.1 p.2.2 :=
    Measurable.comp (g := fun p : DiskAut × HField => moved 0 p.1 p.2) (f := fun p : DiskAut × StripNoise => (p.1, p.2.2))
      (measurable_moved 0) (measurable_fst.prodMk measurable_snd.snd)
  refine ⟨inferInstance, hm.aemeasurable, fun φ hφ => ?_⟩
  have hc : Measurable fun p : DiskAut × StripNoise => cis (moved 0 p.1 p.2.2 φ) :=
    S03F1.continuous_cis.measurable.comp ((S03F1.measurable_eval φ).comp hm)
  have hi : Integrable (fun p : DiskAut × StripNoise => cis (moved 0 p.1 p.2.2 φ)) (m'.prod freeNoise) :=
    Integrable.of_bound hc.aestronglyMeasurable 1 (Eventually.of_forall fun p => (S03F1.norm_cis _).le)
  rw [integral_prod _ hi]
  simp only [free_one _ hφ]
  rw [integral_const, probReal_univ, one_smul]

theorem moved_add (γ : ℝ) (g : DiskAut) (k : HField) {w : ℂ → ℝ} (hw : ContinuousOn w ({0}ᶜ : Set ℂ)) :
    moved γ g (k + regular hWin w) =
      moved 0 g k + regular hWin fun z => w (act g z) + Q γ * Real.log ‖dact g z‖ := by
  have hc := conf_act g
  have hsub : points hWin ⊆ ({0}ᶜ : Set ℂ) := fun z hz => S03S2.half_nz hz
  have h1 : ContinuousOn (fun z => w (act g z)) (points hWin) := (hw.mono hsub).comp hc.diff.continuousOn hc.maps
  have h2 : ContinuousOn (fun z => Q γ * Real.log ‖dact g z‖) (points hWin) :=
    (hc.corr_cont γ).congr fun z hz => (corr_act γ g hz).symm
  show chg γ hWin (act g) _ = _
  rw [S03S2.chg_add γ hc k (hw.mono hsub), S03S2.chg_eq γ hc, comp_eq, S03S2.reg_congr (corr_act γ g), add_assoc,
    ← S03S2.reg_add (S03S2.loc_cont h2) (S03S2.loc_cont h1)]
  congr 2
  funext z; ring

theorem measurable_actz (z : ℂ) : Measurable fun g : DiskAut => act g z :=
  Measurable.comp (g := fun q : DiskAut × ℂ => act q.1 q.2) (f := fun g : DiskAut => (g, z)) measurable_act2
    (measurable_id.prodMk measurable_const)

/-- The continuous part of the moved field. -/
def part (γ : ℝ) (w : StripNoise → ℂ → ℝ) (p : DiskAut × StripNoise) (z : ℂ) : ℝ :=
  w p.2 (act p.1 z) + Q γ * Real.log ‖dact p.1 z‖

theorem measurable_part (γ : ℝ) {w : StripNoise → ℂ → ℝ} (mw : Measurable fun p : StripNoise × ℂ => w p.1 p.2) (z : ℂ) :
    Measurable fun p => part γ w p z := by
  have ha : Measurable fun p : DiskAut × StripNoise => act p.1 z :=
    Measurable.comp (g := fun g : DiskAut => act g z) (f := fun p : DiskAut × StripNoise => p.1) (measurable_actz z) measurable_fst
  have h1 : Measurable fun p : DiskAut × StripNoise => dact p.1 z :=
    Measurable.comp (g := fun g : DiskAut => dact g z) (f := fun p : DiskAut × StripNoise => p.1) (measurable_dact z) measurable_fst
  have h2 : Measurable fun p : DiskAut × StripNoise => Real.log ‖dact p.1 z‖ := Real.measurable_log.comp h1.norm
  have h3 : Measurable fun p : DiskAut × StripNoise => w p.2 (act p.1 z) :=
    Measurable.comp (g := fun q : StripNoise × ℂ => w q.1 q.2) (f := fun p : DiskAut × StripNoise => (p.2, act p.1 z)) mw
      (measurable_snd.prodMk ha)
  exact h3.add (h2.const_mul _)

theorem moved_noise (γ : ℝ) {w : StripNoise → ℂ → ℝ} (mw : Measurable fun p : StripNoise × ℂ => w p.1 p.2)
    (cw : ∀ᵐ ω ∂freeNoise, ContinuousOn (w ω) ({0}ᶜ : Set ℂ)) {Λ : Measure HField} [SFinite Λ]
    (hw : Λ ≪ freeNoise.map fun ω => ω.2 + regular hWin (w ω)) :
    (m'.prod Λ).map (fun p => moved γ p.1 p.2) ≪
      (m'.prod freeNoise).map fun p => moved 0 p.1 p.2.2 + regular hWin (part γ w p) := by
  obtain ⟨w', mw', cw2, ew⟩ := S03S2.fix_ae (P := freeNoise) (A := ({0}ᶜ : Set ℂ)) (u := w)
    (fun z => Measurable.comp (g := fun q : StripNoise × ℂ => w q.1 q.2) (f := fun ω : StripNoise => (ω, z)) mw
      (measurable_id.prodMk measurable_const)) cw
  have hsub : points hWin ⊆ ({0}ᶜ : Set ℂ) := fun z hz => S03S2.half_nz hz
  let G : StripNoise → HField := fun ω => ω.2 + regular hWin (w' ω)
  have mG : Measurable G := S03S2.meas_add measurable_snd (S03S2.meas_reg_cont mw' fun ω => (cw2 ω).mono hsub)
  have eG : freeNoise.map (fun ω => ω.2 + regular hWin (w ω)) = freeNoise.map G :=
    Measure.map_congr (ew.mono fun ω h => by show _ = ω.2 + regular hWin (w' ω); rw [h])
  rw [eG] at hw
  have hv := measurable_moved γ
  have h2 : m'.prod Λ ≪ m'.prod (freeNoise.map G) := (Measure.AbsolutelyContinuous.refl _).prod hw
  have h3 : m'.prod (freeNoise.map G) = (m'.prod freeNoise).map (Prod.map id G) := by
    have := Measure.map_prod_map m' freeNoise measurable_id mG
    rw [Measure.map_id] at this; exact this
  rw [h3] at h2
  have h4 := h2.map hv
  rw [Measure.map_map hv (measurable_id.prodMap mG)] at h4
  refine h4.trans (le_of_eq (Measure.map_congr ?_)).absolutelyContinuous
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae cw, Measure.quasiMeasurePreserving_snd.ae ew] with p h5 h6
  show moved γ p.1 (p.2.2 + regular hWin (w' p.2)) = _
  rw [h6]
  exact moved_add γ p.1 p.2.2 h5

theorem cont_part (γ : ℝ) {w : StripNoise → ℂ → ℝ} {p : DiskAut × StripNoise} {J : Set ℝ}
    (h5 : ContinuousOn (w p.2) ({0}ᶜ : Set ℂ)) (h6 : p.1 ∈ NoMark J) : ContinuousOn (part γ w p) (points hWin ∪ onLine J) := by
  have h1 : ContinuousOn (fun z => w p.2 (act p.1 z)) (points hWin ∪ onLine J) :=
    h5.comp (cont_act h6) fun z hz => (fine_on h6 hz).2
  exact h1.add (continuousOn_const.mul (cont_log_dact h6))

/-- **The mixture is in the class up to the edge `J`.** -/
theorem mix_edge (γ s : ℝ) {J : Set ℝ} (hJ : IsOpen J) (hm : ∀ᵐ g ∂m', g ∈ NoMark J) :
    LocGFFEdge hWin J ((m'.prod (diskHalfLaw γ s)).map fun p => moved γ p.1 p.2) := by
  obtain ⟨w, mw, cw, hw⟩ := half_rep γ s
  have := half_fin γ s
  refine S03S2.edge_mono ?_ (moved_noise γ mw cw hw)
  refine S03S2.locGFFEdge_add (P := m'.prod freeNoise) (J := J) hJ (h := fun p => moved 0 p.1 p.2.2) (u := part γ w)
    free_mix.meas (measurable_part γ mw) ?_ (S03S2.edge_free free_mix J)
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae cw, Measure.quasiMeasurePreserving_fst.ae hm] with p h5 h6
  exact cont_part γ h5 h6

end CriticalFK.P88
