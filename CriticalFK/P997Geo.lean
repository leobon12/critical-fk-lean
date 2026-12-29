import CriticalFK.P475Good
import CriticalFK.P475Scale
import CriticalFK.P231FieldGood
import CriticalFK.P932Kernels

/-! P997, part 1: **the family kernel does not depend on the chart of a good disk.** One moved free field serves the whole family of
targets. The canonical representative `P107.root` is a chart of the disk. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P997
open S05
open S04 (diskState DiskAut autMap)
open S07 (freshMarked branchPath CornerPath)
open S44 (levelLaw)
open P231 (mv)
open P88 (autI)
open P475 (OK OA Rel Gd Gg br LengthReadoutTwo)

/-- Almost every field is good for the disk `d` with the target `u`. -/
def Gae (c : ℝ) (d : S05.D) (u : ℝ) : Prop := ∀ᵐ J ∂levelLaw c, Gg c d u J

/-- The exploration of every regular disk is good for almost every field. -/
def Expl (c : ℝ) : Prop := ∀ d u, OK d → u ∈ Ioo (0 : ℝ) 1 → ∀ᵐ J ∂levelLaw c, Gd c d J u

theorem expl_of (h1 : S10.U6_1a) (ht : S44.Q13_trunk) (he : S44.CritMap_exists) (hu : S44.TourUnique) (hq : S44.Q13_transport) (c : ℝ) : Expl c := by
  obtain ⟨R, -, R1, R2⟩ := P231.exists_goodQuad h1 ht he hu hq
  intro d u hd hu
  have m := P475.ok_marks hd hu
  exact (R1 c _ _ m).mono fun J hJ => R2 _ _ _ _ m hJ

theorem ae_mv (θ : DiskAut) {c : ℝ} {p : Fld dWin → Prop} (h : ∀ᵐ J ∂levelLaw c, p J) : ∀ᵐ J ∂levelLaw c, p (mv θ J) := by
  rw [← P475.mv_law θ c] at h
  exact ae_of_ae_map (P475.measurable_mv θ).aemeasurable h

theorem mv_back (θ : DiskAut) (J : Fld dWin) : mv (autI θ) (mv θ J) = J := by
  have := P475.mv_mv (autI θ) J
  rwa [P88.autI_autI] at this

/-- The moved field, as an isomorphism. -/
def mvE (θ : DiskAut) : Fld dWin ≃ᵐ Fld dWin where
  toFun := mv θ
  invFun := mv (autI θ)
  left_inv := mv_back θ
  right_inv := P475.mv_mv θ
  measurable_toFun := P475.measurable_mv θ
  measurable_invFun := P475.measurable_mv _

/-- No measurability of `f` is needed. -/
theorem map_mv (θ : DiskAut) (c : ℝ) {Y : Type} [MeasurableSpace Y] (f : Fld dWin → Y) :
    (levelLaw c).map (fun J => f (mv θ J)) = (levelLaw c).map f := by
  have e : (levelLaw c).map (mvE θ) = levelLaw c := P475.mv_law θ c
  by_cases h : AEMeasurable f (levelLaw c)
  · have h' : AEMeasurable f ((levelLaw c).map (mvE θ)) := by rw [e]; exact h
    have := AEMeasurable.map_map_of_aemeasurable h' (mvE θ).measurable.aemeasurable
    rw [e] at this
    exact this.symm
  · have h' : ¬ AEMeasurable (fun J => f (mv θ J)) (levelLaw c) := fun k => h (by
      have := ((mvE θ).measurableEmbedding.aemeasurable_map_iff (g := f) (μ := levelLaw c)).2 k
      rwa [e] at this)
    have : NeZero (levelLaw c) := ⟨(P475.level_prob c).ne_zero⟩
    rw [Measure.map_of_not_aemeasurable_of_ne_zero h (NeZero.ne _), Measure.map_of_not_aemeasurable_of_ne_zero h' (NeZero.ne _)]

variable {θ : DiskAut} {c u : ℝ} {d d' : S05.D}

theorem Gae.move (hE : Expl c) (h : Gae c d u) (hu : u ∈ Ioo (0 : ℝ) 1) (h' : OK d') (r : Rel θ d d') : Gae c d' u := by
  have h1 : ∀ᵐ J ∂levelLaw c, Gg c d' u (mv θ J) := by
    filter_upwards [h, ae_mv θ (hE d' u h' hu)] with J a b using a.move h' b r
  exact (ae_mv (autI θ) h1).mono fun J hJ => by rwa [P475.mv_mv] at hJ

/-- **The whole family in two charts, with one moved field.** -/
theorem kernel_eq (hL : LengthReadoutTwo) (hE : Expl c) {m : ℕ} {u : Fin m → ℝ} (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) (h : ∀ i, Gae c d (u i))
    (h' : OK d') (r : Rel θ d d') : P932.familyKernel c m (u, d) = P932.familyKernel c m (u, d') := by
  unfold P932.familyKernel
  rw [← map_mv θ c fun J => S44.familyPaths d' c J u]
  refine Measure.map_congr ?_
  have h1 : ∀ᵐ J ∂levelLaw c, ∀ i, Gg c d (u i) J ∧ Gg c d' (u i) (mv θ J) := ae_all_iff.2 fun i => by
    filter_upwards [h i, ae_mv θ (hE d' (u i) h' (hu i))] with J a b using ⟨a, a.move h' b r⟩
  filter_upwards [h1] with J hJ
  funext i
  obtain ⟨a, b⟩ := hJ i
  obtain ⟨e1, e2⟩ := a.same_path hL b r
  exact P475.same_branch e1 e2

/-! ## The canonical representative -/

theorem root_unit (h : P107.Ok d) : unitField 2 (P107.root 2 d).1 = chg 2 dWin (autMap (P107.G d)) (unitField 2 d.1) := by
  have hr : P107.root 2 d = P107.rep 2 d := ite_eq_left h
  obtain ⟨g1, -⟩ := P107.G_spec d
  rw [hr]
  show chg 2 dWin (Complex.log ∘ S04.uncayley) (chg 2 quantumStrip Complex.exp _) = _
  rw [chg_comp 2 S06O2.conf_exp (S06P9.conf_log.comp P88.conf_uncayley)]
  unfold P104.canon
  rw [chg_comp 2 (P104.conf_back (P104.mk1_norm _) _ _) (S06O2.conf_exp.comp (S06P9.conf_log.comp P88.conf_uncayley))]
  refine S03S2.chg_congr' 2 (fun w hw => ?_) _
  have hu : S04.uncayley w ∈ points hWin := P88.conf_uncayley.maps hw
  have hu0 : S04.uncayley w ≠ 0 := fun k => by
    have h0 : 0 < (S04.uncayley w).im := hu
    rw [k] at h0; simp at h0
  show P104.back _ _ _ (Complex.exp (Complex.log (S04.uncayley w))) = _
  rw [Complex.exp_log hu0, g1 _ hu, P88.cayley_uncayley (P88.ne_one_of (P88.mem_disk.1 hw))]

theorem root_rel (h : P107.Ok d) : Rel (P107.G d) d (P107.root 2 d) := by
  refine ⟨root_unit h, ?_⟩
  have hr : P107.root 2 d = P107.rep 2 d := ite_eq_left h
  rw [hr]
  exact (P107.G_spec d).2.trans (P104.mk1_eq h.1.1)

theorem back_meas {η : DiskAut} {m m' : FiniteMeasure ℂ} (h1 : ∀ᵐ z ∂(m' : Measure ℂ), ‖z‖ ≤ 1)
    (e : (m : Measure ℂ) = (m' : Measure ℂ).map (autMap η)) : m.map (autMap (autI η)) = m' := by
  refine Subtype.ext ?_
  show ((m.map _ : FiniteMeasure ℂ) : Measure ℂ) = _
  rw [FiniteMeasure.toMeasure_map, e, Measure.map_map (P88.measurable_autMap _) (P88.measurable_autMap _)]
  exact (Measure.map_congr (g := id) (h1.mono fun z hz => P88.autI_autMap η hz)).trans Measure.map_id

/-- The canonical representative of a regular disk is a regular disk in the read form. -/
theorem root_OA (h : OA d) (ho : P107.Ok d) : OA (P107.root 2 d) := by
  have hr : P107.root 2 d = P107.rep 2 d := ite_eq_left ho
  have r := root_rel ho
  set e : S05.D := (diskState 2 (P107.root 2 d).1.1, 1) with he
  have re : Rel (P107.G d) d e := by
    refine ⟨r.1, ?_⟩
    have := r.2
    rw [hr] at this; exact this
  have oe : OK e := h.ok.move rfl re.1 norm_one
  have ae : OA e := h.move oe re
  have k1 := (P475.fine_move h.ar oe.form re.1).2
  have k2 := re.bdry h.ok oe
  have s := P475.supp_OA ae
  have e1 : (P107.rep 2 d).1.2.1 = e.1.2.1 := back_meas (P107.ae_closed s.1) k1
  have e2 : (P107.rep 2 d).1.2.2 = e.1.2.2 := back_meas ((P107.ae_circle s.2).mono fun z hz => hz.le) k2
  have : P107.root 2 d = e := by
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ ?_)) ?_
    · rw [hr]; exact e1
    · rw [hr]; exact e2
    · rw [hr]; rfl
  rw [this]; exact ae

/-- **The kernel of a disk is the kernel of its canonical representative**, if the disk is regular and the representative is good. -/
theorem kernel_root (hL : LengthReadoutTwo) (hE : Expl c) {m : ℕ} {u : Fin m → ℝ} (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1) (hd : OA d) (ho : P107.Ok d)
    (h : ∀ i, Gae c (P107.root 2 d) (u i)) : P932.familyKernel c m (u, d) = P932.canonicalKernel c m (u, d) :=
  (kernel_eq hL hE hu h hd.ok ((root_rel ho).symm (root_OA hd ho).ok.root.le)).symm

theorem Gae.root (hE : Expl c) (h : Gae c d u) (hu : u ∈ Ioo (0 : ℝ) 1) (hd : OA d) (ho : P107.Ok d) : Gae c (P107.root 2 d) u :=
  h.move hE hu (root_OA hd ho).ok (root_rel ho)

end CriticalFK.P997
