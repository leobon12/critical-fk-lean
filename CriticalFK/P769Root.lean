import CriticalFK.P467Ker
import CriticalFK.P467Scale
import CriticalFK.P468RootIntegral
import CriticalFK.P470Corr
import CriticalFK.P470Kern
import CriticalFK.P467Len
import CriticalFK.P230Valid

/-! P769, part 2: root-invariant tests do not see the dilation to the canonical chart, for every split; the tests of a disk with a constant added. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P769
open S04 S41 S44
open P467 (dl nrm G0 md)
open MoT.Anc6 (toStrip ofStrip)
open P88 (moved act)
open P110 (Marks)

/-- The automorphism of the disk which is the dilation by `a` of the half-plane. -/
def dAut {a : ℝ} (ha : 0 < a) : DiskAut := ⟨(((1 - a) / (1 + a) : ℝ), 1), by
  have h : 0 < 1 + a := by linarith
  refine ⟨?_, by simp⟩
  rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
  constructor
  · rw [lt_div_iff₀ h]; linarith
  · rw [div_lt_one h]; linarith⟩

theorem dAut_apply {a : ℝ} (ha : 0 < a) (z : ℂ) : autMap (dAut ha) z = (z - ((1 - a) / (1 + a) : ℝ)) / (1 - ((1 - a) / (1 + a) : ℝ) * z) := by
  show (1 : ℂ) * _ / (1 - star _ * z) = _
  rw [one_mul]
  congr 3
  exact Complex.conj_ofReal _

theorem one_add_ne {a : ℝ} (ha : 0 < a) : (1 + a : ℂ) ≠ 0 := by
  have : (1 + a : ℝ) ≠ 0 := by linarith
  exact_mod_cast this

theorem dAut_neg {a : ℝ} (ha : 0 < a) : autMap (dAut ha) (-1) = -1 := by
  have h := one_add_ne ha
  rw [dAut_apply]; push_cast
  have h2 : (1 : ℂ) - (1 - a) / (1 + a) * (-1) = 2 / (1 + a) := by field_simp; ring
  rw [h2]; field_simp; ring

theorem dAut_one {a : ℝ} (ha : 0 < a) : autMap (dAut ha) 1 = 1 := by
  have h := one_add_ne ha
  have h3 : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [dAut_apply]; push_cast
  have h2 : (1 : ℂ) - (1 - a) / (1 + a) * 1 = 2 * a / (1 + a) := by field_simp; ring
  rw [h2]; field_simp; ring

theorem act_dAut {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ∈ points hWin) : act (dAut ha) z = a * z := by
  have h := one_add_ne ha
  have hzi : z + Complex.I ≠ 0 := fun e => by
    have h1 := S03F1.mem_half.1 hz
    have h2 := congrArg Complex.im e
    simp at h2; linarith
  have hazi : (a : ℂ) * z + Complex.I ≠ 0 := fun e => by
    have h1 := mul_pos ha (S03F1.mem_half.1 hz)
    have h2 := congrArg Complex.im e
    simp at h2; linarith
  have e : autMap (dAut ha) (S04.cayley z) = S04.cayley (a * z) := by
    rw [dAut_apply]; unfold S04.cayley; push_cast
    have h2 : (1 : ℂ) - (1 - a) / (1 + a) * ((z - Complex.I) / (z + Complex.I)) = 2 * (a * z + Complex.I) / ((1 + a) * (z + Complex.I)) := by
      field_simp; ring
    rw [h2]; field_simp; ring
  unfold act
  rw [e]
  exact P88.uncayley_cayley (z := a * z) (by simpa using (mul_pos ha (S03F1.mem_half.1 hz)).le)

theorem dl_moved {a : ℝ} (ha : 0 < a) (h : HField) : dl a h = moved 2 (dAut ha) h :=
  S03S2.chg_congr' 2 (fun _ hz => (act_dAut ha hz).symm) h

/-- **The rooted disk of a fine field does not depend on the dilation**, for root-invariant tests. -/
theorem rooted_dl {h : HField} (hh : P470.Fine h) {a : ℝ} (ha : 0 < a) (e : Bool) {V : Type} {f : S05.D → V} (hf : S05.RootInvariant 2 f) :
    f (rootedDisk (dl a h) e) = f (rootedDisk h e) := by
  refine (P470.fine_root (f := toStrip 2 h) (f' := toStrip 2 (dl a h)) (θ := dAut ha) (by rwa [S06P9.ofStrip_toStrip]) ?_ ?_ ?_ hf).symm
  · have h1 (k : HField) : S05.unitField 2 (diskState 2 (toStrip 2 k)) = chg 2 dWin uncayley k := P468.rootedDisk_unit k e
    rw [h1, h1, dl_moved ha, P470.unit_moved]
  · cases e <;> simp
  · cases e
    · exact dAut_one ha
    · exact dAut_neg ha

theorem rooted_nrm {h : HField} (hh : P470.Fine h) (hG : h ∈ G0) (e : Bool) {V : Type} {f : S05.D → V} (hf : S05.RootInvariant 2 f) :
    f (rootedDisk (nrm h) e) = f (rootedDisk h e) := by
  rw [P467.nrm_eq hG]; exact rooted_dl hh (P467.md_pos hG) e hf

theorem fine_marked {p : ℝ × ℝ} (hp : p ∈ F04.positiveQuadrant) : ∀ᵐ d ∂S05.J 2 p, P470.Fine (markedField 2 d) := by
  obtain ⟨A, hAm, hAF, -, hA⟩ := P470.exists_fine
  have hs : 0 < p.1 + p.2 := add_pos hp.1 hp.2
  have ht : p.1 / (p.1 + p.2) ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hp.1 hs, (div_lt_one hs).2 (lt_add_of_pos_right _ hp.2)⟩
  have hm : ∀ᵐ d ∂S05.J 2 p, Marks d.1.2 d.2 := P281.presc_marks P430.disk_limit (Or.inr rfl) hs ht
  filter_upwards [P470.parent_ae hAm hAF hA hp, hm] with d hd hm
  obtain ⟨g, hg, -, -⟩ := P468.marked_moved hm
  rw [hg]; exact (hAF _ hd.mem).moved g

/-- The canonical chart of the disk with a prescribed split. -/
def nJ (p : ℝ × ℝ) : Measure HField := (S05.J 2 p).map fun d => nrm (P281.markedVer 2 d)

theorem measurable_nv : Measurable fun d : S05.MarkedD => nrm (P281.markedVer 2 d) := P467.measurable_nrm.comp (P281.measurable_markedVer 2)

theorem nJ_int {p : ℝ × ℝ} (hp : p ∈ F04.positiveQuadrant) (hG : ∀ᵐ d ∂S05.J 2 p, P281.markedVer 2 d ∈ G0) (e : Bool)
    {f : S05.D → ℝ≥0∞} (mf : Measurable f) (hf : S05.RootInvariant 2 f) :
    ∫⁻ h, f (rootedDisk h e) ∂nJ p = ∫⁻ d, f d ∂S05.K 2 (p.1 + p.2) := by
  rw [nJ, lintegral_map (f := fun h => f (rootedDisk h e)) (mf.comp (P468.measurable_rootedDisk e)) measurable_nv, ← P468.critical_rooted_integral p hp e mf hf]
  refine lintegral_congr_ae ?_
  filter_upwards [hG, P467.marked_lens hp, fine_marked hp] with d h1 h2 h3
  rw [h2.1] at h3 ⊢
  exact rooted_nrm h3 h1 e hf

/-! ### A constant added -/

theorem rooted_shift (h : HField) (b : ℝ) (e : Bool) : rootedDisk (IGBlueprint.shift h b) e = (P230.resc b (rootedDisk h e).1, (rootedDisk h e).2) := by
  unfold rootedDisk
  rw [S08J.chg_shift S06P9.conf_exp, P230.diskState_shift]

theorem resc_area (b : ℝ) (D : DiskState) : ((P230.resc b D).2.1 : Measure ℂ) = (P230.fac (2 * b) : ℝ≥0∞) • (D.2.1 : Measure ℂ) :=
  FiniteMeasure.toMeasure_smul _ _

theorem supp_resc {D : DiskState} (b : ℝ) (h : S05.DiskDataSupported D) : S05.DiskDataSupported (P230.resc b D) := by
  constructor
  · rw [resc_area, Measure.smul_apply, h.1, smul_zero]
  · rw [P467.resc_len, Measure.smul_apply, h.2, smul_zero]

theorem supp_resc_iff {D : DiskState} (b : ℝ) : S05.DiskDataSupported (P230.resc b D) ↔ S05.DiskDataSupported D := by
  refine ⟨fun h => ⟨?_, ?_⟩, supp_resc b⟩
  · have h1 := h.1
    rw [resc_area, Measure.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (P467.fac_ne _)
  · have h1 := h.2
    rw [P467.resc_len, Measure.smul_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (P467.fac_ne _)

theorem aem_ball {m : Measure ℂ} (h : m (Metric.closedBall (0 : ℂ) 1)ᶜ = 0) {g : ℂ → ℂ} (hg : ContinuousOn g (Metric.closedBall 0 1)) :
    AEMeasurable g m := by
  have h1 := hg.aemeasurable (μ := m) Metric.isClosed_closedBall.measurableSet
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_iff.2 h)] at h1

theorem circle_ball {m : Measure ℂ} (h : m boundaryCircleᶜ = 0) : m (Metric.closedBall (0 : ℂ) 1)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.2 fun _ hz => mem_closedBall_zero_iff.2 (le_of_eq hz)) h

theorem resc_inv (b : ℝ) {f : S05.D → ℝ≥0∞} (hf : S05.RootInvariant 2 f) : S05.RootInvariant 2 fun d => f (P230.resc b d.1, d.2) := by
  intro d d' g h1 h2 hg hc hs ha hl
  have hh := Srf.mk.inj hs
  refine hf (P230.resc b d.1, d.2) (P230.resc b d'.1, d'.2) g (supp_resc b h1) (supp_resc b h2) hg hc ?_ ?_ ?_
  · have e1 : S05.unitField 2 d'.1 = chg 2 dWin g (S05.unitField 2 d.1) := eq_of_heq hh.2.1
    have e2 : (fun _ : Fin 1 => bdryMark dWin d'.2) = fun i => ((fun _ : Fin 1 => bdryMark dWin d.2) i).comap g ⊓ 𝓟 (points dWin) := hh.2.2
    unfold S05.rootSurface Srf.pull
    simp only
    rw [P230.unitField_resc, P230.unitField_resc, e1, e2, S08J.chg_shift (show Conf g dWin dWin from ⟨hg.1, hg.2.injOn, hg.2.mapsTo⟩)]
  · show ((P230.resc b d.1).2.1 : Measure ℂ) = ((P230.resc b d'.1).2.1 : Measure ℂ).map g
    rw [resc_area, resc_area, Measure.map_smul _ (aem_ball h2.1 hc), ha]
  · show ((P230.resc b d.1).2.2 : Measure ℂ) = ((P230.resc b d'.1).2.2 : Measure ℂ).map g
    rw [P467.resc_len, P467.resc_len, Measure.map_smul _ (aem_ball (circle_ball h2.2) hc), hl]

theorem resc_K {l s : ℝ} (hl : 0 < l) (hs : 0 < s) {f : S05.D → ℝ≥0∞} (mf : Measurable f) :
    ∫⁻ d, f (P230.resc (Real.log l) d.1, d.2) ∂S05.K 2 s = ∫⁻ d, f d ∂S05.K 2 (l * s) := by
  have h := P467.root_resc hl hs
  show ∫⁻ d, f (P230.resc (Real.log l) d.1, d.2) ∂sampledRootLaw 2 s = ∫⁻ d, f d ∂sampledRootLaw 2 (l * s)
  rw [← h, lintegral_map mf ((P230.measurable_resc _).prodMap measurable_id)]
  rfl

end CriticalFK.P769
