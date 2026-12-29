import CriticalFK.P472Stop
import CriticalFK.P106Field
import CriticalFK.P46Transfer
import CriticalFK.S44Glue

/-! P472, part 8: **from every split to random splits.** A field which is read through a conformal chart that depends on the curve alone is a
measurable function of the sample; whether it is good does not depend on the chart. So "bad" is a null set for the mixture. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint MoT
open scoped ENNReal NNReal
namespace CriticalFK.P472
open CriticalFK.S05 P114
open S04 (DiskAut autMap uncayley)
open P88 (moved act autM autI)
open P112 (Marks)
open P106 (Gen drv Wr)
open QuantumZipper (H fwdMapInv)

variable {d : MarkedD} {g : Geometry}

theorem act_map (θ : DiskAut) {z : ℂ} (hz : z ∈ points hWin) : S04.cayley (act θ z) = autMap θ (S04.cayley z) := P88.cayley_act hz

/-- A rotation after an affine map of the half-plane is an automorphism of the disk. -/
theorem exists_affine {t : ℂ} (ht : ‖t‖ = 1) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ θ : DiskAut, ∀ z ∈ points hWin, autMap θ (S04.cayley z) = t * S04.cayley (a * z + b) := by
  have hs := Real.sqrt_pos.2 ha
  have hdet : Real.sqrt a * (Real.sqrt a)⁻¹ - (b * (Real.sqrt a)⁻¹) * 0 = 1 := by
    rw [mul_zero, sub_zero, mul_inv_cancel₀ hs.ne']
  refine ⟨autM (rot t ht) (P88.ofMat hdet), fun z hz => ?_⟩
  have h1 : ‖S04.cayley z‖ < 1 := P88.cayley_lt hz
  rw [P88.autM_map _ _ h1.le, rot_map, ← act_map _ hz, P88.act_ofMat hdet hz]
  congr 2
  unfold P88.mob
  have h2 : ((Real.sqrt a : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h3 : ((Real.sqrt a : ℝ) : ℂ) * ((Real.sqrt a : ℝ) : ℂ) = a := by exact_mod_cast Real.mul_self_sqrt ha.le
  push_cast
  field_simp
  linear_combination z * h3

/-- The parent chart, with a value for bad marks. -/
def Mb (q : ℂ × ℂ) : ℂ → ℂ :=
  open Classical in if ‖q.1‖ = 1 ∧ ‖q.2‖ = 1 ∧ q.1 ≠ q.2 then P110.Mo q.1 (P101.mid q.1 q.2) else S04.cayley

theorem Mb_eq (hd : Marks d) : Mb (d.1.2, d.2) = Ma d := by
  unfold Mb; exact ite_eq_left ⟨hd.1, hd.2.1, hd.2.2⟩

theorem Mb_conf (q : ℂ × ℂ) : Conf (Mb q) hWin dWin := by
  unfold Mb
  split_ifs with h
  · have hm1 := P101.mid_norm q.1 q.2
    have hm := P101.mid_im h.1 h.2.1 h.2.2
    refine ⟨fun z hz => (P110.mo_cont hm (le_of_lt hz)).differentiableWithinAt, fun z hz w hw e =>
      P110.mo_inj h.1 hm1 hm (show 0 ≤ z.im from le_of_lt hz) (show 0 ≤ w.im from le_of_lt hw) e, fun z hz => ?_⟩
    exact P88.mem_disk.2 (P110.mo_lt h.1 hm1 hm hz)
  · exact P88.conf_cayley

theorem Mb_meas (z : ℂ) : Measurable fun q : ℂ × ℂ => Mb q z := by
  classical
  have hs : MeasurableSet {q : ℂ × ℂ | ‖q.1‖ = 1 ∧ ‖q.2‖ = 1 ∧ q.1 ≠ q.2} :=
    (measurableSet_eq_fun measurable_fst.norm measurable_const).inter
      ((measurableSet_eq_fun measurable_snd.norm measurable_const).inter (measurableSet_eq_fun measurable_fst measurable_snd).compl)
  have e : (fun q : ℂ × ℂ => Mb q z) = fun q => if q ∈ {q : ℂ × ℂ | ‖q.1‖ = 1 ∧ ‖q.2‖ = 1 ∧ q.1 ≠ q.2} then
      P110.Mo q.1 (P101.mid q.1 q.2) z else S04.cayley z := by
    funext q; unfold Mb; split_ifs <;> simp_all
  rw [e]
  refine Measurable.ite hs ?_ measurable_const
  unfold P110.Mo
  have := P101.measurable_mid
  fun_prop

/-- The field of the parent in the half-plane with the tip `0` and the target at infinity. -/
def Kf (d : MarkedD) : HField := chg 2 hWin (Mb (d.1.2, d.2)) (unitField 2 d.1.1)

theorem conf_logu : Conf (fun z => Complex.log (S04.uncayley z)) dWin quantumStrip :=
  S06P9.conf_log.comp P88.conf_uncayley

theorem Kf_meas : Measurable Kf := by
  have h1 : Measurable fun d : MarkedD => unitField 2 d.1.1 := (measurable_chg 2 conf_logu).comp measurable_fst.fst.fst
  have h2 := MoT.S05M6.measurable_chg_family (Ω := ℂ × ℂ) 2 (U := dWin) (V := hWin) Mb_conf fun z _ => Mb_meas z
  have h3 : Measurable fun d : MarkedD => ((d.1.2, d.2) : ℂ × ℂ) := measurable_fst.snd.prodMk measurable_snd
  have h4 : Measurable fun d : MarkedD => (unitField 2 d.1.1, ((d.1.2, d.2) : ℂ × ℂ)) := h1.prodMk h3
  exact Measurable.comp (f := fun d : MarkedD => (unitField 2 d.1.1, ((d.1.2, d.2) : ℂ × ℂ))) h2 h4

/-- **The field of a state, up to an automorphism.** -/
theorem state_rep (hd : Marks d) (hg : Gen g) (s : ℝ≥0) :
    ∃ θ : DiskAut, chg 2 hWin (fwdMapInv (Wr g) s) (Kf d) = moved 2 θ (kf 2 (stateAt 2 d g s)) := by
  obtain ⟨a, b, hA⟩ := exists_aff hd hg s
  obtain ⟨θ, hθ⟩ := exists_affine (show ‖tgt d g s‖ = 1 from (tgt_spec hd hg.tame hg.full0 s).1) hA.pos b
  refine ⟨θ, ?_⟩
  have hc : Conf (fwdMapInv (Wr g) s) hWin hWin := by
    have h := P106.conf g s
    exact ⟨h.1, h.2.injOn, fun z hz => (h.2.mapsTo hz).1⟩
  unfold Kf P88.moved
  rw [kf_state hd hg.tame hg.full0, chg_comp 2 (Mb_conf _) hc, chg_comp 2 ((conf_tch hd hg.tame hg.full0 s).comp P88.conf_cayley) (P88.conf_act θ)]
  refine S03S2.chg_congr' 2 (fun z hz => ?_) _
  show Mb (d.1.2, d.2) (fwdMapInv (Wr g) s z) = tch d g s (S04.cayley (act θ z))
  rw [act_map θ hz, hθ z hz, hA.map z hz, Mb_eq hd, P106.Wr_eq hg.ok]

theorem state_GS (hd : Marks d) (hg : Gen g) (s : ℝ≥0) :
    chg 2 hWin (fwdMapInv (Wr g) s) (Kf d) ∈ GS ↔ kf 2 (stateAt 2 d g s) ∈ GS := by
  obtain ⟨θ, h⟩ := state_rep hd hg s
  rw [h, GS_iff]

/-! ### The transfer -/

open S44 in
theorem mix_null {ρ : Measure (ℝ × ℝ)} (hρ : SplitLaw ρ) {N : Set S07.CutSample} (hN : MeasurableSet N)
    (h : ∀ z ∈ F04.positiveQuadrant, cutLaw z N = 0) : cutMix ρ N = 0 := by
  unfold cutMix
  rw [Measure.bind_apply hN measurable_cutLaw.aemeasurable]
  exact (lintegral_eq_zero_iff ((Measure.measurable_coe hN).comp measurable_cutLaw)).2 (hρ.2.mono fun z hz => h z hz)

/-- Fields read in a chart which depends on the curve. -/
theorem bad_meas {φ : Geometry → ℂ → ℂ} (hc : ∀ g, Conf (φ g) hWin hWin) (hφ : ∀ z ∈ points hWin, Measurable fun g => φ g z)
    {C : Set Geometry} (hC : MeasurableSet C) : MeasurableSet {p : S07.CutSample | p.2 ∈ C ∧ chg 2 hWin (φ p.2) (Kf p.1) ∉ GS} := by
  have h2 := MoT.S05M6.measurable_chg_family (Ω := Geometry) 2 (U := hWin) (V := hWin) hc hφ
  exact (measurable_snd hC).inter ((h2.comp ((Kf_meas.comp measurable_fst).prodMk measurable_snd)) GS_meas).compl

end CriticalFK.P472
