import CriticalFK.P1944Plan
import CriticalFK.P1974Chart
import CriticalFK.P1974Inj
import CriticalFK.P1946Kid

/-! P1974: **`P1944.Gap1`**: the piece number i of a disk which reads (D,m,T) reads its own domain, with the constant of the piece. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1974
open P1854 P1944
open S10 (heightGap)
open S09 (unitChart)

/-- A constant added in the chart is a constant added to the field. -/
theorem pull_const {U V : Window} {f : ℂ → ℂ} (hf : MoT.Conf f V U) (b : ℝ) (h : Fld U) :
    pullAdd V f (fun _ => b) h = shift (MoT.chg 0 V f h) b := by
  refine MoT.S03S2.fext fun φ => ?_
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hf.diff hf.inj hf.maps φ
  unfold MoT.chg
  rw [P231.corr_zero, P02.shift_apply, hψ.apply hf.diff hf.inj hf.maps continuousOn_const h, hψ.apply hf.diff hf.inj hf.maps continuousOn_const h,
    integral_const_mul, integral_const_mul, zero_mul, add_zero]

theorem Q_two : MoT.Q 2 = 2 := by norm_num [MoT.Q, QuantumZipper.Qc]

/-- The field of a disk in units of the length r. -/
theorem unit_scale {r : ℝ} (d : S04.DiskState) : S05.unitField 2 (S08.scaleDisk (r ^ 2) d) = shift (S05.unitField 2 d) (Real.log r) := by
  have e : (S08.scaleDisk (r ^ 2) d).1 = shift d.1 (Real.log r) := by
    show shift _ (Real.log (r ^ 2) / 2) = _
    congr 1; rw [Real.log_pow]; push_cast; ring
  unfold S05.unitField
  rw [e]
  exact P65.chg_shift 2 P189.conf_logUncayley _ _

theorem smp_disk (S : Scene) (τ : Tapes) (A : Adr) : (smpAt S τ A).1.1.1 = (giftAt S τ A).disk.1 := by
  show ((giftAt S τ A).start (τ A.1).1 A.2).1 = _
  unfold Gift.start
  split_ifs <;> rfl

theorem Gap1_of : CriticalFK.P1944.Gap1 := by
  intro S τ A D m T i c hS hR hc
  set w := smpAt S τ A with hw
  set n := S48.bySize (P650.path w) i with hn
  have hc : P650.pc w n = some c := hc
  obtain ⟨hF, hK⟩ := hS.fits n c hc
  have hemb : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, emb S τ (A.1,A.2 ++ [i]) z = emb S τ A (P650.cht w n z) := fun z hz => P1946.kid_emb hF hz
  have hcl : MapsTo (P650.cht w n) (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun z hz => by
    rw [← step_eq hS hz]; exact step_closed hS hz
  -- the map of the child is continuous, so `toMap` is not junk
  have hcont : Continuous fun z : S07.ClosedDisk => emb S τ (A.1,A.2 ++ [i]) z := by
    have h1 : Continuous fun z : S07.ClosedDisk => (chartAt S τ A).embed (P650.cht w n z) :=
      (chartAt S τ A).continuous_embed.comp (continuousOn_iff_continuous_domRestrict.1 hF.cont)
    refine h1.congr fun z => ?_
    rw [hR.embed (hcl z.2), hemb z z.2]
  have hq : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (chartAt S τ (A.1,A.2 ++ [i])).embed z = emb S τ (A.1,A.2 ++ [i]) z := fun z hz => by
    have h1 : (chartAt S τ (A.1,A.2 ++ [i])).chart = ⟨fun z : S07.ClosedDisk => emb S τ (A.1,A.2 ++ [i]) z,hcont⟩ := dite_eq_left hcont
    unfold S11.QuantumChart.embed
    rw [h1]
    show emb S τ (A.1,A.2 ++ [i]) (S11.closedRetraction z) = _
    rw [S11.closedRetraction_of_mem ⟨z,hz⟩]
  have hu : Under (chartAt S τ A) (chartAt S τ (A.1,A.2 ++ [i])) (P650.cht w n) :=
    ⟨hF.conf, hF.cont, cht_inj hS hc, fun z hz => by rw [hq z hz, hemb z hz, hR.embed (hcl hz)]⟩
  have hO := under_open hR.fits hu
  let D' : Window := ⟨pt ⁻¹' ((chartAt S τ (A.1,A.2 ++ [i])).embed '' IGBlueprint.D), hO.preimage OnePoint.continuous_coe⟩
  have hD : points D' = pt ⁻¹' ((chartAt S τ (A.1,A.2 ++ [i])).embed '' IGBlueprint.D) := rfl
  have hle : D' ≤ D := under_le hR.fits hu hD
  have hf' := under_fits hR.fits hu hD
  -- the length
  obtain ⟨j, c₁, hj, hc₁, -, hp, -⟩ := P1944.exists_piece hS i
  obtain rfl : c₁ = c := Option.some.inj (hc₁.symm.trans hc)
  have hlen : lenAt S τ (A.1,A.2 ++ [i]) = lenAt S τ A * c₁.perimeter := by rw [hp]; exact P1946.kid_len hj
  have hdisk : (giftAt S τ (A.1,A.2 ++ [i])).disk = P650.dsk w n := by
    rw [show giftAt S τ (A.1,A.2 ++ [i]) = _ from P1946.gift_sub S τ A i]; rfl
  have hfield : (giftAt S τ (A.1,A.2 ++ [i])).field = P650.fld w n := by
    rw [show giftAt S τ (A.1,A.2 ++ [i]) = _ from P1946.gift_sub S τ A i]; rfl
  refine ⟨D', ?_, hle, by rw [hlen]; exact mul_pos hR.pos hF.per, hf', ?_, ?_⟩
  · rw [hD]
    exact congrArg _ (image_congr fun z hz => hq z (Metric.ball_subset_closedBall hz))
  · -- the real field
    have h1 := under_pulls (U := ⊤) (U' := ⊤) hR.fits hf' hu 2 le_top le_top le_rfl (L := S.real) (by rw [Q_two]; exact hR.liou)
    rw [Q_two, P62.Boundary.restrict_self] at h1
    convert h1 using 1
    have h2 : MoT.chg 2 dWin (P650.cht w n) (S05.unitField 2 (giftAt S τ A).disk.1) = shift (S05.unitField 2 (P650.dsk w n).1) (Real.log c₁.perimeter) := by
      rw [← smp_disk]; exact hF.unit
    unfold P1854.diskAt
    rw [unit_scale, unit_scale, P65.chg_shift 2 hF.conf, h2, Lib.N25_2Pin.shift_shift, hlen, hdisk, Real.log_mul hR.pos.ne' hF.per.ne', add_comm]
  · -- the scalar field
    have h1 := under_pulls hR.fits hf' hu 0 le_rfl le_rfl hle (by rw [P231.Q_nil]; exact hR.scalar)
    rw [P231.Q_nil] at h1
    convert h1 using 1
    have h2 : P650.fld w n = pullAdd dWin (P650.cht w n) (fun _ => -S44.cutConst 0 c₁) (giftAt S τ A).field := by
      unfold P650.fld; rw [hc]; rfl
    rw [hfield, h2, pull_const hF.conf, P65.chg_shift 0 hF.conf, Lib.N25_2Pin.shift_shift, add_mul, div_mul_cancel₀ _ S10.heightGap_pos.ne']
    congr 1; ring

end CriticalFK.P1974
