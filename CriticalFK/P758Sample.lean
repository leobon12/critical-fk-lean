import CriticalFK.P601Critical
import CriticalFK.P430Int
import CriticalFK.P131Data
import MoT.S24N1DA
import MoT.S15O3F
import MoT.S04L2B
import MoT.S04C3B

/-! P758: almost every critical disk of length one has, in the half-plane, a radial part with a strict maximum at 0, and lies in `H^{-1/8}_loc`. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P758
open S04 S49

/-- The two radial deficits at drift 0 are positive off 0. -/
theorem ae_hat : ∀ᵐ w ∂twoSided, hat 2 0 w 0 = 0 ∧ ∀ x : ℝ, x ≠ 0 → hat 2 0 w x < 0 := by
  have h := S04L2.ae_condPosLaw (v := 2) (d := 0) two_pos le_rfl
  have q := (S04B2.mp_hv 2 0).quasiMeasurePreserving
  filter_upwards [q.ae (Measure.quasiMeasurePreserving_fst.ae h), q.ae (Measure.quasiMeasurePreserving_snd.ae h)] with w h1 h2
  constructor
  · unfold hat
    rw [ite_eq_left le_rfl, Real.toNNReal_zero]
    exact neg_eq_zero.2 h2.1
  · intro x hx
    unfold hat
    split_ifs with h0
    · exact neg_neg_of_pos (h2.2 _ (Real.toNNReal_pos.2 (lt_of_le_of_ne h0 (Ne.symm hx))))
    · exact neg_neg_of_pos (h1.2 _ (Real.toNNReal_pos.2 (by linarith)))

/-- What is needed of the field of a disk. -/
def Field1 (H : HField) : Prop := S24N1D.Top 2 H ∧ NegSobolev (1 / 8) H

theorem field_sample {w : TwoSided} {Y : HField} (hw : S06O2.GoodTwo w) (hh : hat 2 0 w 0 = 0 ∧ ∀ x : ℝ, x ≠ 0 → hat 2 0 w x < 0)
    (hY : S06P8A.GoodLat Y) (hn : NegSobolev (1 / 8) Y) (c : ℝ) :
    Field1 (chg 2 hWin Complex.log (IGBlueprint.shift (stripShape 2 (w, Y)) c)) := by
  have hd : S04.drift 2 = 0 := by unfold S04.drift Q QuantumZipper.Qc; norm_num
  have hg : S06O2.GoodPath (hat 2 0 w) := S06O2.hat_good 0 hw
  have hg' : S06O2.GoodPath fun x => c + hat 2 0 w x := SRO3.GoodPath.add_const hg c
  have e : stripShape 2 (w, Y) = chg 2 quantumStrip Complex.exp (radField 2 (hat 2 0 w) Y) := by
    unfold stripShape
    rw [hd]; exact (S06O2.chg_radField hg.1 2 Y).symm
  have e2 : chg 2 hWin Complex.log (IGBlueprint.shift (stripShape 2 (w, Y)) c) = radField 2 (fun x => c + hat 2 0 w x) Y := by
    rw [S08J.chg_shift S06P9.conf_log, e, ← S04C3.shift_rad hg]
    exact congrArg (fun h => IGBlueprint.shift h c) (S06P9.ofStrip_toStrip 2 _)
  rw [e2]
  refine ⟨fun x hx => ?_, S15O3.radField_neg 2 hg' hn⟩
  have h := (S06P8A.mode_rad 2 hg' hY).2
  unfold S06P8A.rad
  rw [h]
  have := hh.2 x hx
  show c + hat 2 0 w x < c + hat 2 0 w 0
  rw [hh.1]; linarith

theorem ae_field : ∀ᵐ d ∂diskLaw 2 1, Field1 (chg 2 hWin Complex.log d.1) := by
  have := P625.standard_diskState
  have := P101.shape_prob (γ := 2) (Or.inr rfl)
  apply P131.ae_push ((P101.measurable_state 2).comp (measurable_const.prodMk measurable_id))
  have e2 : shapeLaw 2 = stripNoiseLaw := by unfold shapeLaw; exact ite_eq_left rfl
  rw [e2]
  have h1 : ∀ᵐ p ∂fieldSample hWin latH, hat 2 0 p.1 0 = 0 ∧ ∀ x : ℝ, x ≠ 0 → hat 2 0 p.1 x < 0 :=
    Measure.quasiMeasurePreserving_fst.ae ae_hat
  have h2 : ∀ᵐ p ∂fieldSample hWin latH, S06P8A.GoodLat p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (S06O2.ae_lateral.and S06P1B.lateral_mode_zero)
  have h3 : ∀ᵐ p ∂fieldSample hWin latH, NegSobolev (1 / 8) p.2 := Measure.quasiMeasurePreserving_snd.ae S15O3.ae_latH
  filter_upwards [SRO3.ae_good_sample latH, h1, h2, h3] with p a1 a2 a3 a4
  exact field_sample a1 a2 a3 a4 _

/-- The states of length one which are used. -/
def Good (D : DiskState) : Prop :=
  P601.CriticalReady D ∧ CircleLength D.2.2 1 ∧ Field1 (chg 2 hWin Complex.log D.1)

theorem ae_good : ∀ᵐ D ∂diskLaw 2 1, Good D := by
  filter_upwards [P601.critical_ready one_pos, (P430.disk_limit 1 one_pos).2.1, ae_field] with D h1 h2 h3
  exact ⟨h1, h2.1, h3⟩

end CriticalFK.P758
