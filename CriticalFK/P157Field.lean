import CriticalFK.P132Final
import CriticalFK.P130Length
import CriticalFK.P101DiskLaw

/-! P157: the fields of critical disks of a random perimeter are locally free. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal
namespace CriticalFK.P157
open S04 S06

/-- The field of the disk in the unit disk. -/
def uf (s : ℝ) (ω : StripNoise) : Fld dWin := chg 2 dWin P132.lg (S04.diskField 2 s ω)

lemma measurable_state2 : Measurable fun p : ℝ × StripNoise => diskState 2 (S04.diskField 2 p.1 p.2) :=
  P101.measurable_state 2

lemma measurable_dfield : Measurable fun p : ℝ × StripNoise => S04.diskField 2 p.1 p.2 :=
  measurable_fst.comp measurable_state2

lemma measurable_uf : Measurable fun p : ℝ × StripNoise => uf p.1 p.2 :=
  (measurable_chg 2 P132.conf_lg).comp measurable_dfield

lemma measurable_uf1 (s : ℝ) : Measurable (uf s) := by
  have h : Measurable (fun ω : StripNoise => ((s, ω) : ℝ × StripNoise)) := measurable_prodMk_left
  have h2 := measurable_uf.comp h
  simp only [Function.comp_def] at h2
  exact h2

/-- The perimeter of the shape is a positive real number. -/
lemma perim_pos (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) : ∀ᵐ ω ∂shapeLaw 2,
    boundaryScale 2 * (shapePerimeter 2 ω).toReal ≠ 0 := by
  have D1 := P131.data_of h1 h2 (Or.inr rfl) one_pos
  have D2 := P131.data_of h1 h2 (Or.inr rfl) two_pos
  filter_upwards [ae_of_ae_map D1.meas.aemeasurable D1.circle, ae_of_ae_map D2.meas.aemeasurable D2.circle] with ω a b h0
  have e : S04.diskField 2 1 ω = S04.diskField 2 2 ω := by
    unfold S04.diskField perimeterShift; rw [div_div, div_div, h0, div_zero, div_zero]
  have := a.2.1.symm.trans ((by rw [e] : _ = _).trans b.2.1)
  rw [ENNReal.ofReal_eq_ofReal_iff zero_le_one zero_le_two] at this
  norm_num at this

lemma field_shift {ω : StripNoise} (h : boundaryScale 2 * (shapePerimeter 2 ω).toReal ≠ 0) {l : ℝ} (hl : 0 < l) :
    uf l ω = IGBlueprint.shift (uf 1 ω) (Real.log l) := by
  have e : S04.diskField 2 l ω = IGBlueprint.shift (S04.diskField 2 1 ω) (Real.log l) := by
    unfold S04.diskField
    rw [P130.shift_shift]
    congr 1
    unfold perimeterShift
    rw [div_self two_ne_zero, one_mul, one_mul, div_div, div_div, Real.log_div hl.ne' h,
      Real.log_div one_ne_zero h, Real.log_one]
    ring
  unfold uf
  rw [e]
  unfold IGBlueprint.shift
  rw [S03S2.chg_add 2 P132.conf_lg _ continuousOn_const]

lemma pf_state (s : ℝ) (ω : StripNoise) : P132.pf 2 (diskState 2 (S04.diskField 2 s ω)) = uf s ω := rfl

lemma loc_uf (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) : LocGFF dWin ((shapeLaw 2).map (uf 1)) := by
  have D1 := P131.data_of h1 h2 (Or.inr rfl) one_pos
  have h := P132.loc_pf D1
  rw [diskLaw, Measure.map_map (P132.measurable_pf 2) D1.meas] at h
  exact h

lemma loc_one (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    LocGFF dWin ((ν.prod (shapeLaw 2)).map fun p => uf 1 p.2) := by
  have := (P131.data_of h1 h2 (Or.inr rfl) one_pos).shape
  have h : (ν.prod (shapeLaw 2)).map Prod.snd = shapeLaw 2 := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  have m : Measurable (uf 1) := measurable_uf1 1
  have e : (ν.prod (shapeLaw 2)).map (fun p => uf 1 p.2) = (shapeLaw 2).map (uf 1) := by
    rw [← h, Measure.map_map m measurable_snd, h]; rfl
  rw [e]; exact loc_uf h1 h2

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem loc_mix (h1 : S04.L4_4_joint) (h2 : S04.L4_4_limit) (hν : ∀ᵐ l ∂ν, 0 < l) :
    LocGFF dWin ((ν.prod (shapeLaw 2)).map fun p => uf p.1 p.2) := by
  have D1 := P131.data_of h1 h2 (Or.inr rfl) one_pos
  have := D1.shape
  have m1 : Measurable fun p : ℝ × StripNoise => uf 1 p.2 := (measurable_uf1 1).comp measurable_snd
  have L1 : LocGFF dWin ((ν.prod (shapeLaw 2)).map fun p => uf 1 p.2) := loc_one h1 h2 ν
  have L2 := P127.loc_shift m1 L1 (X := fun p => Real.log p.1) (Real.measurable_log.comp measurable_fst)
  rwa [Measure.map_congr (g := fun p : ℝ × StripNoise => uf p.1 p.2)] at L2
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hν, Measure.quasiMeasurePreserving_snd.ae (perim_pos h1 h2)] with p a b
  exact (field_shift b a).symm

end CriticalFK.P157
