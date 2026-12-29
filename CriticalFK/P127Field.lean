import CriticalFK.P127Weyl
import CriticalFK.P127Count
import CriticalFK.S06StatementsProxyLocal
import MoT.S03S2G
import MoT.S03A10AB
import MoT.S03A1AG

/-! P127: the path infimum of a field. Transfer between fields with the same law, and the effect of the
addition of a continuous function which is bounded below. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal Classical
namespace CriticalFK.P127
open CriticalFK.S06 MoT.Anc MoT.S03F1 MoT.S03S2

variable {U : Window} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}

/-- The path infimum of a field, and its Borel version. -/
def low (U : Window) (ε : ℝ) (h : Fld U) : ℝ≥0∞ := lowerCost (points U) (localProxy U h) ε
def lowF (U : Window) (ε : ℝ) (h : Fld U) : ℝ≥0∞ := lowQ (points U) ε (localProxy U h)

theorem local_spec (hD : D4_6_proxy_repaired) : LocalVersion localProxy := hD.2.2.2.2.2.2.2

theorem measurable_lowF (hD : D4_6_proxy_repaired) (U : Window) (ε : ℝ) : Measurable (lowF U ε) :=
  (measurable_lowQ _ _).comp ((local_spec hD).1 U).1

theorem low_eq (hD : D4_6_proxy_repaired) {μ : Measure (Fld U)} (hμ : LocGFF U μ) (hU : IsConnected (points U))
    {ε : ℝ} (hε : 0 < ε) : ∀ᵐ h ∂μ, low U ε h = lowF U ε h :=
  ((local_spec hD).2.1 U μ hμ hU).mono fun _ hh => lowerCost_eq_lowQ hh hε

/-- Positivity depends only on the law. -/
theorem pos_law (hD : D4_6_proxy_repaired) (hU : IsConnected (points U)) {ε : ℝ} (hε : 0 < ε) {Ω' : Type} [MeasurableSpace Ω']
    {P' : Measure Ω'} {h : Ω → Fld U} {h' : Ω' → Fld U} (mh : Measurable h) (mh' : Measurable h')
    (hl : LocGFF U (P.map h)) (he : P'.map h' = P.map h) (hp : ∀ᵐ ω ∂P, 0 < low U ε (h ω)) :
    ∀ᵐ ω ∂P', 0 < low U ε (h' ω) := by
  have hS : MeasurableSet {x : Fld U | 0 < lowF U ε x} := measurableSet_lt measurable_const (measurable_lowF hD U ε)
  have h1 : ∀ᵐ x ∂P.map h, 0 < lowF U ε x := by
    rw [ae_map_iff mh.aemeasurable hS]
    filter_upwards [hp, ae_of_ae_map mh.aemeasurable (low_eq hD hl hU hε)] with ω a b
    rwa [← b]
  have h2 : ∀ᵐ x ∂P'.map h', 0 < low U ε x := by
    rw [he]
    filter_upwards [h1, low_eq hD hl hU hε] with x a b
    rwa [b]
  exact ae_of_ae_map mh'.aemeasurable h2

/-- The addition of a continuous function `≥ -M`. -/
theorem weyl_low (hW : U4_6_versions_repaired) [IsProbabilityMeasure P] {h g : Ω → Fld U} {f : Ω → ℂ → ℝ} {M : Ω → ℝ}
    (mh : Measurable h) (mg : Measurable g) (lh : LocGFF U (P.map h)) (lg : LocGFF U (P.map g))
    (hf : ∀ᵐ ω ∂P, ContinuousOn (f ω) (points U) ∧ g ω = h ω + regular U (f ω))
    (hM : ∀ᵐ ω ∂P, ∀ z ∈ points U, -M ω ≤ f ω z) (ε : ℝ) :
    ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (-(xi0 * M ω))) * low U ε (h ω) ≤ low U ε (g ω) := by
  filter_upwards [hW P U h g f mh mg lh lg hf, hM] with ω h1 h2
  refine lowerCost_weight h1 (fun z hz => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) ε
  rw [← mul_neg]
  exact mul_le_mul_of_nonneg_left (h2 z hz) gamma0_spec.2.2.1.le

theorem weyl_pos (hW : U4_6_versions_repaired) [IsProbabilityMeasure P] {h g : Ω → Fld U} {f : Ω → ℂ → ℝ} {M : Ω → ℝ}
    (mh : Measurable h) (mg : Measurable g) (lh : LocGFF U (P.map h)) (lg : LocGFF U (P.map g))
    (hf : ∀ᵐ ω ∂P, ContinuousOn (f ω) (points U) ∧ g ω = h ω + regular U (f ω))
    (hM : ∀ᵐ ω ∂P, ∀ z ∈ points U, -M ω ≤ f ω z) {ε : ℝ} (hp : ∀ᵐ ω ∂P, 0 < low U ε (h ω)) :
    ∀ᵐ ω ∂P, 0 < low U ε (g ω) := by
  filter_upwards [weyl_low hW mh mg lh lg hf hM ε, hp] with ω h1 h2
  exact (ENNReal.mul_pos (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' h2.ne').trans_le h1

theorem loc_shift [IsProbabilityMeasure P] {h : Ω → Fld U} (mh : Measurable h) (lh : LocGFF U (P.map h)) {X : Ω → ℝ}
    (hX : Measurable X) : LocGFF U (P.map fun ω => shift (h ω) (X ω)) :=
  locGFF_add (u := fun ω _ => X ω) mh.aemeasurable (fun _ => hX) (Eventually.of_forall fun _ => continuousOn_const) lh

theorem meas_shift {h : Ω → Fld U} (mh : Measurable h) {X : Ω → ℝ} (hX : Measurable X) : Measurable fun ω => shift (h ω) (X ω) := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [shift_eval]
  exact ((measurable_eval φ).comp mh).add (hX.mul_const _)

/-- A random constant does not matter. -/
theorem shift_pos (hW : U4_6_versions_repaired) [IsProbabilityMeasure P] {h : Ω → Fld U} (mh : Measurable h)
    (lh : LocGFF U (P.map h)) {X : Ω → ℝ} (hX : Measurable X) {ε : ℝ} (hp : ∀ᵐ ω ∂P, 0 < low U ε (h ω)) :
    ∀ᵐ ω ∂P, 0 < low U ε (shift (h ω) (X ω)) :=
  weyl_pos hW (f := fun ω _ => X ω) (M := fun ω => -X ω) mh (meas_shift mh hX) lh (loc_shift mh lh hX)
    (Eventually.of_forall fun _ => ⟨continuousOn_const, rfl⟩) (Eventually.of_forall fun ω _ _ => by rw [neg_neg]) hp

theorem exists_mass : ∃ ρ : Test dWin, ∫ z, ρ z = 1 := by
  have H := MoT.S03A10A.isMoll_rb
  have hsub : Metric.closedBall (0 : ℂ) (Real.exp (-1)) ⊆ points dWin := fun z hz => by
    rw [mem_disk]
    exact (mem_closedBall_zero_iff.1 hz).trans_lt (Real.exp_lt_one_iff.2 (by norm_num))
  refine ⟨MoT.S03A1A.mt dWin MoT.S03A10A.rb 1 0, ?_⟩
  simp only [MoT.S03A1A.mt_coe H hsub]
  exact MoT.S03A1A.integral_atScale_one H 0 1

/-- Two free fields on the disk: positivity for one gives positivity for the other. -/
theorem pos_free (hD : D4_6_proxy_repaired) (hW : U4_6_versions_repaired) (hU : IsConnected (points dWin)) {ε : ℝ} (hε : 0 < ε)
    {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {h : Ω → Fld dWin} {h' : Ω' → Fld dWin}
    (mh : Measurable h) (mh' : Measurable h') (fh : IsFree dWin kerD P h) (fh' : IsFree dWin kerD P' h')
    (lh : LocGFF dWin (P.map h)) (lh' : LocGFF dWin (P'.map h')) (hp : ∀ᵐ ω ∂P, 0 < low dWin ε (h ω)) :
    ∀ᵐ ω ∂P', 0 < low dWin ε (h' ω) := by
  have := fh.prob
  have := fh'.prob
  obtain ⟨ρ, hρ⟩ := exists_mass
  have mX : Measurable fun ω => -(h ω ρ) := ((measurable_eval ρ).comp mh).neg
  have mX' : Measurable fun ω => -(h' ω ρ) := ((measurable_eval ρ).comp mh').neg
  have h1 := shift_pos hW mh lh mX hp
  have g1 := (free_pin_smooth .disk ρ hρ fh).map_eq
  have g2 := (free_pin_smooth .disk ρ hρ fh').map_eq
  have h2 := pos_law hD hU hε (meas_shift mh mX) (meas_shift mh' mX') (loc_shift mh lh mX) (g2.trans g1.symm) h1
  have h3 := shift_pos hW (meas_shift mh' mX') (loc_shift mh' lh' mX') (X := fun ω => h' ω ρ) ((measurable_eval ρ).comp mh') h2
  filter_upwards [h3] with ω h4
  have e : shift (shift (h' ω) (-(h' ω ρ))) (h' ω ρ) = h' ω := fext fun φ => by rw [shift_eval, shift_eval]; ring
  rwa [e] at h4

end CriticalFK.P127
