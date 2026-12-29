import CriticalFK.P286Weld

/-! P286, 23: the comparison for one level `s`: upper bound for products of tests, equality of the masses. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open CriticalFK.S41 (NearBelow chainWeight disksLaw chainLaw rate chainBy weldInt Q3_chain rate_disk rate_bead)
open MoT.POIA (nexp nexp_le_one measurable_nexp)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P286

variable {γ : ℝ} {G : Set Curve}

/-- Everything that is used. -/
structure Full (γ : ℝ) (G : Set Curve) : Prop extends Setup (cu γ) γ G where
  law : (disksLaw γ).map (SS γ G) = (wedge γ (chainWeight γ)).prod (wedge γ (chainWeight γ))
  chain : Q3_chain

/-- The welded mean of the tests above `s`. -/
def rho (γ s : ℝ) (h₁ h₂ : Chain (Bead γ) → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ T in Ioi s, ex T * (MM γ .right h₁ s T * MM γ .left h₂ s T)
def A₀ (γ : ℝ) : ℝ≥0∞ := rho γ 0 (fun _ => 1) (fun _ => 1)
abbrev grn (γ : ℝ) (G : Set Curve) : ℝ≥0∞ := green (disksLaw γ) (ell (cu γ) γ) (Up γ G)
abbrev bey (γ : ℝ) (G : Set Curve) (s : ℝ) (h₁ h₂ : Chain (Bead γ) → ℝ≥0∞) : ℝ≥0∞ :=
  beyond (disksLaw γ) (ell (cu γ) γ) (Up γ G) (ENNReal.ofReal s) (tw γ s h₁ h₂)

/-! ## Masses -/

/-- The lengths beyond `s`. -/
def gs (s : ℝ) (y : ℝ≥0∞) : ℝ≥0∞ := if ENNReal.ofReal s < y then nexp y else 0
theorem meas_gs (s : ℝ) : Measurable (gs s) := Measurable.ite measurableSet_Ioi measurable_nexp measurable_const

def phi (γ : ℝ) (g : ℝ≥0∞ → ℝ≥0∞) : ℝ≥0∞ := ∫⁻ T in Ioi 0, g (ENNReal.ofReal T) * ENNReal.ofReal (T ^ (rate γ 2 - 1))
def Ck (γ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (kap γ .right * kap γ .left)

theorem rho_one (Q : Q3_chain) (h : NearBelow γ) {s : ℝ} (hs : 0 ≤ s) : rho γ s (fun _ => 1) (fun _ => 1) = Ck γ * phi γ (gs s) := by
  have h0 : γ ≠ 0 := (near h).1.1.ne'
  have he : rate γ 2 - 1 = (bb γ - 1) + (bb γ - 1) := by
    unfold bb; rw [rate_disk h0, rate_bead h0]; ring
  unfold phi rho Ck
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun T => ?_
  by_cases h1 : s < T
  · have hT : 0 < T := hs.trans_lt h1
    rw [indicator_of_mem (mem_Ioi.2 h1), indicator_of_mem (mem_Ioi.2 hT), MM_one Q h .right s hT, MM_one Q h .left s hT, gs,
      ite_eq_left ((ENNReal.ofReal_lt_ofReal_iff hT).2 h1), he, Real.rpow_add hT]
    have k1 := (kap_pos Q h .right).le
    have k2 := (kap_pos Q h .left).le
    have k3 : 0 ≤ T ^ (bb γ - 1) := Real.rpow_nonneg hT.le _
    rw [← ENNReal.ofReal_mul (mul_nonneg k1 k3), mul_left_comm (ENNReal.ofReal (_ * _)), ← ENNReal.ofReal_mul (mul_nonneg k1 k2)]
    show nexp _ * _ = _
    congr 2; ring
  · rw [indicator_of_notMem (s := Ioi s) h1]
    by_cases hT : 0 < T
    · rw [indicator_of_mem (mem_Ioi.2 hT), gs, ite_eq_right fun h' => h1 ((ENNReal.ofReal_lt_ofReal_iff hT).1 h'), zero_mul, mul_zero]
    · rw [indicator_of_notMem (s := Ioi 0) hT]

variable (H : Full γ G)
include H

theorem Full.green_phi : grn γ G = mass1 (cu γ) γ G * ENNReal.ofReal (rate γ 2) * phi γ (gs 0) := by
  have e : II (cu γ) γ G nexp = II (cu γ) γ G (gs 0) := H.toSetup.II_congr fun y hy _ => by
    unfold gs; rw [ENNReal.ofReal_zero, ite_eq_left hy]
  exact (Setup.green_eq.symm.trans e).trans (H.toSetup.density (meas_gs 0))

theorem Full.grn_mem : 0 < grn γ G ∧ grn γ G ≠ ⊤ := ⟨H.toSetup.walk.green_pos, (H.toSetup.walk.green_lt H.toSetup.pos).ne⟩

theorem Full.phi_mem : 0 < phi γ (gs 0) ∧ phi γ (gs 0) ≠ ⊤ := by
  obtain ⟨h1, h2⟩ := H.grn_mem
  rw [H.green_phi] at h1 h2
  have h3 := h1.ne'
  refine ⟨pos_iff_ne_zero.2 (right_ne_zero_of_mul h3), fun h4 => h2 ?_⟩
  rw [h4, ENNReal.mul_top (left_ne_zero_of_mul h3)]

theorem Full.A_mem : 0 < A₀ γ ∧ A₀ γ ≠ ⊤ := by
  obtain ⟨h1, h2⟩ := H.phi_mem
  unfold A₀
  rw [rho_one H.chain H.near le_rfl]
  exact ⟨ENNReal.mul_pos (ENNReal.ofReal_pos.2 (mul_pos (kap_pos H.chain H.near _) (kap_pos H.chain H.near _))).ne' h1.ne',
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2⟩

/-- **The masses agree.** -/
theorem Full.mass {s : ℝ} (hs : 0 ≤ s) : bey γ G s (fun _ => 1) (fun _ => 1) * A₀ γ = grn γ G * rho γ s (fun _ => 1) (fun _ => 1) := by
  have e : bey γ G s (fun _ => 1) (fun _ => 1) = II (cu γ) γ G (gs s) := by
    show ∫⁻ u in Ioi 0, _ = ∫⁻ u in Ioi 0, _
    refine lintegral_congr fun u => lintegral_congr fun r => ?_
    show (if _ then (1 * 1) * nexp _ else 0) = gs s _
    rw [one_mul, one_mul]; rfl
  rw [e, H.toSetup.density (meas_gs s), H.green_phi, rho_one H.chain H.near hs]
  unfold A₀
  rw [rho_one H.chain H.near le_rfl]
  show _ * phi γ (gs s) * _ = _
  ring

/-! ## The bound -/

theorem Full.bound {s : ℝ} (hs : 0 < s) {h₁ h₂ : Chain (Bead γ) → ℝ≥0∞} (m1 : Measurable h₁) (m2 : Measurable h₂) (b1 : ∀ C, h₁ C ≤ 1)
    (b2 : ∀ C, h₂ C ≤ 1) : bey γ G s h₁ h₂ * A₀ γ ≤ grn γ G * rho γ s h₁ h₂ := by
  have hw := H.toSetup.walk
  have hp := hw.prob
  obtain ⟨hb, hb1⟩ := bb_mem H.near
  have k1 := (kap_pos H.chain H.near .right).le
  have k2 := (kap_pos H.chain H.near .left).le
  have mh : Measurable fun x : DD γ => h₁ x.1 * h₂ x.2 := (m1.comp measurable_fst).mul (m2.comp measurable_snd)
  refine hw.compare (A := An γ) (meas_An γ) (fun n u _ => H.geo.mono fun r hr T hT => hr.read H.geom H.c1 _ _ u hT) (k := kk (cu γ) γ s)
    (meas_kk _ γ s) (fun u _ => H.geo.mono fun r hr h => hr.keep H.geom H.c1 h) (h := fun x => h₁ x.1 * h₂ x.2) mh
    (fun x => mul_le_one' (b1 _) (b2 _)) H.A_mem.2 ?_ ?_
  · have l := lim_near (MM_bd H.chain H.near .right (h₀ := fun _ => 1) measurable_const (fun _ => le_rfl) 0)
      (MM_bd H.chain H.near .left (h₀ := fun _ => 1) measurable_const (fun _ => le_rfl) 0) hb k1 k2
    refine l.trans (le_of_eq (congrArg (fun f => liminf f atTop) (funext fun n => ?_)))
    refine (law_zet H.chain H.near H.meas H.geom H.law (h₁ := fun _ => 1) (h₂ := fun _ => 1) measurable_const measurable_const 0 n).symm.trans ?_
    exact lintegral_congr fun r => (congrArg (· * _) (one_mul (1 : ℝ≥0∞))).trans (one_mul _)
  · have l := lim_far (MM_bd H.chain H.near .right m1 b1 s) (MM_bd H.chain H.near .left m2 b2 s) hb hb1 k1 k2 hs
    exact (tendsto_congr fun n => law_zet H.chain H.near H.meas H.geom H.law m1 m2 s n).2 l

end CriticalFK.P286
