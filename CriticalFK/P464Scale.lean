import CriticalFK.P464Times
import CriticalFK.P464Back
import CriticalFK.P463Chart
import CriticalFK.P466Cov
import MoT.S35J3A

/-! P464, `Q13_grid`, 34: **scale invariance of trunk and loops**; so whether the trunk is at the first contact with a loop when it has the capacity `s`
has a probability which does not depend on `s > 0` (`nb_scale`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open SupercriticalConformalCovariance (IsConformalBijection)
open scoped NNReal ENNReal Classical ComplexConjugate
namespace CriticalFK.P464
open S44
open S04 (DiskAut autMap)
open P466 (dil dil_conf dil_facts)
open P463 (jordan_aut SameL toHalf_conf)

/-- The dilation, seen in the disk. -/
def scA {ρ : ℝ} (hρ : 0 < ρ) : DiskAut := ⟨(((-(ρ - 1) / (ρ + 1) : ℝ) : ℂ), 1), by
  constructor
  · show ‖((-(ρ - 1) / (ρ + 1) : ℝ) : ℂ)‖ < 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_one (by linarith)]; linarith
  · simp⟩

theorem scA_half {ρ : ℝ} (hρ : 0 < ρ) {w : ℂ} (hw : ‖w‖ < 1) : toHalf (autMap (scA hρ) w) = (ρ : ℂ) * toHalf w := by
  have d1 : (1 : ℂ) - w ≠ 0 := sub_ne_zero.2 (P88.ne_one_of hw).symm
  have d2 : (ρ : ℂ) + 1 ≠ 0 := by exact_mod_cast (by linarith : ρ + 1 ≠ 0)
  have d3 := P88.one_sub_ne (scA hρ).2.1 hw.le
  have ea : (scA hρ).1.1 = -((ρ : ℂ) - 1) / (ρ + 1) := by show ((-(ρ - 1) / (ρ + 1) : ℝ) : ℂ) = _; push_cast; ring
  have eu : (scA hρ).1.2 = 1 := rfl
  have es : conj (scA hρ).1.1 = -((ρ : ℂ) - 1) / (ρ + 1) := by rw [ea]; simp
  have hd : autMap (scA hρ) w = ((ρ - 1) + (ρ + 1) * w) / ((ρ + 1) + (ρ - 1) * w) := by
    rw [es] at d3
    rw [P88.autMap_def, eu, es, ea]
    have d4 : ((ρ : ℂ) + 1) + (ρ - 1) * w ≠ 0 := fun h => d3 (by field_simp; linear_combination h)
    field_simp
    ring
  have d4 : ((ρ : ℂ) + 1) + (ρ - 1) * w ≠ 0 := fun h => d3 (by rw [es]; field_simp; linear_combination h)
  have d5 : (1 : ℂ) - autMap (scA hρ) w = 2 * (1 - w) / ((ρ + 1) + (ρ - 1) * w) := by rw [hd]; field_simp; ring
  unfold S44.toHalf
  rw [d5, hd]
  field_simp
  ring

/-- The field of the loops of the dilated field. -/
theorem dil_field {ρ : ℝ} (hρ : 0 < ρ) (h : HField) : pullAdd dWin toHalf (fun _ => 0) (dil ρ h) =
    P212.pull (P212.conf (jordan_aut (scA hρ))) (pullAdd dWin toHalf (fun _ => 0) h) := by
  have m1 := dil_conf hρ
  have m2 := toHalf_conf
  have hA := P212.conf (jordan_aut (scA hρ))
  unfold dil
  rw [P463.pull_eq,
    Lib.N4_6FieldCompose.pullAdd_comp m1.diff m1.inj m1.maps continuousOn_const m2.diff m2.inj m2.maps continuousOn_const,
    Lib.N4_6FieldCompose.pullAdd_comp m2.diff m2.inj m2.maps continuousOn_const hA.1 hA.2.injOn hA.2.mapsTo continuousOn_const]
  simp only [add_zero]
  exact Lib.PullAddCongr.pullAdd_congr (V := dWin) (fun z hz => (scA_half hρ (P88.mem_disk.1 hz)).symm) _ _

/-- **The loops of the dilated field.** -/
theorem dil_loops (h1 : S43.U6_1a) {ρ : ℝ} (hρ : 0 < ρ) : ∀ᵐ h ∂zeroLaw,
    SameL dWin 0 (P212.pushL (autMap (scA hρ)) (loopLayer (dil ρ h))) (loopLayer h) := by
  have hU := P227.disc_admissible
  have hF := (h1.2.1 dWin S10.round_isDirichletDomain 0 _ _ P463.pos_gap P463.pos_gap P463.two_gap).1
  have hG := P212.push_map (jordan_aut (scA hρ)) hU hU hF
  have h := (h1.2.1 dWin S10.round_isDirichletDomain 0 _ _ P463.pos_gap P463.pos_gap P463.two_gap).2 _ hG.2
  have h' := ae_of_ae_map (measurable_id.prodMk hG.1).aemeasurable h
  rw [← P465.loop_law] at h'
  have hm : Measurable (pullAdd (U := hWin) dWin toHalf (fun _ => 0)) :=
    P213.measurable_pullAdd toHalf_conf.diff toHalf_conf.inj toHalf_conf.maps continuousOn_const
  refine (ae_of_ae_map hm.aemeasurable h').mono fun k hk => ?_
  unfold S44.loopLayer
  rw [dil_field hρ k]
  exact ⟨hk.1, fun n hn => (add_zero _).trans (hk.2 n hn)⟩

/-- Each loop of `h` is a dilated loop of the dilated field. -/
theorem dil_filling (h1 : S43.U6_1a) {ρ : ℝ} (hρ : 0 < ρ) : ∀ᵐ h ∂zeroLaw, ∀ n, S10.CellIndex dWin (loopLayer h) n →
    ∃ m, S10.CellIndex dWin (loopLayer (dil ρ h)) m ∧ filling h n = (fun z => (ρ : ℂ) * z) '' filling (dil ρ h) m := by
  have hi := P463.ae_inside h1
  rw [show gffLaw hWin (fun _ => 0) = zeroLaw from rfl, ← (dil_facts hρ).1] at hi
  have hm : Measurable (dil ρ) := P213.measurable_pullAdd (dil_conf hρ).diff (dil_conf hρ).inj (dil_conf hρ).maps continuousOn_const
  filter_upwards [dil_loops h1 hρ, ae_of_ae_map hm.aemeasurable hi] with h hl hv n hn
  have e := P463.cells_eq (jordan_aut (scA hρ)) (P212.inside_of_valid hv) hl
  have : (points (S10.cell dWin (loopLayer h) n), (loopLayer h).label n) ∈
      {q : Set ℂ × ℝ | ∃ n, S10.CellIndex dWin (loopLayer h) n ∧ q = (points (S10.cell dWin (loopLayer h) n), (loopLayer h).label n)} := ⟨n, hn, rfl⟩
  rw [← e] at this
  obtain ⟨m, hm, k⟩ := this
  refine ⟨m, hm, ?_⟩
  have k := congrArg Prod.fst k
  unfold S44.filling
  rw [show points (S10.cell dWin (loopLayer h) n) = _ from k, image_image, image_image]
  refine image_congr fun w hw => scA_half hρ ?_
  have hw' : w ∈ points dWin := P202.cell_le' _ _ _ hw
  exact P88.mem_disk.1 hw'

theorem nb_iff {h : HField} (N : P465.Nice h) (W : Whole w1 (S44.line h)) (s : ℝ≥0) : Nb s h ↔ ∀ n, S10.CellIndex dWin (loopLayer h) n →
    (sW (S44.line h)).η s ∈ ring h n → ∃ r < s, (sW (S44.line h)).η r ∈ ring h n := by
  obtain ⟨m, su, e⟩ := kap_spec N W
  constructor
  · intro H n hn hs
    have hM : Met h n := ⟨hn, kap h s, by rw [e]; exact hs⟩
    obtain ⟨r, hr⟩ := su (contact h n)
    refine ⟨r, m.lt_iff_lt.1 ?_, by rw [← e, hr]; exact N.contact_mem hM⟩
    rw [hr]
    exact lt_of_le_of_ne (csInf_le (s := {u | trunkAt h u ∈ ring h n}) (OrderBot.bddBelow _) (show trunkAt h (kap h s) ∈ ring h n by rw [e]; exact hs)) (H n hM)
  · intro H n hn k
    have h1 := N.contact_mem hn
    rw [k, e] at h1
    obtain ⟨r, hr, h2⟩ := H n hn.1 h1
    have h3 : contact h n ≤ kap h r := csInf_le (s := {u | trunkAt h u ∈ ring h n}) (OrderBot.bddBelow _) (show trunkAt h (kap h r) ∈ ring h n by rw [e]; exact h2)
    rw [k] at h3
    exact absurd (m hr) (not_lt.2 h3)

/-- **The scaling of the event.** -/
theorem nb_scale (h1 : S43.U6_1a) (h2 : Q13_trunk) (h3 : Q13_loops) {ρ s : ℝ≥0} (hρ : 0 < ρ) (H : ∀ᵐ h ∂zeroLaw, Nb (ρ⁻¹ ^ 2 * s) h) :
    ∀ᵐ h ∂zeroLaw, Nb s h := by
  have hρ' : (0 : ℝ) < ρ := hρ
  have hm : Measurable (dil ρ) := P213.measurable_pullAdd (dil_conf hρ').diff (dil_conf hρ').inj (dil_conf hρ').maps continuousOn_const
  have move : ∀ {P : HField → Prop}, (∀ᵐ h ∂zeroLaw, P h) → ∀ᵐ h ∂zeroLaw, P (dil ρ h) := fun {P} h => by
    rw [← (dil_facts hρ').1] at h; exact ae_of_ae_map hm.aemeasurable h
  have hN := P465.ae_nice h2 h3
  have hW := ae_whole_line h2
  filter_upwards [hN, hW, move hN, move hW, move H, (dil_facts hρ').2, dil_filling h1 hρ'] with h N W N' W' H' e hf
  rw [nb_iff N W]
  rw [nb_iff N' W'] at H'
  intro n hn hs
  obtain ⟨m, hm, k⟩ := hf n hn
  have hρ0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ'.ne'
  have hring : ring h n = (fun z => (ρ : ℂ) * z) '' ring (dil ρ h) m := by
    unfold ring; rw [k]
    exact ((Homeomorph.mulLeft₀ (ρ : ℂ) hρ0).image_frontier _).symm
  have hsc := (MoT.S35J3.scaled (s := ρ⁻¹) (inv_pos.2 hρ) W.drives (b := sW (S44.line (dil ρ h))) (by
    have := W'.drives
    rwa [show S44.line (dil ρ h) = (S44.line h).map (dilation ((ρ⁻¹ : ℝ≥0) : ℝ)) by rw [e]; push_cast; rfl] at this ⊢)).1.eta
  have hmem : ∀ t : ℝ≥0, (sW (S44.line h)).η t ∈ ring h n ↔ (sW (S44.line (dil ρ h))).η (ρ⁻¹ ^ 2 * t) ∈ ring (dil ρ h) m := fun t => by
    rw [hsc, hring]
    constructor
    · rintro ⟨z, hz, e⟩
      rw [← e]; push_cast; rwa [inv_mul_cancel_left₀ hρ0]
    · intro hz
      exact ⟨_, hz, by push_cast; show (ρ : ℂ) * ((ρ : ℂ)⁻¹ * _) = _; rw [mul_inv_cancel_left₀ hρ0]⟩
  obtain ⟨r, hr, hr'⟩ := H' m hm ((hmem s).1 hs)
  have hp : (0 : ℝ≥0) < ρ⁻¹ ^ 2 := by positivity
  refine ⟨ρ ^ 2 * r, ?_, (hmem _).2 ?_⟩
  · have := mul_lt_mul_of_pos_left hr (show (0 : ℝ≥0) < ρ ^ 2 by positivity)
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hρ.ne', one_pow, one_mul] at this
  · rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ.ne', one_pow, one_mul]

end CriticalFK.P464
