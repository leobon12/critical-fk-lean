import CriticalFK.P155Change
import CriticalFK.P155Koebe
import CriticalFK.P155Noise
import CriticalFK.P127Cell
import CriticalFK.P189Borel
import MoT.S03S2G
import MoT.S16C6B
import MoT.S34J1B

/-! P155, part 17a: the parts of the master theorem: rational data for the balls, independence, the radial part, the swap. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S03S2
open scoped NNReal ENNReal Real unitInterval
namespace CriticalFK.P155
open CriticalFK.S04 CriticalFK.S05 CriticalFK.S06 CriticalFK.P126

/-- `F` and the event `N` do not change under a swap inside a compact part of the image. -/
def Inert {E : Type} (F : S05.D × E → ℂ → ℂ) (N A : Set (S05.D × E)) : Prop :=
  ∀ (K : Set ℂ) (ds ds' : DiskState) (x : ℂ) (e : E), IsCompact K → SwapS K ds ds' → ((ds, x), e) ∈ A → ((ds, x), e) ∈ N →
    K ⊆ F ((ds, x), e) '' points dWin → ((ds', x), e) ∈ N ∧ EqOn (F ((ds', x), e)) (F ((ds, x), e)) (points dWin)

/-- The complement of a closed ball in the strip. -/
def outW (c : ℂ) (ρ : ℝ) : Window := ⟨points quantumStrip \ Metric.closedBall c ρ, quantumStrip.isOpen.sdiff Metric.isClosed_closedBall⟩

theorem off_of_rest {c : ℂ} {ρ : ℝ} {h h' : StripField} (H : restrictField (outW c ρ) h = restrictField (outW c ρ) h') :
    Off (Metric.closedBall c ρ) h h' := fun φ hφ => by
  have hs : tsupport φ ⊆ points (outW c ρ) := fun z hz => ⟨φ.tsupport_subset hz, Set.disjoint_left.1 hφ hz⟩
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Test (outW c ρ), ∀ z, ψ z = φ z := ⟨⟨φ, φ.contDiff, φ.hasCompactSupport, hs⟩, fun _ => rfl⟩
  have h1 : φ = asTest quantumStrip ψ := S06O2.test_ext fun z => by rw [S03F1.asTest_apply sdiff_subset, hψ]
  have h2 : h (asTest quantumStrip ψ) = h' (asTest quantumStrip ψ) := by
    rw [← Lib.N2_3R.restrictField_apply (V := outW c ρ) sdiff_subset h ψ, ← Lib.N2_3R.restrictField_apply (V := outW c ρ) sdiff_subset h' ψ, H]
  rw [h1]; exact h2

variable {E : Type} [MeasurableSpace E]

theorem mp_swap_right {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {μ : Measure A} {ν : Measure B} {τ : Measure C}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure τ] :
    MeasurePreserving (fun p : (A × B) × C => ((p.1.1, p.2), p.1.2)) ((μ.prod ν).prod τ) ((μ.prod τ).prod ν) :=
  ((measurePreserving_prodAssoc μ τ ν).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp (measurePreserving_prodAssoc μ ν τ))

/-- **Rational data**: countably many balls in the strip and points of the disk which serve all conformal maps. -/
theorem rational_data : ∃ (c : ℕ → ℂ) (ρ : ℕ → ℝ) (q : ℕ → ℂ), (∀ k, 0 < ρ k) ∧ (∀ k, Metric.closedBall (c k) (ρ k) ⊆ points quantumStrip) ∧
    (∀ k, q k ∈ points dWin) ∧
    (∀ k (G : ℂ → ℂ), Conf G dWin quantumStrip → dist (c k) (G (q k)) + ρ k < (1 - ‖q k‖) * ‖deriv G (q k)‖ / 4 →
      Metric.closedBall (c k) (ρ k) ⊆ G '' points dWin) ∧
    ∀ z ∈ points dWin, ∃ r > 0, Metric.closedBall z r ⊆ points dWin ∧ ∀ G : ℂ → ℂ, Conf G dWin quantumStrip →
      ∃ k, dist (c k) (G (q k)) + ρ k < (1 - ‖q k‖) * ‖deriv G (q k)‖ / 4 ∧ MapsTo G (Metric.ball z r) (Metric.ball (c k) (ρ k / 2)) := by
  let Jx := {t : ℕ × ℕ × ℚ // 0 < (t.2.2 : ℝ) ∧ Metric.closedBall (den t.1) t.2.2 ⊆ points quantumStrip ∧ den t.2.1 ∈ points dWin}
  have h0D : (0 : ℂ) ∈ points dWin := by rw [P104.ptsD]; exact Metric.mem_ball_self one_pos
  obtain ⟨t₀, ht₀, ht₀', hk⟩ := small_const
  have hgap : ∀ {q : ℂ}, q ∈ points dWin → 0 < 1 - ‖q‖ ∧ Metric.ball q (1 - ‖q‖) ⊆ points dWin := fun {q} hq => by
    rw [P104.ptsD, mem_ball_zero_iff] at hq
    refine ⟨by linarith, fun z hz => ?_⟩
    rw [P104.ptsD, mem_ball_zero_iff]
    have := norm_le_norm_add_norm_sub' z q
    linarith [mem_ball_iff_norm.1 hz]
  have hdense : ∀ z ∈ points dWin, ∀ r > 0, ∃ j, den j ∈ points dWin ∧ dist (den j) z < r := fun z hz r hr => by
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open (dWin.isOpen.inter Metric.isOpen_ball) ⟨z, hz, Metric.mem_ball_self hr⟩
    exact ⟨n, hn.1, hn.2⟩
  have hpick : ∀ (G : ℂ → ℂ), Conf G dWin quantumStrip → ∀ j, den j ∈ points dWin → ∃ t : Jx, t.1.2.1 = j ∧
      dist (den t.1.1) (G (den j)) + t.1.2.2 < (1 - ‖den j‖) * ‖deriv G (den j)‖ / 4 ∧
      MapsTo G (Metric.ball (den j) (t₀ * (1 - ‖den j‖))) (Metric.ball (den t.1.1) ((t.1.2.2 : ℝ) / 2)) := fun G hG j hj => by
    obtain ⟨g1, g2⟩ := hgap hj
    obtain ⟨i, l, a1, a2, a3⟩ := pick hk hG g1 g2
    exact ⟨⟨(i, j, l), a1, (ball_in_image hG g1 g2 a2).trans (image_subset_iff.2 hG.maps), hj⟩, rfl, a2, a3⟩
  have neJ : Nonempty Jx := by
    obtain ⟨j, hj, -⟩ := hdense 0 h0D 1 one_pos
    obtain ⟨t, -⟩ := hpick toS conf_toS j hj
    exact ⟨t⟩
  obtain ⟨en, hen⟩ := exists_surjective_nat Jx
  refine ⟨fun k => den (en k).1.1, fun k => ((en k).1.2.2 : ℝ), fun k => den (en k).1.2.1, fun k => (en k).2.1, fun k => (en k).2.2.1,
    fun k => (en k).2.2.2, fun k G hG h => ball_in_image hG (hgap (en k).2.2.2).1 (hgap (en k).2.2.2).2 h, fun z hz => ?_⟩
  obtain ⟨g1, g2⟩ := hgap hz
  have hr0 : 0 < t₀ * (1 - ‖z‖) / 4 := by positivity
  obtain ⟨j, hj, hjz⟩ := hdense z hz _ hr0
  have hjn : ‖den j‖ ≤ ‖z‖ + t₀ * (1 - ‖z‖) / 4 := by
    have := norm_le_norm_add_norm_sub' (den j) z
    rw [dist_eq_norm] at hjz; linarith
  have hsm : t₀ * (1 - ‖z‖) / 4 ≤ (1 - ‖z‖) / 8 := by nlinarith
  refine ⟨t₀ * (1 - ‖z‖) / 4, hr0, (Metric.closedBall_subset_ball (by linarith)).trans g2, fun G hG => ?_⟩
  have hsub : Metric.ball z (t₀ * (1 - ‖z‖) / 4) ⊆ Metric.ball (den j) (t₀ * (1 - ‖den j‖)) := fun w hw => by
    rw [Metric.mem_ball] at hw ⊢
    rw [dist_comm] at hjz
    have h1 := dist_triangle w z (den j)
    have h2 : (1 - ‖z‖) / 2 ≤ 1 - ‖den j‖ := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 ht₀.le
    linarith
  obtain ⟨t, ht1, ht2, ht3⟩ := hpick G hG j hj
  obtain ⟨k, rfl⟩ := hen t
  have eq1 : den (en k).1.2.1 = den j := by rw [ht1]
  refine ⟨k, ?_, fun w hw => ht3 (hsub hw)⟩
  show dist (den (en k).1.1) (G (den (en k).1.2.1)) + _ < (1 - ‖den (en k).1.2.1‖) * ‖deriv G (den (en k).1.2.1)‖ / 4
  rw [eq1]; exact ht2

/-- The radial part and the shift are continuous functions. -/
theorem radial_part (s : ℝ) {ω : StripNoise} (hg : MoT.S03S2.Good ω.1) {W : Window} (hW : W ≤ quantumStrip) : ∃ v : ℂ → ℝ, ContinuousOn v (points W) ∧
    restrictField W (S04.diskField 2 s ω) = restrictField W (latS ω.2) + regular _ v := by
  set a := perimeterShift 2 (s / boundaryScale 2) (shapePerimeter 2 ω)
  have hc : Continuous fun z : ℂ => hat 2 (S04.drift 2) ω.1 z.re + a := ((MoT.S03S2.cont_hat hg _ _).comp Complex.continuous_re).add continuous_const
  refine ⟨fun z => hat 2 (S04.drift 2) ω.1 z.re + a, hc.continuousOn, ?_⟩
  have h0 : Continuous fun z : ℂ => hat 2 (S04.drift 2) ω.1 z.re := (MoT.S03S2.cont_hat hg _ _).comp Complex.continuous_re
  have e : S04.diskField 2 s ω = latS ω.2 + regular quantumStrip (fun z => hat 2 (S04.drift 2) ω.1 z.re + a) := by
    show shift (latS ω.2 + regular quantumStrip _) a = _
    rw [show ∀ h : StripField, shift h a = h + regular quantumStrip (fun _ => a) from fun _ => rfl, add_assoc,
      ← reg_add (loc_cont h0.continuousOn) (loc_cont continuousOn_const)]
  rw [e, rest_add hW, rest_reg hW (loc_cont hc.continuousOn)]

section prob
variable {η : Measure E} [IsProbabilityMeasure η]

theorem mp_lat : MeasurePreserving (fun o : (StripNoise × I) × E => ((o.1.1.1, (o.1.2, o.2)), o.1.1.2)) ((stripNoiseLaw.prod (volume : Measure I)).prod η)
    ((twoSided.prod ((volume : Measure I).prod η)).prod (gaussField hWin latH)) :=
  (mp_swap_right (μ := twoSided) (ν := gaussField hWin latH) (τ := (volume : Measure I).prod η)).comp
    (measurePreserving_prodAssoc stripNoiseLaw (volume : Measure I) η)

theorem lat_ae {p : HField → Prop} (hp : ∀ᵐ Y ∂gaussField hWin latH, p Y) : ∀ᵐ o ∂(stripNoiseLaw.prod (volume : Measure I)).prod η, p o.1.1.2 := by
  have h1 : ∀ᵐ y ∂(twoSided.prod ((volume : Measure I).prod η)).prod (gaussField hWin latH), p y.2 := Measure.quasiMeasurePreserving_snd.ae hp
  exact mp_lat.quasiMeasurePreserving.ae h1

theorem good_ae' : ∀ᵐ o ∂(stripNoiseLaw.prod (volume : Measure I)).prod η, MoT.S03S2.Good o.1.1.1 := by
  have h1 : ∀ᵐ y ∂(twoSided.prod ((volume : Measure I).prod η)).prod (gaussField hWin latH), MoT.S03S2.Good y.1.1 :=
    Measure.quasiMeasurePreserving_fst.ae (Measure.quasiMeasurePreserving_fst.ae MoT.S03S2.good_ae)
  exact mp_lat.quasiMeasurePreserving.ae h1

theorem lat_map {T : Type} [MeasurableSpace T] {ζ : HField → T} (mζ : Measurable ζ) :
    ((stripNoiseLaw.prod (volume : Measure I)).prod η).map (fun o => ζ o.1.1.2) = (gaussField hWin latH).map ζ := by
  have e : (fun o : (StripNoise × I) × E => ζ o.1.1.2) = (fun p : (TwoSided × (I × E)) × HField => ζ p.2) ∘ fun o : (StripNoise × I) × E => ((o.1.1.1, (o.1.2, o.2)), o.1.1.2) := rfl
  have e' : (fun p : (TwoSided × (I × E)) × HField => ζ p.2) = ζ ∘ Prod.snd := rfl
  have m2 : Measurable fun p : (TwoSided × (I × E)) × HField => ζ p.2 := mζ.comp measurable_snd
  have mp := mp_lat (η := η)
  rw [e, ← Measure.map_map m2 mp.measurable, mp.map_eq, e', ← Measure.map_map mζ measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul]

theorem lat_ind {T T' : Type} [MeasurableSpace T] [MeasurableSpace T'] {ζ : HField → T} (mζ : Measurable ζ) {R : HField → T'} (mR : Measurable R)
    (h : IndepFun R ζ (gaussField hWin latH)) :
    IndepFun (fun o : (StripNoise × I) × E => ((o.1.1.1, (o.1.2, o.2)), R o.1.1.2)) (fun o => ζ o.1.1.2) ((stripNoiseLaw.prod (volume : Measure I)).prod η) := by
  have h2 := ind_prod (μ := twoSided.prod ((volume : Measure I).prod η)) mR mζ h
  have m1 : Measurable fun p : (TwoSided × (I × E)) × HField => (p.1, R p.2) := measurable_fst.prodMk (mR.comp measurable_snd)
  have m2 : Measurable fun p : (TwoSided × (I × E)) × HField => ζ p.2 := mζ.comp measurable_snd
  have h3 := (indepFun_iff_map_prod_eq_prod_map_map m1.aemeasurable m2.aemeasurable).1 h2
  have mp := mp_lat (η := η)
  rw [← mp.map_eq, Measure.map_map (m1.prodMk m2) mp.measurable, Measure.map_map m1 mp.measurable, Measure.map_map m2 mp.measurable] at h3
  exact (indepFun_iff_map_prod_eq_prod_map_map (m1.comp mp.measurable).aemeasurable (m2.comp mp.measurable).aemeasurable).2 h3
end prob

/-- The rooted disk of a sample, with the independent datum. -/
def rooted (s : ℝ) (lab : FiniteMeasure ℂ → I → ℂ) (o : (StripNoise × I) × E) : S05.D × E := ((stOf s o.1.1, lab (stOf s o.1.1).2.2 o.1.2), o.2)

/-- What is seen outside of a ball. -/
def seen (c : ℂ) (ρ : ℝ) (o : (StripNoise × I) × E) : (TwoSided × (I × E)) × Fld (outW c ρ) := ((o.1.1.1, (o.1.2, o.2)), restrictField (outW c ρ) (latS o.1.1.2))

omit [MeasurableSpace E] in
/-- **The swap for the samples.** -/
theorem seen_swap {F : S05.D × E → ℂ → ℂ} {N A : Set (S05.D × E)} (hF : ∀ w ∈ N, Conf (F w) dWin dWin) (hI : Inert F N A) {s : ℝ}
    {lab : FiniteMeasure ℂ → I → ℂ} {c : ℂ} {ρ : ℝ} (hcb : Metric.closedBall c ρ ⊆ points quantumStrip) {o o' : (StripNoise × I) × E}
    (h : seen c ρ o = seen c ρ o') (h1 : rooted s lab o ∈ A) (h2 : rooted s lab o ∈ N)
    (h3 : Metric.closedBall c ρ ⊆ (toS ∘ F (rooted s lab o)) '' points dWin) :
    rooted s lab o' ∈ N ∧ EqOn (F (rooted s lab o')) (F (rooted s lab o)) (points dWin) := by
  have e1 := congrArg (fun p => p.1.1) h
  have e2 := congrArg (fun p => p.1.2) h
  have e3 := congrArg (fun p => p.2) h
  have S := swap_noise (isCompact_closedBall _ _) hcb (s := s) e1 (off_of_rest e3)
  have hKc : IsCompact (compactify '' Metric.closedBall c ρ) :=
    (isCompact_closedBall _ _).image_of_continuousOn (P104.conf_comp.diff.continuousOn.mono hcb)
  have hm' : rooted s lab o' = ((stOf s o'.1.1, lab (stOf s o.1.1).2.2 o.1.2), o.2) := by
    show ((stOf s o'.1.1, lab (stOf s o'.1.1).2.2 o'.1.2), o'.2) = _
    rw [S.bdy, ← (Prod.mk.inj e2).1, ← (Prod.mk.inj e2).2]
  rw [hm']
  refine hI _ _ _ _ _ hKc S h1 h2 ?_
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨z, hz, rfl⟩ := h3 hw
  exact ⟨z, hz, (P104.comp_log ((hF _ h2).maps hz)).symm⟩

end CriticalFK.P155
