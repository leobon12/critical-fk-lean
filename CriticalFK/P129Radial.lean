import CriticalFK.P129Below
import CriticalFK.P129StripMass
import CriticalFK.P129Chain
import CriticalFK.P130Length
import CriticalFK.P130State
import CriticalFK.P90StripLaw
import CriticalFK.P90Units
import CriticalFK.S04Statements4
import CriticalFK.S06RepairP129

/-! P129. The ratio of a slab of the disk field: the radius and the perimeter are restored. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology LQGMetric IGBlueprint MoT MoT.Anc
open scoped ENNReal NNReal Classical
namespace CriticalFK.P129
open CriticalFK.S06 CriticalFK.S04

/-! ### Positivity and finiteness of the perimeter -/

/-- At two the perimeter and the unit are positive and finite. -/
theorem critical_facts (h : L4_4_limit) : 0 < boundaryScale 2 ∧
    ∀ᵐ ω ∂stripNoiseLaw, shapePerimeter 2 ω ≠ 0 ∧ shapePerimeter 2 ω ≠ ⊤ := by
  have h3 : ∀ᵐ d ∂(shapeLaw 2).map (fun ω => diskState 2 (S04.diskField 2 1 ω)), CircleLength d.2.2 1 :=
    (h 1 one_pos).2.1.mono fun d hd => hd.1
  have e2 : shapeLaw 2 = stripNoiseLaw := by unfold shapeLaw; exact ite_eq_left rfl
  rw [e2] at h3
  have hm : Measurable fun ω => diskState 2 (S04.diskField 2 1 ω) :=
    (P130.measurable_state 2).comp (P130.measurable_disk 2 (s := fun _ => 1) measurable_const)
  have key : ∀ᵐ ω ∂stripNoiseLaw, 0 < boundaryScale 2 ∧ shapePerimeter 2 ω ≠ 0 ∧ shapePerimeter 2 ω ≠ ⊤ := by
    filter_upwards [ae_of_ae_map hm.aemeasurable h3] with ω hω
    have hG := P130.good_of_circle one_pos hω
    have h1 := hG.2 false 0 1 one_pos
    have h2 : 0 < stripLength 2 (S04.diskField 2 1 ω) univ := h1.trans_le (measure_mono (subset_univ _))
    have h4 := hG.1
    unfold stripLength S04.diskField at h2 h4
    rw [Measure.smul_apply, smul_eq_mul, P130.initial_shift, Measure.smul_apply, smul_eq_mul] at h2 h4
    have hb : 0 < boundaryScale 2 := by
      by_contra hc
      rw [ENNReal.ofReal_of_nonpos (not_lt.1 hc), zero_mul] at h2
      exact lt_irrefl _ h2
    refine ⟨hb, fun h0 => ?_, fun h0 => ?_⟩
    · have : stripLengthInitial 2 (stripShape 2 ω) univ = 0 := h0
      rw [this, mul_zero, mul_zero] at h2; exact lt_irrefl _ h2
    · have : stripLengthInitial 2 (stripShape 2 ω) univ = ⊤ := h0
      rw [this, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne',
        ENNReal.mul_top (ENNReal.ofReal_pos.2 hb).ne'] at h4
      exact lt_irrefl _ h4
  exact ⟨key.exists.choose_spec.1, key.mono fun _ h => h.2⟩

theorem perimeter_facts (h : L4_4_limit) {γ : ℝ} (hγ : γ ∈ Ioc (Real.sqrt (8 / 3)) 2) : 0 < boundaryScale γ ∧
    ∀ᵐ ω ∂stripNoiseLaw, shapePerimeter γ ω ≠ 0 ∧ shapePerimeter γ ω ≠ ⊤ := by
  by_cases h2 : γ = 2
  · subst h2; exact critical_facts h
  · have hs : Subcritical γ := ⟨hγ.1, lt_of_le_of_ne hγ.2 h2⟩
    have e1 : boundaryScale γ = boundaryScaleBelow γ := ite_eq_right h2
    have e2 : shapePerimeter γ = initialPerimeter γ := by
      funext ω; rw [shapePerimeter, stripLengthInitial, ite_eq_right h2]; rfl
    refine ⟨by rw [e1]; exact (P90.U4_1_units_of γ hs).2.1.1, ?_⟩
    rw [e2]
    exact (P90.U4_1_strip_law_of γ hs).2.2.1.mono fun ω h => ⟨h.1.ne', h.2.ne⟩

/-! ### The numbers -/

theorem number_eq {γ θ s b v R o : ℝ} (hγ : 0 < γ) (hs : 0 < s) (hb : 0 < b) (hv : 0 < v) :
    Real.exp (xi0 * (-R + 2 / γ * Real.log (s / b / v) + o)) *
      (b * Real.exp (γ / 2 * (-R + 2 / γ * Real.log (s / b / v) - o))) ^ (-alpha γ θ) =
    s ^ (S06.beta γ - alpha γ θ) * b ^ (-S06.beta γ) * v ^ (-(1 - θ) * S06.beta γ) *
      Real.exp (-deficit θ * R + (1 + θ) * xi0 * o) := by
  have hbv : 0 < s / b / v := by positivity
  rw [Real.mul_rpow hb.le (Real.exp_pos _).le, ← Real.exp_mul, Real.rpow_def_of_pos hs, Real.rpow_def_of_pos hb,
    Real.rpow_def_of_pos hb, Real.rpow_def_of_pos hv, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [Real.log_div (by positivity) hv.ne', Real.log_div hs.ne' hb.ne']
  unfold alpha S06.beta deficit
  field_simp
  ring

/-! ### One slab -/

/-- The marked masses in the coordinates of a slab. -/
theorem slab_mass (m : Measure ℂ) (k : ℤ) (u r : Bool) {A : Set ℝ} (hA : MeasurableSet A) :
    ((m.restrict {z : ℂ | z.im = if u then Real.pi else 0}).map (fun z : ℂ => (if r then z.re - (k : ℝ) else (k : ℝ) - z.re : ℝ))) A =
      m {z : ℂ | z.im = (if u then Real.pi else 0) ∧ (if r then z.re - (k : ℝ) else (k : ℝ) - z.re : ℝ) ∈ A} := by
  have hm : Measurable (fun z : ℂ => (if r then z.re - (k : ℝ) else (k : ℝ) - z.re : ℝ)) := by
    cases r <;> simp <;> fun_prop
  rw [Measure.map_apply hm hA, Measure.restrict_apply (hm hA)]
  congr 1
  ext z
  simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
  exact and_comm

theorem slab_meas (k : ℤ) (u r : Bool) {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet {z : ℂ | z.im = (if u then Real.pi else 0) ∧ (if r then z.re - (k : ℝ) else (k : ℝ) - z.re : ℝ) ∈ A} := by
  have hm : Measurable (fun z : ℂ => (if r then z.re - (k : ℝ) else (k : ℝ) - z.re : ℝ)) := by
    cases r <;> simp <;> fun_prop
  exact (measurableSet_eq_fun Complex.measurable_im measurable_const).inter (hm hA)

/-- **U4.10-radial** (p. 51). -/
theorem U4_10_radial_of (h : CriticalFK.S04.L4_4_limit) : CriticalFK.S06.U4_10_radial := by
  intro θ hθ
  have hg := gamma0_spec
  have h83 : Real.sqrt (8 / 3) < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  refine ⟨max ((gamma0 + 2) / 2) (Real.sqrt (8 / 3)), ⟨lt_max_of_lt_left (by linarith [hg.2.1]),
    max_lt (by linarith [hg.2.1]) h83⟩, fun γ hγ1 s hs hs0 => ?_⟩
  have hγ : γ ∈ Ioc ((gamma0 + 2) / 2) 2 := ⟨(le_max_left _ _).trans_lt hγ1.1, hγ1.2⟩
  have hγ0 : 0 < γ := by linarith [hγ.1, hg.1]
  have hγ' : γ ∈ Ioc 0 2 := ⟨hγ0, hγ.2⟩
  obtain ⟨hb, hV⟩ := perimeter_facts h ⟨(le_max_right _ _).trans_lt hγ1.1, hγ.2⟩
  have hα : 0 ≤ alpha γ θ := by
    unfold alpha S06.beta
    have := hg.2.2.1; have := hθ.1; positivity
  have hB := below_version (P := stripNoiseLaw) strip_connected (f := P130.rad γ s) P130.measurable_lat
    (P130.measurable_disk γ hs) P130.loc_lat (P130.loc_disk γ hs)
    ((P130.disk_eq γ s).and (P130.rad_cont γ s) |>.mono fun ω h => ⟨h.2.continuousOn, h.1⟩) (upperWeight_cont γ)
  filter_upwards [hV, hB, strip_ge hγ', P130.disk_eq γ s, P130.hat_cont (drift γ)] with ω hV hB hM he hc k
  set c := P130.cst γ s ω with hcd
  set R := radialDeficit (drift γ) ω.1 k with hR
  set o := radialOscillation (drift γ) 4 ω.1 k with ho
  have hX : Continuous fun t => hat 2 (drift γ) ω.1 t + c := hc.add continuous_const
  have hosc : ∀ t : ℝ, |t - k| ≤ 4 → |radialDeficit (drift γ) ω.1 t - R| ≤ o := by
    intro t ht
    have ht := abs_le.1 ht
    refine le_csSup ?_ ⟨t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩
    refine (isCompact_Icc.image_of_continuousOn (f := fun t => |radialDeficit (drift γ) ω.1 t - R|) ?_).bddAbove
    unfold radialDeficit
    exact ((hc.neg.sub continuous_const).abs).continuousOn
  have ho0 : 0 ≤ o := (abs_nonneg _).trans (hosc k (by simp))
  have hup : ∀ t : ℝ, |t - k| ≤ 4 → hat 2 (drift γ) ω.1 t + c ≤ -R + c + o := fun t ht => by
    have := (abs_le.1 (hosc t ht)).1
    simp only [radialDeficit] at this ⊢
    linarith
  have hlo : ∀ t : ℝ, |t - k| ≤ 4 → -R + c - o ≤ hat 2 (drift γ) ω.1 t + c := fun t ht => by
    have := (abs_le.1 (hosc t ht)).2
    simp only [radialDeficit] at this ⊢
    linarith
  -- the factors
  set M : ℝ≥0∞ := ENNReal.ofReal (Real.exp (xi0 * (-R + c + o))) with hMd
  set K : ℝ := boundaryScale γ * Real.exp (γ / 2 * (-R + c - o)) with hK
  have hK0 : 0 < K := by positivity
  set N : ℝ≥0∞ := (ENNReal.ofReal K)⁻¹ with hN
  have hKne : ENNReal.ofReal K ≠ 0 := (ENNReal.ofReal_pos.2 hK0).ne'
  have hN0 : N ≠ 0 := ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top
  have hNt : N ≠ ⊤ := ENNReal.inv_ne_top.2 hKne
  have hslab : ∀ u r : Bool,
      slabMajorant γ θ (fun x y => weightedDistance (points quantumStrip)
        (localProxy quantumStrip (S04.diskField γ (s ω) ω)) (upperWeight γ) (orient k u r x) (orient k u r y))
        (((stripLength γ (S04.diskField γ (s ω) ω)).restrict {z | z.im = if u then Real.pi else 0}).map
          (fun z : ℂ => (if r then z.re - (k : ℝ) else (k : ℝ) - z.re : ℝ))) ≤
      M * N ^ alpha γ θ * slabMajorant γ θ (lateralProxy γ ω.2 k u r) (lateralBoundary γ ω.2 k u r) := by
    intro u r
    have hW : Below ((orient k u r) '' coarseBox) M _ _ := hB (orient k u r '' coarseBox) M
      (by rintro _ ⟨z, hz, rfl⟩; exact P130.orient_strip.2 (P130.coarseBox_strip hz)) (by
        rintro _ ⟨z, hz, rfl⟩
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hup _ ?_) hg.2.2.1.le))
        rw [P130.orient_re, abs_le]
        have h1 := hz.1; have h2 := hz.2.1
        cases r <;> simp <;> constructor <;> linarith)
    have hW' := hW.comp (P130.orient_isometry k u r).continuous (V := coarseBox) fun z hz => mem_image_of_mem _ hz
    refine slabIn_le hα hW' (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top reads_coarseBox
      hN0 hNt fun a b ha _ hb2 => ?_
    unfold lateralBoundary
    rw [slab_mass _ _ _ _ measurableSet_Ioo, slab_mass _ _ _ _ measurableSet_Ioo]
    have h1 := hM _ hX (-R + c - o) _ (slab_meas k u r (A := Ioo a b) measurableSet_Ioo) (by
      rintro z ⟨-, hz⟩
      refine hlo _ (abs_le.2 ?_)
      cases r <;> simp at hz <;> constructor <;> linarith [hz.1, hz.2])
    have he' : S04.diskField γ (s ω) ω = P130.lat ω + regular quantumStrip fun z => hat 2 (drift γ) ω.1 z.re + c := he
    rw [stripLength, he', Measure.smul_apply, smul_eq_mul]
    calc _ = N * (ENNReal.ofReal K * stripLengthInitial γ (P130.lat ω)
          {z : ℂ | z.im = (if u then Real.pi else 0) ∧ (if r then z.re - (k : ℝ) else (k : ℝ) - z.re : ℝ) ∈ Ioo a b}) := by
          rw [← mul_assoc, hN, ENNReal.inv_mul_cancel hKne ENNReal.ofReal_ne_top, one_mul]; rfl
      _ ≤ _ := by
          rw [hK, ENNReal.ofReal_mul hb.le, mul_assoc]
          exact mul_le_mul_right (mul_le_mul_right h1 _) _
  have hsum : diskSlabRatio γ θ (s ω) ω k ≤ M * N ^ alpha γ θ * lateralCoefficient γ θ ω.2 k := by
    unfold diskSlabRatio lateralCoefficient
    simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun r _ => hslab u r
  refine hsum.trans ?_
  -- the numbers
  set v := (shapePerimeter γ ω).toReal with hv
  have hv0 : 0 < v := ENNReal.toReal_pos hV.1 hV.2
  have eV : shapePerimeter γ ω = ENNReal.ofReal v := (ENNReal.ofReal_toReal hV.2).symm
  have ec : c = 2 / γ * Real.log (s ω / boundaryScale γ / v) := rfl
  have e1 : M * N ^ alpha γ θ = ENNReal.ofReal (s ω ^ (S06.beta γ - alpha γ θ) * boundaryScale γ ^ (-S06.beta γ)) *
      shapePerimeter γ ω ^ (-(1 - θ) * S06.beta γ) * ENNReal.ofReal (Real.exp (-deficit θ * R + (1 + θ) * xi0 * o)) := by
    rw [hN, ← ENNReal.rpow_neg_one, ← ENNReal.rpow_mul, neg_one_mul, ENNReal.ofReal_rpow_of_pos hK0, hMd,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, eV, ENNReal.ofReal_rpow_of_pos hv0,
      ← ENNReal.ofReal_mul (by have := hs0 ω; positivity), ← ENNReal.ofReal_mul (by have := hs0 ω; positivity),
      hK, ec, number_eq hγ0 (hs0 ω) hb hv0]
  have hξ : (1 + θ) * xi0 ≤ 10 := by
    have h2 : (2 : ℝ) ≤ Q0 := by
      have h3 : Q0 = 2 / gamma0 + gamma0 / 2 := rfl
      have h4 : 2 / gamma0 + gamma0 / 2 - 2 = (gamma0 - 2) ^ 2 / (2 * gamma0) := by
        have := hg.1.ne'
        field_simp
        ring
      have h5 : 0 ≤ (gamma0 - 2) ^ 2 / (2 * gamma0) := div_nonneg (sq_nonneg _) (by linarith [hg.1])
      linarith
    nlinarith [hg.2.2.1, hg.2.2.2, hθ.2, hθ.1]
  rw [e1, mul_right_comm _ (ENNReal.ofReal _) (lateralCoefficient γ θ ω.2 k)]
  refine mul_le_mul_right ?_ _
  unfold radialFactor
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (add_le_add le_rfl (mul_le_mul_of_nonneg_right hξ ho0)))

theorem U4_10_radial_repaired_of (h : CriticalFK.S04.L4_4_limit) : CriticalFK.S06.U4_10_radial_repaired :=
  U4_10_radial_of h

end CriticalFK.P129
