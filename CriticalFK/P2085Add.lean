import CriticalFK.P1897Chart
import CriticalFK.P619Edge
import CriticalFK.P626Weyl
import MoT.S09B2BI

/-! P2085, part 1: **a critical disk after the addition of a continuous function.** If the chart q reads the plane field L, and g is a function on the plane which is continuous on the whole sphere (G), then the
same chart with the field raised by G ∘ embed reads L + g; the new disk is good and its length is the old one times exp (G ∘ embed). No localization is needed, as G is defined everywhere. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2085
open S11 S04 MoT MoT.Anc P223 P91

/-- The density. -/
def dens (u : ℂ → ℝ) (w : ℂ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (u w))

theorem dens_meas {u : ℂ → ℝ} (hu : Continuous u) : Measurable (dens u) := (Real.continuous_exp.comp hu).measurable.ennreal_ofReal
theorem dens_pos (u : ℂ → ℝ) (w : ℂ) : dens u w ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'

/-- The function on the strip. -/
def onStrip (u : ℂ → ℝ) (s : ℂ) : ℝ := u (S04.cayley (Complex.exp s))

/-- A disk whose field is raised by the function u of the disk. -/
def addD (u : ℂ → ℝ) (d : DiskState) : DiskState := (d.1 + regular quantumStrip (onStrip u), d.2.1, finiteVersion ((d.2.2 : Measure ℂ).withDensity (dens u)))

variable {u : ℂ → ℝ} {d : DiskState}

theorem addD_len (_ : Continuous u) {B : ℝ} (hB : ∀ w, u w ≤ B) : ((addD u d).2.2 : Measure ℂ) = (d.2.2 : Measure ℂ).withDensity (dens u) := by
  have : IsFiniteMeasure ((d.2.2 : Measure ℂ).withDensity (dens u)) := by
    refine isFiniteMeasure_withDensity (ne_of_lt ?_)
    calc ∫⁻ w, dens u w ∂(d.2.2 : Measure ℂ) ≤ ∫⁻ _, ENNReal.ofReal (Real.exp B) ∂(d.2.2 : Measure ℂ) :=
          lintegral_mono fun w => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hB w))
      _ < ∞ := by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  exact finiteVersion_coe _

theorem half_ne {z : ℂ} (hz : z ∈ points hWin) : z ≠ 0 := fun h => by
  have h1 : 0 < z.im := hz
  rw [h] at h1; exact lt_irrefl _ h1

theorem cay_half (hu : Continuous u) : ContinuousOn (fun z => u (S04.cayley z)) (points hWin ∪ onLine ({0}ᶜ : Set ℝ)) := by
  refine hu.comp_continuousOn (cay_cont.mono ?_)
  rintro z (hz | ⟨x, _, rfl⟩)
  · exact le_of_lt (show 0 < z.im from hz)
  · show 0 ≤ (x : ℂ).im; simp

theorem strip_cont (hu : Continuous u) : ContinuousOn (onStrip u) (points quantumStrip) := by
  have h : ∀ s ∈ points quantumStrip, Complex.exp s ∈ {z : ℂ | 0 ≤ z.im} := fun s hs => by
    exact le_of_lt (show 0 < (Complex.exp s).im from (S09B2B.exp_strip hs).1)
  exact hu.comp_continuousOn (cay_cont.comp Complex.continuous_exp.continuousOn h)

theorem addD_half (hu : Continuous u) : hfield (addD u d) = hfield d + regular hWin fun z => u (S04.cayley z) := by
  unfold hfield addD
  rw [S03S2.chg_add 2 S06P9.conf_log _ (strip_cont hu)]
  congr 1
  exact S03S2.reg_congr fun z hz => by unfold onStrip; rw [Complex.exp_log (half_ne hz)]

theorem addD_unit (hu : Continuous u) : S05.unitField 2 (addD u d) = S05.unitField 2 d + regular dWin u := by
  rw [unit_eq, unit_eq, addD_half hu, S03S2.chg_add 2 P88.conf_uncayley _ ((cay_half hu).mono subset_union_left)]
  congr 1
  exact S03S2.reg_congr fun w hw => by
    show u (S04.cayley (uncayley w)) = u w
    rw [P88.cayley_uncayley (P88.ne_one_of (P88.mem_disk.1 hw))]

/-- The length on the line. -/
theorem half_add (hu : Continuous u) (h : HField) : halfLength 2 (h + regular hWin fun z => u (S04.cayley z)) =
    (halfLength 2 h).withDensity (dens u ∘ bd) := by
  unfold halfLength boundaryInitial
  rw [ite_eq_left rfl, ite_eq_left rfl, P619.crit_weyl S08L.flat_zero h (cay_half hu), withDensity_smul_measure]
  congr 1
  refine withDensity_congr_ae ?_
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (P619.crit_off (J := {0}ᶜ) h)] with x hx
  have hx : x ≠ 0 := not_not.1 hx
  show _ = dens u (bd x)
  rw [bd_ne hx]; rfl

theorem ac_dens (hu : Continuous u) (μ : Measure ℂ) : μ ≪ μ.withDensity (dens u) :=
  withDensity_absolutelyContinuous' (dens_meas hu).aemeasurable (Eventually.of_forall (dens_pos u))

theorem addD_good (hu : Continuous u) {B : ℝ} (hB : ∀ w, u w ≤ B) (g : GoodDisk d) : GoodDisk (addD u d) := by
  have hl := addD_len (d := d) hu hB
  have hlen : ((addD u d).2.2 : Measure ℂ) = (halfLength 2 (hfield (addD u d))).map bd := by
    rw [hl, addD_half hu, half_add hu, P626.map_density measurable_bd.aemeasurable (dens_meas hu).aemeasurable, g.len]
  obtain ⟨s, hs, c1, c2, c3, c4⟩ := g.circle
  have ac := ac_dens hu (d.2.2 : Measure ℂ)
  have ac' : (d.2.2 : Measure ℂ).withDensity (dens u) ≪ (d.2.2 : Measure ℂ) := withDensity_absolutelyContinuous _ _
  have hpos : (d.2.2 : Measure ℂ).withDensity (dens u) univ ≠ 0 := fun h => by
    have := ac h
    rw [c2] at this
    exact (ENNReal.ofReal_pos.2 hs).ne' this
  have hfin : (d.2.2 : Measure ℂ).withDensity (dens u) univ ≠ ∞ := by rw [← hl]; exact measure_ne_top _ _
  have hcirc : ∃ s > 0, CircleLength (addD u d).2.2 s := by
    refine ⟨((d.2.2 : Measure ℂ).withDensity (dens u) univ).toReal, ENNReal.toReal_pos hpos hfin, ?_⟩
    rw [hl]
    exact ⟨ac' c1, (ENNReal.ofReal_toReal hfin).symm, fun z => ac' (c3 z), fun O hO hn => pos_iff_ne_zero.2 fun h => (c4 O hO hn).ne' (ac h)⟩
  refine ⟨hlen, hcirc, ?_, fun n => ?_⟩
  · refine ⟨_, P619.crit_ne fun h0 => ?_⟩
    have h1 : halfLength 2 (hfield (addD u d)) = 0 := by
      unfold halfLength boundaryInitial
      rw [ite_eq_left rfl, h0, smul_zero]
    rw [h1, Measure.map_zero, hl] at hlen
    exact hpos (by rw [hlen]; rfl)
  · rw [addD_half hu]
    exact (GEN.edge_add (par_mem n) S08L.flat_zero (g.crit.edge n) (cay_half hu)).1

/-- A continuous function has no part concentrated at a point. -/
theorem cont_point (hu : Continuous u) (z₀ : ℂ) : NoPointPart (regular dWin u) z₀ := by
  intro φ χ hχ hc
  have hφ : Continuous φ := φ.contDiff.continuous
  have key : Tendsto (fun ε : ℝ => ∫ z, u z * (χ ((ε⁻¹ : ℝ) • (z - z₀)) * φ z)) (𝓝[>] 0) (𝓝 (∫ _ : ℂ, (0 : ℝ))) := by
    obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hχ.continuous
    have hi : Integrable fun z => u z * φ z := (hu.mul hφ).integrable_of_hasCompactSupport φ.hasCompactSupport.mul_left
    refine tendsto_integral_filter_of_dominated_convergence (fun z => C * ‖u z * φ z‖) ?_ ?_ (hi.norm.const_mul C) ?_
    · refine Eventually.of_forall fun ε => Continuous.aestronglyMeasurable ?_
      have h0 := hχ.continuous
      fun_prop
    · refine Eventually.of_forall fun ε => ae_of_all _ fun z => ?_
      rw [show u z * (χ ((ε⁻¹ : ℝ) • (z - z₀)) * φ z) = χ ((ε⁻¹ : ℝ) • (z - z₀)) * (u z * φ z) by ring, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    · filter_upwards [compl_mem_ae_iff.2 (measure_singleton z₀)] with z hz
      have hz' : 0 < ‖z - z₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hz)
      obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
      refine tendsto_const_nhds.congr' ?_
      have hp : 0 < ‖z - z₀‖ / (|R| + 1) := div_pos hz' (by positivity)
      filter_upwards [Ioo_mem_nhdsGT hp] with ε hε
      have h0 : χ ((ε⁻¹ : ℝ) • (z - z₀)) = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hm => ?_
        have h3 := mem_closedBall_zero_iff.1 (hR hm)
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hε.1.le, inv_mul_le_iff₀ hε.1] at h3
        have h4 := (lt_div_iff₀ (by positivity : (0 : ℝ) < |R| + 1)).1 hε.2
        nlinarith [le_abs_self R, hε.1]
      rw [h0, zero_mul, mul_zero]
  rw [integral_zero] at key
  refine key.congr fun ε => ?_
  rw [S03S2.reg_apply (S03S2.loc_cont hu.continuousOn)]
  exact integral_congr_ae (ae_of_all _ fun z => by simp only [P230.cutTest_apply φ hχ z₀ ε z])

theorem point_add {k k' : Fld dWin} {z₀ : ℂ} (h : NoPointPart k z₀) (h' : NoPointPart k' z₀) : NoPointPart (k + k') z₀ := fun φ χ h1 h2 => by
  have := (h φ χ h1 h2).add (h' φ χ h1 h2)
  rwa [add_zero] at this

/-! ### Charts -/

variable {q : QuantumChart} {D : Window} {G : Sph → ℝ}

/-- The chart q with the raised field. -/
def addC (G : Sph → ℝ) (q : QuantumChart) : QuantumChart := ⟨addD (fun w => G (q.embed w)) q.disk, q.chart⟩

theorem addC_embed (G : Sph → ℝ) (q : QuantumChart) : (addC G q).embed = q.embed := rfl
theorem addC_fits (h : Fits q D) : Fits (addC G q) D := h
theorem comp_cont (hG : Continuous G) (q : QuantumChart) : Continuous fun w => G (q.embed w) := hG.comp q.continuous_embed

theorem bound (hG : Continuous G) : ∃ B, ∀ x, G x ≤ B := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  exact ⟨B, fun x => (le_abs_self _).trans (hB x trivial)⟩

theorem addC_good (hG : Continuous G) (g : GoodDisk q.disk) : GoodDisk (addC G q).disk := by
  obtain ⟨B, hB⟩ := bound hG
  exact addD_good (comp_cont hG q) (fun w => hB _) g

theorem addC_pulls (hG : Continuous G) (h : Fits q D) {L : PlaneField} (hp : q.Pulls 2 L (S05.unitField 2 q.disk)) :
    (addC G q).Pulls 2 (L + regular ⊤ fun w => G (pt w)) (S05.unitField 2 (addC G q).disk) := by
  have hQ : Q 2 = 2 := by unfold Q QuantumZipper.Qc; norm_num
  have hc := h.coord_conf
  have hu := comp_cont hG q
  have hg : Continuous fun w : ℂ => G (pt w) := hG.comp OnePoint.continuous_coe
  have hle : offPole q ≤ dWin := fun w hw => by
    have hw : w ∈ points (offPole q) := hw
    rw [points_offPole] at hw; exact P88.mem_disk.2 (mem_D.1 hw.1)
  have hU : S05.unitField 2 (addC G q).disk = S05.unitField 2 q.disk + regular dWin fun w => G (q.embed w) := addD_unit hu
  rw [hU]
  refine ⟨?_, fun w hw => point_add (hp.2 w hw) (cont_point hu w)⟩
  have e : ∀ q' : QuantumChart, (fun z => 2 * Real.log ‖deriv q'.coord z‖) = corr 2 q'.coord := fun q' => funext fun z => by unfold corr; rw [hQ]
  rw [e]
  show PullAdd q.coord (corr 2 q.coord) _ (restrictField (offPole q) _)
  have key : restrictField (offPole q) (S05.unitField 2 q.disk + regular dWin fun w => G (q.embed w)) =
      chg 2 (offPole q) q.coord (L + regular ⊤ fun w => G (pt w)) := by
    have h0 := hp.1
    rw [e] at h0
    have e0 : restrictField (offPole q) (S05.unitField 2 q.disk) = chg 2 (offPole q) q.coord L := P11.pullAdd_of_relation (b := corr 2 q.coord) hc (hc.corr_cont 2) h0
    rw [S03S2.rest_add hle, e0, S03S2.chg_add 2 hc _ hg.continuousOn, S03S2.rest_reg hle (S03S2.loc_cont hu.continuousOn)]
    congr 1
    refine S03S2.reg_congr fun w hw => ?_
    rw [points_offPole, poles_closed] at hw
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hw.2
    show G (q.embed w) = G (pt (value (q.embed w)))
    rw [← hv]; rfl
  intro φ
  obtain ⟨P, s1, s2, -, s4⟩ := Lib.N4_6FieldCompose.pullAdd_rule hc.diff hc.inj hc.maps (hc.corr_cont 2)
  exact ⟨P φ, s1 φ, s4 φ, by rw [key]; exact s2 _ φ⟩

theorem addC_len (hG : Continuous G) : ((addC G q).disk.2.2 : Measure ℂ).map (addC G q).embed =
    ((q.disk.2.2 : Measure ℂ).map q.embed).withDensity fun x => ENNReal.ofReal (Real.exp (G x)) := by
  obtain ⟨B, hB⟩ := bound hG
  have h1 : ((addC G q).disk.2.2 : Measure ℂ) = _ := addD_len (d := q.disk) (comp_cont hG q) fun w => hB _
  have h2 : Measurable fun x : Sph => ENNReal.ofReal (Real.exp (G x)) := (Real.continuous_exp.comp hG).measurable.ennreal_ofReal
  rw [h1, addC_embed, ← P626.map_density q.continuous_embed.measurable.aemeasurable h2.aemeasurable]; rfl

/-- **The length in a window O where the second field is the first one plus g.** -/
theorem length_add (hG : Continuous G) {q' : QuantumChart} {O : Window} (h : Fits q D) (h' : Fits q' D) {L L' : PlaneField}
    (p : q.Pulls 2 L (S05.unitField 2 q.disk)) (p' : q'.Pulls 2 L' (S05.unitField 2 q'.disk))
    (hL : restrictField O L' = restrictField O (L + regular ⊤ fun w => G (pt w))) (g : GoodDisk q.disk) (g' : GoodDisk q'.disk) :
    ((q'.disk.2.2 : Measure ℂ).map q'.embed).restrict (onSphere O) =
      (((q.disk.2.2 : Measure ℂ).map q.embed).withDensity fun x => ENNReal.ofReal (Real.exp (G x))).restrict (onSphere O) := by
  rw [length_local h' (addC_fits (G := G) h) (O := O) rfl p' (addC_pulls hG h p) hL g' (addC_good hG g), addC_len hG]

end CriticalFK.P2085
