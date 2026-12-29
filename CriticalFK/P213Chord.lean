import CriticalFK.P213Targets
import CriticalFK.P213Band
import CriticalFK.P213Cross
import CriticalFK.S10StatementsFans

/-! P213: one chord of the disc between the points of coordinate `∓ρ`: an event of the field in one
band of the strip, of probability at least one half, on which the chord blocks the ring. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric Complex
open scoped ENNReal
namespace CriticalFK.P213
open IGBlueprint IGBlueprint.Lib
open SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

/-- The field of the disc of mean `m` made from the field of the strip. -/
def toDisc (ζ : ℂ) (m : ℝ) (h : Fld P07.strip) : Fld dWin := pullAdd dWin (la ζ) (fun _ => m) h

variable {ζ : ℂ}

theorem dWin_greenian : Greenian dWin :=
  ⟨by rw [S10.points_dWin]; exact ⟨0, by simp [D]⟩, LQGMetric.zbAdmissible_of_isBounded S10.round_isJordanWindow.2⟩

theorem measurable_toDisc (hζ : ‖ζ‖ = 1) (m : ℝ) : Measurable (toDisc ζ m) :=
  measurable_pullAdd (la_bij hζ).1 (la_bij hζ).2.injOn (la_bij hζ).2.mapsTo continuousOn_const

theorem map_toDisc (hζ : ‖ζ‖ = 1) (m : ℝ) : P07.stripLaw.map (toDisc ζ m) = gffLaw dWin (fun _ => m) :=
  map_pullAdd_const (la_bij hζ) P07.strip_admissible dWin_greenian m

/-- The field of the strip read back from that of the disc. -/
def ofDisc (ζ : ℂ) (m : ℝ) (h : Fld dWin) : Fld P07.strip := pullAdd P07.strip (ac ζ ∘ Complex.exp) (fun _ => -m) h

theorem restrict_self {W : Window} (h : Fld W) : restrictField W h = h := by
  rw [N25_2.restrictField_eq le_rfl, N79_2.restrictDist_self]

theorem ac_bij (hζ : ‖ζ‖ = 1) : IsConformalBijection (ac ζ) (points hWin) (points dWin) := by
  have h := ca_bij hζ
  have hden : ∀ u ∈ points hWin, I + u ≠ 0 := fun u hu => ac_den (le_of_lt (show 0 < u.im from hu))
  refine ⟨fun u hu => ?_, fun u hu => ?_, fun u hu v hv e => ?_, fun z hz => ⟨ca ζ z, h.2.mapsTo hz, ?_⟩⟩
  · have := hden u hu
    unfold ac
    exact (DifferentiableAt.div (by fun_prop) (by fun_prop) this).differentiableWithinAt
  · rw [S10.points_dWin]
    exact mem_ball_zero_iff.2 (ac_norm hζ hu)
  · rw [← ca_ac hζ (hden u hu), e, ca_ac hζ (hden v hv)]
  · rw [S10.points_dWin] at hz
    exact ac_ca hζ (ca_den hζ (mem_ball_zero_iff.1 hz))

theorem inv_bij (hζ : ‖ζ‖ = 1) : IsConformalBijection (ac ζ ∘ Complex.exp) (points P07.strip) (points dWin) :=
  InteractingSLE.isConformalBijection_comp (ac_bij hζ) P07.Sine.exp_bijection

theorem ofDisc_toDisc (hζ : ‖ζ‖ = 1) (m : ℝ) (f : Fld P07.strip) : ofDisc ζ m (toDisc ζ m f) = f := by
  have h1 := inv_bij hζ
  have h2 := la_bij hζ
  rw [ofDisc, toDisc, N4_6FieldCompose.pullAdd_comp h2.1 h2.2.injOn h2.2.mapsTo continuousOn_const
    h1.1 h1.2.injOn h1.2.mapsTo continuousOn_const]
  conv_rhs => rw [← restrict_self f, ← N21_2.pullAdd_id_restrict le_rfl]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz => ?_) (fun z _ => by simp)
  have hz' : 0 < (Complex.exp z).im := P07.Sine.exp_bijection.2.mapsTo hz
  show Complex.log (ca ζ (ac ζ (Complex.exp z))) = z
  rw [ca_ac hζ (ac_den hz'.le), Complex.log_exp (by linarith [hz.1, Real.pi_pos]) hz.2.le]

theorem toDisc_ofDisc (hζ : ‖ζ‖ = 1) (m : ℝ) (h : Fld dWin) : toDisc ζ m (ofDisc ζ m h) = h := by
  have h1 := inv_bij hζ
  have h2 := la_bij hζ
  rw [ofDisc, toDisc, N4_6FieldCompose.pullAdd_comp h1.1 h1.2.injOn h1.2.mapsTo continuousOn_const
    h2.1 h2.2.injOn h2.2.mapsTo continuousOn_const]
  conv_rhs => rw [← restrict_self h, ← N21_2.pullAdd_id_restrict le_rfl]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz => ?_) (fun z _ => by simp)
  have hz' : 0 < (ca ζ z).im := (ca_bij hζ).2.mapsTo hz
  rw [S10.points_dWin] at hz
  show ac ζ (Complex.exp (Complex.log (ca ζ z))) = z
  rw [Complex.exp_log (fun h0 => by rw [h0] at hz'; simp at hz'), ac_ca hζ (ca_den hζ (mem_ball_zero_iff.1 hz))]

/-- The two fields carry the same measurable structure. -/
def discEquiv (hζ : ‖ζ‖ = 1) (m : ℝ) : Fld P07.strip ≃ᵐ Fld dWin where
  toFun := toDisc ζ m
  invFun := ofDisc ζ m
  left_inv := ofDisc_toDisc hζ m
  right_inv := toDisc_ofDisc hζ m
  measurable_toFun := measurable_toDisc hζ m
  measurable_invFun := measurable_pullAdd (inv_bij hζ).1 (inv_bij hζ).2.injOn (inv_bij hζ).2.mapsTo continuousOn_const

/-- Every event of the disc, measurable or not, has the probability of its preimage. -/
theorem disc_apply (hζ : ‖ζ‖ = 1) (m : ℝ) (A : Set (Fld dWin)) :
    gffLaw dWin (fun _ => m) A = P07.stripLaw {f | toDisc ζ m f ∈ A} := by
  rw [← map_toDisc hζ m]
  exact (discEquiv hζ m).map_apply A

/-- The centred half-plane field of a chart. -/
def readH (ψ : SphereMap) (m : ℝ) (h : Fld dWin) : HField := pullAdd hWin (localCoord ψ) (fun _ => -m) h

theorem readH_toDisc (hζ : ‖ζ‖ = 1) {ψ : SphereMap} {x y : Sph} (h : ChordChart ψ (onSphere dWin) x y) (m : ℝ)
    (f : Fld P07.strip) : readH ψ m (toDisc ζ m f) = pullAdd hWin (la ζ ∘ localCoord ψ) (fun _ => 0) f := by
  have h1 := chart_bij h
  have h2 := la_bij hζ
  rw [readH, toDisc, N4_6FieldCompose.pullAdd_comp h2.1 h2.2.injOn h2.2.mapsTo continuousOn_const
    h1.1 h1.2.injOn h1.2.mapsTo continuousOn_const]
  simp

/-- **One chord.** -/
theorem one_chord {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hmod : ∀ a : ℝ, 0 < a → ∃ Γ : Set (Fld (far a (a * s))), MeasurableSet Γ ∧
      (∀ᵐ x ∂paired 4 lineWord, restrictField (far a (a * s)) x.2 ∈ Γ ↔ Disjoint x.1.finiteTrace (ears a (a * r))) ∧
      1 / 2 ≤ chordal 4 lineWord {c | Disjoint c.finiteTrace (ears a (a * r))})
    (hζ : ‖ζ‖ = 1) {ρ : ℝ} (hρ : 0 < ρ) (c : ℝ) {y : ℕ → Sph} (hy : y 0 = pt (ac ζ (ρ : ℝ))) :
    ∃ F : Set (Fld (P07.band (2 * Real.log ((2 + s) / s)) (Real.log ρ - Real.log ((2 + s) / s)))), MeasurableSet F ∧
      P07.stripLaw {h | restrictField (P07.band _ _) h ∈ F} ≤ 1 / 2 ∧
      ∀ᵐ f ∂P07.stripLaw, restrictField (P07.band _ _) f ∉ F →
        ∀ S : Set ℂ, IsPreconnected S → S ⊆ D → ∀ u ∈ S, ∀ v ∈ S, ‖ca ζ u‖ * (2 + r) < ρ * r →
          ρ * (2 + r) < ‖ca ζ v‖ * r → ∃ z ∈ S,
            pt z ∈ S10.fanTrace dWin (S10.fan dWin c (pt (ac ζ (-ρ : ℝ))) y (toDisc ζ (c * S10.heightGap) f)) := by
  have hx1 := ac_norm_real hζ (-ρ)
  have hy1 := ac_norm_real hζ ρ
  have hxy : ac ζ (-ρ : ℝ) ≠ ac ζ (ρ : ℝ) := fun h => by
    have := ac_real_inj hζ h; linarith
  have hψ := chordChart_spec hx1 hy1 hxy
  set ψ := S10.chordChart dWin (pt (ac ζ (-ρ : ℝ))) (pt (ac ζ (ρ : ℝ))) with hψdef
  obtain ⟨a, ha, hform⟩ := chart_form hζ hρ hψ
  set ℓ := Real.log ((2 + s) / s) with hℓ
  set B := P07.band (2 * ℓ) (Real.log ρ - ℓ) with hB
  set O := far a (a * s) with hO
  obtain ⟨Γ, hΓ, hae, hP⟩ : ∃ Γ : Set (Fld O), MeasurableSet Γ ∧
      (∀ᵐ x ∂paired 4 lineWord, restrictField O x.2 ∈ Γ ↔ Disjoint x.1.finiteTrace (ears a (a * r))) ∧
      1 / 2 ≤ chordal 4 lineWord {c | Disjoint c.finiteTrace (ears a (a * r))} := hmod a ha
  set φ := la ζ ∘ localCoord ψ with hφ
  have hbij : IsConformalBijection φ (points hWin) (points P07.strip) :=
    InteractingSLE.isConformalBijection_comp (la_bij hζ) (chart_bij hψ)
  have hOH : O ≤ hWin := inf_le_left
  have hOH' : points O ⊆ points hWin := hOH
  have hOB : MapsTo φ (points O) (points B) := by
    intro z hz
    have h1 := band_of_far (ζ := ζ) hρ ha hs hform hz
    refine ⟨hbij.2.mapsTo (hOH' hz), h1.1, ?_⟩
    have := h1.2
    show (la ζ (localCoord ψ z)).re < Real.log ρ - ℓ + 2 * ℓ
    linarith
  have hBs : B ≤ P07.strip := P07.band_le_strip _ _
  have hdO := hbij.1.mono hOH'
  have hiO := hbij.2.injOn.mono hOH'
  -- the reading of the half-plane field from the band
  have hread : ∀ f : Fld P07.strip, pullAdd O φ (fun _ => 0) (restrictField B f) =
      restrictField O (pullAdd hWin φ (fun _ => 0) f) := by
    intro f
    rw [N27_3.pullAdd_zero_restrict hOB hBs hdO hiO, N21_2.restrictField_pullAdd hOH hbij.1 hbij.2.injOn hbij.2.mapsTo
      continuousOn_const]
  have hmφ : Measurable (pullAdd (U := P07.strip) hWin φ (fun _ => 0)) :=
    measurable_pullAdd hbij.1 hbij.2.injOn hbij.2.mapsTo continuousOn_const
  have hmO : Measurable (pullAdd (U := B) O φ (fun _ => 0)) := measurable_pullAdd hdO hiO hOB continuousOn_const
  have hlaw : P07.stripLaw.map (pullAdd hWin φ (fun _ => 0)) = lineWord.field 4 := by
    rw [lineWord_field]; exact map_pullAdd_zero hbij P07.strip_admissible
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hgm := N7_4Fin.meas_graph h4 lineWord_ready.1
  have hae' : ∀ᵐ h ∂lineWord.field 4, restrictField O h ∈ Γ ↔ Disjoint (graphPath 4 lineWord h).finiteTrace (ears a (a * r)) := by
    rw [← N5_2Fin.graph_pair h4 lineWord_ready.1] at hae
    exact ae_of_ae_map (hgm.prodMk measurable_id).aemeasurable hae
  have back : ∀ {Q : HField → Prop}, (∀ᵐ h ∂lineWord.field 4, Q h) →
      ∀ᵐ f ∂P07.stripLaw, Q (pullAdd hWin φ (fun _ => 0) f) := fun hQ => by
    rw [← hlaw] at hQ; exact ae_of_ae_map hmφ.aemeasurable hQ
  have hrO : Measurable (restrictField O : HField → Fld O) := N2_3R.measurable_restrictField hOH
  refine ⟨pullAdd O φ (fun _ => 0) ⁻¹' Γᶜ, hmO hΓ.compl, ?_, ?_⟩
  · have hprob : IsProbabilityMeasure (lineWord.field 4) := N7_1F.isProb_word 4 lineWord
    have e1 : P07.stripLaw {h | restrictField B h ∈ pullAdd O φ (fun _ => 0) ⁻¹' Γᶜ} =
        lineWord.field 4 (restrictField O ⁻¹' Γᶜ) := by
      rw [← hlaw, Measure.map_apply hmφ (hrO hΓ.compl)]
      congr 1; ext f
      simp only [mem_ofPred_eq, mem_preimage, hread]
    have e2 : lineWord.field 4 (restrictField O ⁻¹' Γ) = chordal 4 lineWord {c | Disjoint c.finiteTrace (ears a (a * r))} := by
      rw [← N78_Mae.graph_law h4 lineWord_ready.1, Measure.map_apply hgm (measurableSet_avoid _ _)]
      refine measure_congr ?_
      filter_upwards [hae'] with h hh using propext hh
    rw [e1, preimage_compl, prob_compl_eq_one_sub (hrO hΓ), e2]
    refine (tsub_le_tsub_left hP 1).trans ?_
    rw [tsub_le_iff_right, ENNReal.add_halves]
  · filter_upwards [back hae', back ((N7_4Fin.ae_chordal h4 lineWord_ready.1).1 (N4_5I.C3a 4 lineWord ord4 lineWord_ready lineWord_legal)),
      back ((N7_4Fin.ae_chordal h4 lineWord_ready.1).1 (N14_2.ordinary_polar ord4 lineWord_legal ha.ne')),
      back ((N7_4Fin.ae_chordal h4 lineWord_ready.1).1 (N14_2.ordinary_polar ord4 lineWord_legal (neg_ne_zero.2 ha.ne')))]
      with f k1 k2 k3 k4 hf S hS hSD u hu v hv hu' hv'
    have hin : restrictField O (pullAdd hWin φ (fun _ => 0) f) ∈ Γ := by
      by_contra hn
      exact hf (by show pullAdd O φ (fun _ => 0) (restrictField B f) ∉ Γ; rwa [hread])
    obtain ⟨z, hz, hzt⟩ := crossing hζ hρ hr ha hψ hform k2 k3 k4 (k1.1 hin) hS hSD hu hv hu' hv'
    refine ⟨z, hz, ?_⟩
    refine mem_fanTrace (y := y) (n := 0) hx1 hy1 hxy k2 ?_ (hSD hz) hzt
    rw [← readH_toDisc hζ hψ (c * S10.heightGap) f, hy]
    rfl

end CriticalFK.P213
