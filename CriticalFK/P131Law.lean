import CriticalFK.P91Marking
import CriticalFK.P131Factor
import CriticalFK.S06StatementsBoundary
import MoT.S24N1DA

/-! P131: the field of the disk of Section 4 for `0 < γ ≤ 2`: its radial part has a strict maximum at `0`
(also at the critical value), its law is locally a free field, the perimeter is a constant shift, and the access
constant is a function of the field. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.Anc6
open scoped ENNReal NNReal
namespace CriticalFK.P131
open CriticalFK.S04 CriticalFK.S06 CriticalFK.P91

variable {γ s : ℝ}

theorem drift_nonneg (hγ : γ ∈ Ioc (0 : ℝ) 2) : 0 ≤ drift γ := by
  rcases hγ.2.lt_or_eq with h | rfl
  · exact (P90.drift_pos ⟨hγ.1, h⟩).le
  · norm_num [drift, Q, QuantumZipper.Qc]

theorem shape_ac (γ : ℝ) : shapeLaw γ ≪ stripNoiseLaw := by
  unfold shapeLaw; split_ifs
  · exact Measure.AbsolutelyContinuous.rfl
  · exact P90.tilt_ac γ

/-- The additive constant of the disk of perimeter `s`. -/
def cst (γ s : ℝ) (ω : StripNoise) : ℝ := perimeterShift γ (s / boundaryScale γ) (shapePerimeter γ ω)

theorem shift_zero' {U : Window} (h : Fld U) : IGBlueprint.shift h 0 = h := by
  refine S03S2.fext fun φ => ?_
  rw [S03F1.shift_eval]; ring

theorem ae_lat : ∀ᵐ ω ∂stripNoiseLaw, S06P8A.GoodLat ω.2 :=
  Measure.quasiMeasurePreserving_snd.ae (S06O2.ae_lateral.and S06P1B.lateral_mode_zero)

theorem ae_good : ∀ᵐ ω ∂stripNoiseLaw, S06O2.GoodTwo ω.1 := Measure.quasiMeasurePreserving_fst.ae S06O2.ae_goodTwo

/-- The radial part of the field of the disk. -/
theorem disk_rad (γ s : ℝ) : ∀ᵐ ω ∂stripNoiseLaw,
    S06O2.ModeGood (S04.diskField γ s ω) ∧ S06O2.mode 0 (S04.diskField γ s ω) = fun x => cst γ s ω + hat 2 (drift γ) ω.1 x := by
  filter_upwards [ae_lat, ae_good, SRO3.ae_good_sample latH] with ω h1 h2 h3
  have hX := S06O2.hat_good (drift γ) h2
  have hX' : S06O2.GoodPath fun x => cst γ s ω + hat 2 (drift γ) ω.1 x := by
    obtain ⟨a, C, hC, hb⟩ := hX
    refine ⟨continuous_const.add a, |cst γ s ω| + C, by positivity, fun x => (abs_add_le _ _).trans ?_⟩
    have : 1 ≤ (1 + |x|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg x])
    nlinarith [hb x, abs_nonneg (cst γ s ω)]
  have hc := hX.1
  have e : S04.diskField γ s ω = toStrip γ (radField γ (fun x => cst γ s ω + hat 2 (drift γ) ω.1 x) ω.2) := by
    refine Eq.trans ?_ (S06O2.chg_radField hX'.1 γ ω.2).symm
    unfold S04.diskField stripShape IGBlueprint.shift
    have hr : Continuous fun z : ℂ => hat 2 (drift γ) ω.1 z.re := hc.comp Complex.continuous_re
    rw [add_assoc, ← S03S2.reg_add (hr.locallyIntegrable.locallyIntegrableOn _)
      (continuous_const.locallyIntegrable.locallyIntegrableOn _)]
    congr 2; funext z
    show _ + cst γ s ω = _
    ring
  rw [e]; exact S06P8A.mode_rad γ hX' h1

theorem ae_pos {c : ℝ} (hc : 0 ≤ c) : ∀ᵐ b ∂twoSided,
    (S04B2.cp 2 c b.2.1 0 = 0 ∧ ∀ u : ℝ≥0, 0 < u → 0 < S04B2.cp 2 c b.2.1 u) ∧
      (S04B2.cp 2 c b.2.2 0 = 0 ∧ ∀ u : ℝ≥0, 0 < u → 0 < S04B2.cp 2 c b.2.2 u) := by
  have h2 := (measurePreserving_fst.comp (S04B2.mp_hv 2 c)).quasiMeasurePreserving.ae (S04L2.ae_condPosLaw two_pos hc)
  have h3 := (measurePreserving_snd.comp (S04B2.mp_hv 2 c)).quasiMeasurePreserving.ae (S04L2.ae_condPosLaw two_pos hc)
  filter_upwards [h2, h3] with b a b using ⟨a, b⟩

theorem hat_neg {c : ℝ} (hc : 0 ≤ c) : ∀ᵐ ω ∂stripNoiseLaw, hat 2 c ω.1 0 = 0 ∧ ∀ x, x ≠ 0 → hat 2 c ω.1 x < 0 := by
  have h : ∀ᵐ ω ∂stripNoiseLaw, _ := Measure.quasiMeasurePreserving_fst.ae (ae_pos hc)
  filter_upwards [h] with ω ⟨⟨_, h2⟩, h3, h4⟩
  refine ⟨?_, fun x hx => ?_⟩
  · unfold hat; rw [ite_eq_left le_rfl, Real.toNNReal_zero]
    show -(S04B2.cp 2 c ω.1.2.2 0) = 0
    rw [h3, neg_zero]
  · unfold hat; split_ifs with h
    · exact neg_neg_of_pos (h4 _ (Real.toNNReal_pos.2 (lt_of_le_of_ne h hx.symm)))
    · exact neg_neg_of_pos (h2 _ (Real.toNNReal_pos.2 (by linarith)))

/-- **The strict maximum.** -/
theorem disk_top (hγ : γ ∈ Ioc (0 : ℝ) 2) (s : ℝ) : ∀ᵐ ω ∂stripNoiseLaw,
    S24N1D.Top γ (ofStrip γ (S04.diskField γ s ω)) := by
  filter_upwards [disk_rad γ s, hat_neg (drift_nonneg hγ)] with ω h1 h2 x hx
  unfold S06P8A.rad
  rw [S06P9.toStrip_ofStrip, h1.2]
  show cst γ s ω + _ < cst γ s ω + _
  rw [h2.1]; linarith [h2.2 x hx]

/-- The constant has a measurable version, read from the field. -/
theorem cst_eq (hγ : γ ∈ Ioc (0 : ℝ) 2) (s : ℝ) : ∀ᵐ ω ∂stripNoiseLaw,
    S06O2.mode 0 (S04.diskField γ s ω) 0 = cst γ s ω := by
  filter_upwards [disk_rad γ s, hat_neg (drift_nonneg hγ)] with ω h1 h2
  rw [h1.2]; show cst γ s ω + _ = _
  rw [h2.1, add_zero]

/-- **The class of the field.** -/
theorem disk_loc (hγ : γ ∈ Ioc (0 : ℝ) 2) (hm : Measurable (S04.diskField γ s)) :
    LocGFF hWin ((shapeLaw γ).map fun ω => ofStrip γ (S04.diskField γ s ω)) := by
  have mo : Measurable fun ω => ofStrip γ (S04.diskField γ s ω) := (measurable_ofStrip γ).comp hm
  refine S03S2.loc_mono (μ := stripNoiseLaw.map fun ω => ofStrip γ (S04.diskField γ s ω)) ?_ ((shape_ac γ).map mo)
  let c : StripNoise → ℝ := fun ω => S06O2.mode 0 (S04.diskField γ s ω) 0
  have mc : Measurable c := S06P8A.measurable_mode_at 0 hm
  have h := ofStrip_shape γ c
  have e : (fun ω => ofStrip γ (S04.diskField γ s ω)) =ᵐ[stripNoiseLaw] fun ω => ω.2 + regular hWin (cpart γ c ω) := by
    filter_upwards [h, cst_eq hγ s] with ω h1 h2
    rw [← h1.2, show c ω = cst γ s ω from h2]; rfl
  rw [Measure.map_congr e]
  refine S03S2.locGFF_add (P := stripNoiseLaw) (h := Prod.snd) measurable_snd.aemeasurable (fun z => ?_) ?_ ?_
  · unfold cpart
    exact (((measurable_hat 2 (drift γ)).comp (measurable_fst.prodMk measurable_const)).sub_const _).add mc
  · filter_upwards [h] with ω hω
    have hl : ContinuousOn (fun z : ℂ => Real.log ‖z‖) (points hWin) :=
      ContinuousOn.log continuous_norm.continuousOn fun z hz => norm_ne_zero_iff.2 (S03S2.half_nz hz)
    exact ((hω.1.comp_continuousOn hl).sub (continuousOn_const.mul hl)).add continuousOn_const
  · rw [stripNoise_lat]; exact S03S2.loc_latH

/-! ## The perimeter -/

theorem finiteVersion_pos {μ : Measure ℂ} (h : (finiteVersion μ : Measure ℂ) univ ≠ 0) :
    IsFiniteMeasure μ ∧ (finiteVersion μ : Measure ℂ) = μ := by
  by_cases H : IsFiniteMeasure μ
  · exact ⟨H, finiteVersion_coe μ⟩
  · refine absurd ?_ h
    have : finiteVersion μ = 0 := by unfold finiteVersion; exact dite_eq_right H
    rw [this]; rfl

theorem len_univ (γ : ℝ) (h : StripField) : ((stripLength γ h).map compactify) univ = ENNReal.ofReal (boundaryScale γ) * stripLengthInitial γ h univ := by
  rw [Measure.map_apply measurable_compactify MeasurableSet.univ, preimage_univ]; rfl

/-- Where the perimeter is positive the constants are the logarithms. -/
theorem shift_eq {ω : StripNoise} {s₀ : ℝ} (h : ((diskState γ (S04.diskField γ s₀ ω)).2.2 : Measure ℂ) univ ≠ 0) {s : ℝ} (hs : 0 < s) (hs₀ : 0 < s₀) :
    S04.diskField γ s ω = IGBlueprint.shift (S04.diskField γ s₀ ω) (2 / γ * (Real.log s - Real.log s₀)) := by
  obtain ⟨h1, h2⟩ := finiteVersion_pos h
  have h3 : ((stripLength γ (S04.diskField γ s₀ ω)).map compactify) univ ≠ 0 := by rw [← h2]; exact h
  have h4 := h1.measure_univ_lt_top.ne
  rw [len_univ] at h3 h4
  have hb : 0 < boundaryScale γ := by
    by_contra hb
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 hb), zero_mul] at h3; exact h3 rfl
  have hV : (shapePerimeter γ ω).toReal ≠ 0 := by
    intro hV
    have e : S04.diskField γ s₀ ω = stripShape γ ω := by
      unfold S04.diskField perimeterShift
      rw [hV, div_zero, Real.log_zero, mul_zero, shift_zero']
    rw [e] at h3 h4
    rcases (ENNReal.toReal_eq_zero_iff _).1 hV with h5 | h5
    · exact h3 (by rw [show stripLengthInitial γ (stripShape γ ω) univ = 0 from h5, mul_zero])
    · exact h4 (by rw [show stripLengthInitial γ (stripShape γ ω) univ = ⊤ from h5, ENNReal.mul_top (ENNReal.ofReal_pos.2 hb).ne'])
  unfold S04.diskField
  rw [S04C3.shift_shift]
  congr 1
  unfold perimeterShift
  rw [Real.log_div (div_pos hs hb).ne' hV, Real.log_div (div_pos hs₀ hb).ne' hV, Real.log_div hs.ne' hb.ne', Real.log_div hs₀.ne' hb.ne']
  ring

/-! ## The access constant as a function of the field -/

theorem access_mono {θ : ℝ} {h : StripField} {m : Measure ℂ} {K K' : ℝ≥0∞} (hK : K ≤ K') (H : AccessBoundLocal γ θ s h m K) :
    AccessBoundLocal γ θ s h m K' := by
  intro r n z hz ε hε
  obtain ⟨v, h1, h2, p, hp⟩ := H r n z hz ε hε
  refine ⟨v, h1, h2, p, fun i => ⟨(hp i).1, (hp i).2.1, (hp i).2.2.trans (add_le_add ?_ le_rfl)⟩⟩
  exact mul_le_mul_left (mul_le_mul_left hK _) _

instance : Nonempty StripNoise := ⟨(0, 0)⟩

/-- The field with the perimeter one. -/
def unitField (γ s : ℝ) (h : StripField) : StripField := IGBlueprint.shift h (-(2 / γ * Real.log s))

theorem exists_access {θ : ℝ} [IsProbabilityMeasure (shapeLaw γ)] (hm : Measurable (S04.diskField γ 1))
    (hpos : ∀ᵐ ω ∂shapeLaw γ, ((diskState γ (S04.diskField γ 1 ω)).2.2 : Measure ℂ) univ ≠ 0)
    (h1 : ∀ s > 0, ∀ᵐ ω ∂shapeLaw γ, AccessBoundLocal γ θ s (S04.diskField γ s ω) (stripLength γ (S04.diskField γ s ω)) (accessConstant γ θ ω))
    (h2 : Measurable (accessVersion γ θ)) (h3 : accessVersion γ θ =ᵐ[shapeLaw γ] accessConstant γ θ) :
    ∃ H : StripField → ℝ≥0∞, Measurable H ∧
      (∀ᵐ ω ∂shapeLaw γ, H (S04.diskField γ 1 ω) ≤ accessVersion γ θ ω) ∧
      ∀ s > 0, ∀ᵐ ω ∂shapeLaw γ, unitField γ s (S04.diskField γ s ω) = S04.diskField γ 1 ω ∧
        ∀ T > H (unitField γ s (S04.diskField γ s ω)),
          AccessBoundLocal γ θ s (S04.diskField γ s ω) (stripLength γ (S04.diskField γ s ω)) T := by
  have hs : ∀ᵐ ω ∂shapeLaw γ, ∀ s > 0, S04.diskField γ s ω = IGBlueprint.shift (S04.diskField γ 1 ω) (2 / γ * Real.log s) := by
    filter_upwards [hpos] with ω h s hs
    rw [shift_eq h hs one_pos, Real.log_one, sub_zero]
  obtain ⟨H, a1, a3, a2⟩ := factor (shapeLaw γ) hm h2
  refine ⟨H, a1, a3, fun s hs0 => ?_⟩
  have a4 := a2 (fun g T => ∀ T' > T, AccessBoundLocal γ θ s (IGBlueprint.shift g (2 / γ * Real.log s))
      (stripLength γ (IGBlueprint.shift g (2 / γ * Real.log s))) T')
    (by
      filter_upwards [h1 s hs0, h3, hs] with ω b1 b2 b3 T' hT'
      rw [← b3 s hs0]
      exact access_mono (b2 ▸ hT'.le) b1)
    (fun g T T' h H T'' h' => H T'' (h.trans_lt h'))
    (fun g T H T' h => by
      obtain ⟨T'', b1, b2⟩ := exists_between h
      exact H T'' b1 T' b2)
  filter_upwards [ae_of_ae_map hm.aemeasurable a4, hs] with ω b1 b2
  have e : unitField γ s (S04.diskField γ s ω) = S04.diskField γ 1 ω := by
    rw [b2 s hs0, unitField, S04C3.shift_shift, add_neg_cancel, shift_zero']
  refine ⟨e, fun T hT => ?_⟩
  rw [e] at hT
  rw [b2 s hs0]; exact b1 T hT

theorem measurable_unitField (γ : ℝ) : Measurable fun p : ℝ × StripField => unitField γ p.1 p.2 :=
  S04C3.meas_shift measurable_snd ((Real.measurable_log.comp measurable_fst).const_mul _).neg

end CriticalFK.P131
