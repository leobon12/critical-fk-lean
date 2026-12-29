import CriticalFK.P466Back

/-!
# The past of the exploration as a marked set of the half-plane
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P466
open S44 S10 P25
open S07 (SignedRecord signedStopPast geometricMarks)
open S05 (parentTrace)
open P110 (Mo Mi)
open InteractingSLE (hittingSigma)
open InteractingSLE.LocalSets

/-- The time in the field of the half-plane. -/
def tim (c : ℝ) (x y : ℂ) (τ : SignedRecord → ℝ≥0) (k : HField) : ℝ≥0 := τ (signedExploration c x y (back c x y k))

/-- The past. -/
def past {Ω : Type} (c : ℝ) (x y : ℂ) (τ : SignedRecord → ℝ≥0) (h : Ω → HField) : MeasurableSpace Ω :=
  (signedStopPast τ).comap fun ω => signedExploration c x y (back c x y (h ω))

variable {c : ℝ} {x y : ℂ} {τ : SignedRecord → ℝ≥0}

theorem geo_back (hd : GoodMarks x y) (k : HField) : geo c x y (back c x y k) = crit k := by
  show (signedExploration c x y (back c x y k)).geometry = _
  rw [geometry_eq c x y _ hd, chord_back c hd]

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField}

theorem past_le (hT : Q13_transport) (hd : GoodMarks x y) (hτ : Measurable τ) (mh : Measurable h) : past c x y τ h ≤ mΩ := by
  refine measurable_iff_comap_le.1 ?_
  exact (past_meas hT.1 hd (hT.2.1 c x y hd).1 hτ).comp ((back_meas hd).comp mh)

/-- The rational times. -/
def qr (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

theorem qr_dense : DenseRange qr := by
  intro t
  refine mem_closure_iff.2 fun O hO ht => ?_
  have h1 : IsOpen (Real.toNNReal ⁻¹' O) := hO.preimage continuous_real_toNNReal
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open h1 ⟨(t : ℝ), by simpa using ht⟩
  exact ⟨qr q, hq, ⟨q, rfl⟩⟩

/-- A countable reading of the path up to the time. -/
def code (c : ℝ) (x y : ℂ) (τ : SignedRecord → ℝ≥0) (k : HField) : ℝ≥0 × (ℚ → ℂ) := (tim c x y τ k, fun q => (crit k).full (min (qr q) (tim c x y τ k)))

theorem code_meas (hd : GoodMarks x y) : Measurable[past c x y τ h] fun ω => code c x y τ (h ω) := by
  have h0 : Measurable[signedStopPast τ] (fun e : SignedRecord =>
      (τ e, fun s : ℝ≥0 => (e.geometry.full (min s (τ e)), e.revealed (min s (τ e))))) := comap_measurable _
  have h1 : Measurable[signedStopPast τ] fun e : SignedRecord => (τ e, fun q : ℚ => e.geometry.full (min (qr q) (τ e))) :=
    (measurable_fst.comp h0).prodMk (@measurable_pi_iff _ _ _ (signedStopPast τ) _ _ |>.2 fun q =>
      measurable_fst.comp ((measurable_pi_apply (qr q)).comp (measurable_snd.comp h0)))
  have h2 := h1.comp (comap_measurable (m := signedStopPast τ) fun ω => signedExploration c x y (back c x y (h ω)))
  refine (show (fun ω => code c x y τ (h ω)) = _ from ?_) ▸ h2
  funext ω
  have e := geo_back (c := c) hd (h ω)
  show _ = (tim c x y τ (h ω), fun q : ℚ => (geo c x y (back c x y (h ω))).full (min (qr q) (tim c x y τ (h ω))))
  rw [e]; rfl

theorem code_inj {k k' : HField} (e : code c x y τ k = code c x y τ k') : tim c x y τ k = tim c x y τ k' ∧
    ∀ r ≤ tim c x y τ k, (crit k).full r = (crit k').full r := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  refine ⟨e1, fun r hr => ?_⟩
  have h1 : (fun r => (crit k).full (min r (tim c x y τ k))) = fun r => (crit k').full (min r (tim c x y τ k)) := by
    refine DenseRange.equalizer qr_dense ((steady_crit k).1.comp (continuous_id.min continuous_const)) ((steady_crit k').1.comp (continuous_id.min continuous_const)) ?_
    funext q
    have := congrFun e2 q
    rw [← e1] at this; exact this
  have := congrFun h1 r
  simpa only [min_eq_left hr] using this

/-- **On almost every fibre the chart is constant.** -/
theorem chart_const [StandardBorelSpace Ω] (hT : Q13_transport) (hd : GoodMarks x y) (hτ : Measurable τ) (mh : Measurable h)
    (hs : ∀ᵐ ω ∂P, Hs (h ω) (crit (h ω))) : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P (past c x y τ h) ω₀, Hs (h ω) (crit (h ω)) ∧
      code c x y τ (h ω) = code c x y τ (h ω₀) ∧
      rmap x y (crit (h ω)) (tim c x y τ (h ω)) = rmap x y (crit (h ω₀)) (tim c x y τ (h ω₀)) ∧
      restChart x y (crit (h ω)) (tim c x y τ (h ω)) = restChart x y (crit (h ω₀)) (tim c x y τ (h ω₀)) ∧
      restTip x y (crit (h ω)) (tim c x y τ (h ω)) = restTip x y (crit (h ω₀)) (tim c x y τ (h ω₀)) ∧
      restEnd x y (crit (h ω)) (tim c x y τ (h ω)) = restEnd x y (crit (h ω₀)) (tim c x y τ (h ω₀)) := by
  have hle := past_le (c := c) hT hd hτ mh
  have h1 := Lib.N43_1Fin.ae_ae_eq (P := P) (code_meas (c := c) (τ := τ) (h := h) hd) hle
  have h2 : ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P (past c x y τ h) ω₀, Hs (h ω) (crit (h ω)) := InteractingSLE.Sec7.Aux122Disint.ae_ae_condExpKernel hle hs
  filter_upwards [h1, h2, hs] with ω₀ k1 k2 k3
  filter_upwards [k1, k2] with ω j1 j2
  obtain ⟨e1, e2⟩ := code_inj j1
  have := rmap_past (x := x) (y := y) j2.tour.fine.gen k3.tour.fine.gen e2
  rw [← e1]
  exact ⟨j2, j1, this⟩

/-! ## The record -/

theorem rec_of (hT : Q13_transport) (hd : GoodMarks x y) (hτ : Measurable τ) (hL : LocalAt c x y τ) (mh : Measurable h) (hl : P.map h = zeroLaw)
    (hs : ∀ᵐ k ∂zeroLaw, Hs k (crit k)) :
    Rec (past c x y τ h) P dWin (fun ω => back c x y (h ω)) (fun ω => lay c x y τ (back c x y (h ω))) c (2 * heightGap) := by
  have mJ : Measurable fun ω => back c x y (h ω) := (back_meas hd).comp mh
  have lJ : P.map (fun ω => back c x y (h ω)) = levelLaw c := by
    rw [← back_law hT hd, ← hl, Measure.map_map (back_meas hd) mh]; rfl
  have hg := P201.gap_pos
  have hs' : ∀ᵐ J ∂levelLaw c, Hs (chordField c x y J) (crit (chordField c x y J)) := by
    have := hs
    rw [show zeroLaw = _ from (hT.2.1 c x y hd).2.symm] at this
    exact ae_of_ae_map (hT.2.1 c x y hd).1.aemeasurable this
  have hA := rev_of hT hd hτ hL hs'
  refine ⟨past_le hT hd hτ mh, ?_, mJ, lJ, by linarith, ?_, ?_⟩
  · exact (lay_past τ).comp (comap_measurable (m := signedStopPast τ) fun ω => signedExploration c x y (back c x y (h ω)))
  · have h1 := hA.reg.and hA.lab
    rw [← lJ] at h1
    filter_upwards [ae_of_ae_map mJ.aemeasurable h1] with ω ⟨h2, h3⟩
    refine ⟨h2.2.2.1, h2.2.2.2, fun z hz => ?_⟩
    have hz' : z ∈ P201.off dWin (lay c x y τ (back c x y (h ω))) := hz
    rw [P201.layerMean_eq, ite_eq_left hz']
    rcases h3 _ (P201.ix_spec hz').1 with e | e | e
    · rw [e, sub_self, abs_zero]; linarith
    · rw [e, show c - 2 * heightGap - c = -(2 * heightGap) by ring, abs_neg, abs_of_pos (by linarith)]
    · rw [mem_singleton_iff.1 e, show c + 2 * heightGap - c = 2 * heightGap by ring, abs_of_pos (by linarith)]
  · rintro _ ⟨S, hS, rfl⟩ θ
    have h1 := hL.2 S hS θ
    have mS : MeasurableSet (signedExploration c x y ⁻¹' S) := past_meas hT.1 hd (hT.2.1 c x y hd).1 hτ hS
    have mc : Measurable fun J : Fld dWin => cis (J θ) := Lib.N27_1Fin.cis_cont.measurable.comp (LQGMetric.measurable_distOn_apply θ)
    have mg : AEStronglyMeasurable (fun J : Fld dWin => charGaussian (∫ z, layerMean dWin (lay c x y τ J) z * θ z)
        (greenCov (points dWin \ (lay c x y τ J).trace) θ θ)) (levelLaw c) :=
      ((P201.meas_charL round_isJordanWindow.2 θ).comp hA.meas).aestronglyMeasurable
    rw [← lJ] at h1 mg
    rw [setIntegral_map mS mc.aestronglyMeasurable mJ.aemeasurable] at h1
    refine h1.trans ?_
    have e : ∀ J, charGaussian (∫ z, layerMean dWin ((signedExploration c x y J).revealed (τ (signedExploration c x y J))) z * θ z)
        (greenCov (IGBlueprint.D \ ((signedExploration c x y J).revealed (τ (signedExploration c x y J))).trace) θ θ) =
        charGaussian (∫ z, layerMean dWin (lay c x y τ J) z * θ z) (greenCov (points dWin \ (lay c x y τ J).trace) θ θ) := fun J => by
      rw [ptsD]; rfl
    simp only [e]
    rw [setIntegral_map mS mg mJ.aemeasurable]
    rfl

end CriticalFK.P466
