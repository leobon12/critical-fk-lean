import CriticalFK.P1159Law
import CriticalFK.P661

/-! P1640: almost surely no path of the limit tree of an extraction jumps at a rational time. For the free pairs this is
`P661.no_jump`; the limit law is the same for every extraction. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1640
open S48 I01 S12

/-- Continuity at one time is a Borel condition on the path. -/
theorem cont_borel (r : ℝ≥0) : MeasurableSet {w : SidePath | ContinuousAt (fun s => w s) r} := by
  rcases eq_or_ne r 0 with rfl | hr
  · have e : {w : SidePath | ContinuousAt (fun s => w s) 0} = univ := by
      refine eq_univ_of_forall fun w => ?_
      have h : ContinuousWithinAt w (Ici 0) 0 := continuousWithinAt_Ioi_iff_Ici.1 (w.cadlag.isRightContinuous 0)
      rwa [show (Ici (0:ℝ≥0)) = univ from eq_univ_of_forall fun t => mem_Ici.2 zero_le, continuousWithinAt_univ] at h
    rw [e]; exact .univ
  · have hr := pos_iff_ne_zero.2 hr
    obtain ⟨u, -, hu, hu'⟩ := exists_seq_strictMono_tendsto' hr
    have hlt : Tendsto u atTop (𝓝[<] r) := tendsto_nhdsWithin_iff.2 ⟨hu', .of_forall fun n => (hu n).2⟩
    have hne : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hr⟩
    have e : {w : SidePath | ContinuousAt (fun s => w s) r} = {w | Tendsto (fun n => dist (w (u n)) (w r)) atTop (𝓝 0)} := by
      ext w
      constructor
      · intro h
        exact tendsto_iff_dist_tendsto_zero.1 ((show Tendsto (fun s => w s) (𝓝 r) (𝓝 (w r)) from h).comp hu')
      · intro h
        have h : Tendsto (fun n => w (u n)) atTop (𝓝 (w r)) := tendsto_iff_dist_tendsto_zero.2 h
        obtain ⟨l, hl⟩ := w.cadlag.tendsto_nhdsLT r
        have hl' : l = w r := tendsto_nhds_unique (hl.comp hlt) h
        have h1 : ContinuousWithinAt w (Ioi r) r := w.cadlag.isRightContinuous r
        have h2 : ContinuousWithinAt w (Iio r) r := by rw [ContinuousWithinAt, ← hl']; exact hl
        exact continuousAt_iff_continuous_left'_right'.2 ⟨h2, h1⟩
    rw [e]
    exact measurableSet_tendsto (𝓝 0) fun n => (GMCTilings.CadlagPath.measurable_eval (u n)).dist (GMCTilings.CadlagPath.measurable_eval r)

theorem still_borel : MeasurableSet {t : PrimaryInput | P661.Still t} := by
  have e : {t : PrimaryInput | P661.Still t} = ⋂ A : Address, (fun t : PrimaryInput => t A) ⁻¹'
      (Sum.inr '' ⋂ r : ℚ, (fun v : PrimaryNode => v.2.2.2.2.2.2.1) ⁻¹' {w | ContinuousAt (fun s => w s) (Real.toNNReal (r : ℝ))}) := by
    ext t
    simp only [P661.Still, mem_ofPred_eq, mem_iInter, mem_preimage, mem_image]
    exact forall_congr' fun A => ⟨fun ⟨v, h1, h2⟩ => ⟨v, h2, h1.symm⟩, fun ⟨v, h1, h2⟩ => ⟨v, h2.symm, h1⟩⟩
  rw [e]
  exact .iInter fun A => measurable_pi_apply A (MeasurableSet.inr_image (.iInter fun r =>
    (by fun_prop : Measurable fun v : PrimaryNode => v.2.2.2.2.2.2.1) (cont_borel _)))

/-- Free pairs along a subsequence, without jumps at rational times. The first half is the proof of `P1159.free_exists`. -/
theorem free_still (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (P : ℕ → ℝ) (hP : ∀ j, 0 < P j)
    (hPl : Tendsto P atTop atTop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (p : PrimaryData Y), p.scale = P ∘ s ∧
      IsProbabilityMeasure p.law ∧ (∀ j, Measurable (p.finite j) ∧ p.law.map (p.finite j) = pairLaw (p.scale j)) ∧
      Measurable (fun y => (p.limit y).tree) ∧
      ∀ᵐ y ∂p.law, (∀ a, Tendsto (fun j => finitePrimary (p.finite j y) (p.scale j) (pairAreaUnit (p.scale j)) a) atTop (𝓝 ((p.limit y).tree a))) ∧
        P661.Still (p.limit y).tree := by
  replace h3 := P660.Placement_of h3
  obtain ⟨Ω, i1, i2, T, hT, hF⟩ := h1
  obtain ⟨Z, i3, i4, Φ, h0, h⟩ := P652.FanExists_of Ω T hT hF none (by simp)
  obtain ⟨s, hs, Y, i5, i6, law, x, q, β, e, H, a1, a2, a3, a4, a5, a6⟩ := h3 Ω Z T Φ h h0 P hP hPl
  let R : P661.Raw Z Y := ⟨law, P ∘ s, x, fun y => (β y, q y), e, H⟩
  have hq : Measurable R.q := a4.prodMk a3
  have hΦ := h.2.2.2.1
  have hl' : law.map R.q = fairBit.prod (pairFanLaw Φ) := a5
  have sf : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have sf2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
  have typ : ∀ᵐ y ∂law, P1376.Typical Φ (R.q y).2 := by
    have h1 : ∀ᵐ q ∂(law.map R.q), P1376.Typical Φ q.2 := by
      rw [hl']
      exact Measure.quasiMeasurePreserving_snd.ae (P1376.typical_ae h)
    exact ae_of_ae_map hq.aemeasurable h1
  have hsl : Tendsto R.scale atTop atTop := hPl.comp hs.tendsto_atTop
  have hc : ∀ᵐ y ∂law, R.Conv Φ y := by
    filter_upwards [a6, typ] with y ⟨b1, _, b2, b3⟩ h2
    exact P661.conv_of h0 hsl ⟨b2, fun ε hε => (b3 ε hε).1, fun ε hε => (b3 ε hε).2⟩ b1 fun s => (h2.pair s).1
  have hfin : ∀ P : ℝ, Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) := fun P =>
    Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a
  have hN : ∀ A, AEMeasurable (R.node Φ A) R.law := P661.node_aemeasurable (fun j => (hfin _).comp (a2 j).1) hc
  refine ⟨s, hs, Y, i5, R.data Φ, rfl, a1, a2, P661.tree_measurable hN, ?_⟩
  have pf := P659.fairBit_probability
  have pm : IsProbabilityMeasure mixedLength := by
    have h2 := congrArg (fun μ => μ univ) hl'
    simp only [Measure.map_apply hq .univ, preimage_univ] at h2
    rw [← univ_prod_univ, Measure.prod_prod, pairFanLaw, ← univ_prod_univ, Measure.prod_prod, measure_univ (μ := fairBit), one_mul,
      measure_univ (μ := Measure.pi fun _ : Bool => Φ.law), mul_one, measure_univ] at h2
    exact ⟨h2.symm⟩
  have hd := P661.mixedLength_diffuse
  have hj : ∀ᵐ y ∂law, ∀ (s : Bool) (a : List ℕ) (r : ℚ), 0 < Real.toNNReal (r : ℝ) → 0 < (R.q y).2.1 →
      S07.CornerRegular (Φ.path ((R.q y).2.2 s) a) →
      ContinuousAt (fun u => P661.limPath (Φ.path ((R.q y).2.2 s) a) ((R.q y).2.1 * Φ.size ((R.q y).2.2 s) a) u) (Real.toNNReal (r : ℝ)) := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun a => ae_all_iff.2 fun r => ?_
    by_cases hr : 0 < Real.toNNReal (r : ℝ)
    · have h2 := P661.no_jump (m := mixedLength) h s a hr
      have hl2 : law.map R.q = fairBit.prod (mixedLength.prod (Measure.pi fun _ : Bool => Φ.law)) := hl'
      rw [← hl2] at h2
      exact (ae_of_ae_map hq.aemeasurable h2).mono fun y hy _ => hy
    · exact .of_forall fun y h => absurd h hr
  filter_upwards [hc, P661.tree_version hN, typ, a6, hj] with y h1 h2 h3 ⟨b1, _⟩ h4
  refine ⟨fun A => ?_, fun A => ⟨P661.treeLim Φ (R.q y) A, h2 A, fun r => ?_⟩⟩
  · change Tendsto _ atTop (𝓝 (R.tree Φ y A))
    rw [h2 A]
    exact h1 A
  · change ContinuousAt (fun s => P661.limPath (Φ.path ((R.q y).2.2 (P661.sideOf A).1) (P661.sideOf A).2) _ s) _
    have hv := (h3.pair (P661.sideOf A).1).1.regular (P661.sideOf A).2
    rcases eq_or_ne (Real.toNNReal (r : ℝ)) 0 with hr | hr
    · rw [hr]
      exact P661.limPath_cont hv fun a hJ => by simpa using hJ.1
    · exact h4 _ _ r (pos_iff_ne_zero.2 hr) b1 hv

/-- **No jump at a rational time**, for every extraction. -/
theorem still_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω]
    {p : PrimaryData Ω} (hpm : IsMarkedPrimaryExtraction p) : ∀ᵐ ω ∂p.law, P661.Still (p.limit ω).tree := by
  have hp := hpm.1
  obtain ⟨t, ht, Y, _, y, ys, yp, yf, ym, yg⟩ := free_still h1 h3 p.scale (fun j => (hp.2.1 j).1) hp.1
  obtain ⟨b1, b2⟩ := P1311.borel_input
  have pP : IsProbabilityMeasure p.law := hp.2.2.1.1
  have mp : Measurable fun ω => (p.limit ω).tree := hp.2.2.1.2.1
  have hfin : ∀ P : ℝ, Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) := fun P =>
    Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a
  have es : ∀ j, y.scale j = p.scale (t j) := fun j => by rw [ys]; rfl
  have hlaw : p.law.map (fun ω => (p.limit ω).tree) = y.law.map (fun ω => (y.limit ω).tree) := by
    refine P1311.same_limit (f := fun j => p.finite (t j)) (g := y.finite) (F := fun j x => finitePrimary x (p.scale (t j)) (pairAreaUnit (p.scale (t j))))
      (fun j => (hp.2.1 _).2.1) (fun j => (yf j).1) (fun j => (hp.2.1 _).2.2.trans (by rw [(yf j).2, es])) (fun j => hfin _)
      mp.aemeasurable ym.aemeasurable ?_ ?_
    · filter_upwards [P872.labels_of_marked hpm] with ω hω
      exact tendsto_pi_nhds.2 fun a => (hω a).2.2.2.comp ht.tendsto_atTop
    · filter_upwards [yg] with ω h1
      refine tendsto_pi_nhds.2 fun a => (h1.1 a).congr fun j => ?_
      rw [es]
  have h5 := (ae_map_iff ym.aemeasurable still_borel).2 (yg.mono fun ω h => h.2)
  rw [← hlaw] at h5
  exact ae_of_ae_map mp.aemeasurable h5

end CriticalFK.P1640
