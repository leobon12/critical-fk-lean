import CriticalFK.P1456Mass

/-! P1456: what holds for the pair of limit fans holds for every primary extraction (marked or not): almost every sample is
`P1311.Good` and no area is lost in its limit tree. -/
noncomputable section
open Set Filter MeasureTheory Topology TopologicalSpace
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P1456
open S48 S08 I01 P1153 P1311

variable {Ω₀ : Type} [MeasurableSpace Ω₀] {p : PrimaryData Ω₀}

theorem labels (hp : IsPrimaryExtraction p) : PrimaryLabels p := hp.2.2.2.2.2.2.2.1
theorem mesh (hp : IsPrimaryExtraction p) : ExplorationMesh p := hp.2.2.2.2.2.2.2.2.1

/-- The limit tree has no jump of a rational size and loses no area. The proof is that of `P1311.limitCutoffs_of`, which
is stated for marked extractions only. -/
theorem trees_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω' : Type} [MeasurableSpace Ω']
    (p : PrimaryData Ω') (hp : IsPrimaryExtraction p) :
    ∀ᵐ ω ∂p.law, TreeFree (p.limit ω).tree ∧ Conserves (p.limit ω).tree := by
  replace h3 := P660.Placement_of h3
  obtain ⟨Ω, i1, i2, T, hT, hF⟩ := h1
  obtain ⟨Z, i3, i4, Φ, h0, h⟩ := P652.FanExists_of Ω T hT hF none (by simp)
  obtain ⟨s, hs, Y, i5, i6, law, x, q, β, e, H, a1, a2, a3, a4, a5, a6⟩ :=
    h3 Ω Z T Φ h h0 p.scale (fun j => (hp.2.1 j).1) hp.1
  let R : P661.Raw Z Y := ⟨law, p.scale ∘ s, x, fun y => (β y, q y), e, H⟩
  have hq : Measurable R.q := a4.prodMk a3
  have hΦ := h.2.2.2.1
  have hm : IsProbabilityMeasure mixedLength := by
    have h1 : IsProbabilityMeasure (law.map R.q) := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 a1
    have a5' : law.map R.q = _ := a5
    rw [a5'] at h1
    have s1 : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
    have s2 : SFinite (pairFanLaw Φ) := by unfold pairFanLaw; infer_instance
    have hb : fairBit univ = 1 := by
      simp only [fairBit, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.add_halves 1
    have h2 := h1.measure_univ
    rw [← univ_prod_univ, Measure.prod_prod, pairFanLaw, ← univ_prod_univ, Measure.prod_prod, hb, one_mul,
      measure_univ (μ := Measure.pi fun _ : Bool => Φ.law), mul_one] at h2
    exact ⟨h2⟩
  have hd := P661.mixedLength_diffuse
  have hl' : law.map R.q = fairBit.prod (mixedLength.prod (Measure.pi fun _ : Bool => Φ.law)) := a5
  have side : ∀ {P : Z → Prop}, (∀ᵐ z ∂Φ.law, P z) → ∀ᵐ y ∂law, ∀ s, P ((R.q y).2.2 s) := fun {P} hP => ae_all_iff.2 fun s => by
    have h1 : ∀ᵐ q ∂(law.map R.q), P (q.2.2 s) := by
      rw [hl']
      exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae
        ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae hP))
    exact ae_of_ae_map hq.aemeasurable h1
  have good := side (P661.side_good P661.fanNodes h)
  have hsl : Tendsto R.scale atTop atTop := hp.1.comp hs.tendsto_atTop
  have hc : ∀ᵐ y ∂law, R.Conv Φ y := by
    filter_upwards [a6, good] with y ⟨b1, _, b2, b3⟩ h2
    exact P661.conv_of h0 hsl ⟨b2, fun ε hε => (b3 ε hε).1, fun ε hε => (b3 ε hε).2⟩ b1 fun s => (h2 s).1
  have hfin : ∀ P : ℝ, Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) := fun P =>
    Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a
  have hN : ∀ A, AEMeasurable (R.node Φ A) R.law := P661.node_aemeasurable (fun j => (hfin _).comp (a2 j).1) hc
  have hver := P661.tree_version hN
  -- the tree of the pair is good
  have g1 : ∀ᵐ y ∂law, ∀ s (κ : ℚ), 0 < κ → ∀ a n, (R.q y).2.1 * (Φ.size ((R.q y).2.2 s) a * S07.jumpSize (Φ.path ((R.q y).2.2 s) a) n) ≠ κ := by
    refine ae_all_iff.2 fun s => ae_all_iff.2 fun κ => ?_
    by_cases hκ : 0 < κ
    · have h2 := length_avoids (m := mixedLength) h s (show (0 : ℝ) < κ by exact_mod_cast hκ)
      rw [← hl'] at h2
      exact (ae_of_ae_map hq.aemeasurable h2).mono fun y hy _ => hy
    · exact Eventually.of_forall fun y h => absurd h hκ
  have g2 := side (P := fun z => ∀ κ : ℚ, 0 < κ → ∀ a n, Φ.size z a * S07.jumpSize (Φ.path z a) n ≠ κ) (by
    refine ae_all_iff.2 fun κ => ?_
    by_cases hκ : 0 < κ
    · exact (size_avoids h (show (0 : ℝ) < κ by exact_mod_cast hκ)).mono fun z hz _ => hz
    · exact Eventually.of_forall fun y h => absurd h hκ)
  have hfree : ∀ᵐ y ∂law, TreeFree (R.tree Φ y) := by
    filter_upwards [a6, good, hver, g1, g2] with y ⟨b1, _⟩ h2 h3 h4 h5
    exact pair_free b1 (fun s => (h2 s).1.regular) (fun s => (h2 s).1.one []) h4 h5 h3
  -- the two limit laws agree
  obtain ⟨b1, b2⟩ := borel_input
  have pP : IsProbabilityMeasure p.law := hp.2.2.1.1
  have mp : Measurable fun ω => (p.limit ω).tree := hp.2.2.1.2.1
  have mR : Measurable (R.tree Φ) := P661.tree_measurable hN
  have hlaw : p.law.map (fun ω => (p.limit ω).tree) = law.map (R.tree Φ) := by
    refine same_limit (f := fun j => p.finite (s j)) (g := x) (F := fun j x => finitePrimary x (p.scale (s j)) (pairAreaUnit (p.scale (s j))))
      (fun j => (hp.2.1 _).2.1) (fun j => (a2 j).1) (fun j => (hp.2.1 _).2.2.trans (a2 j).2.symm) (fun j => hfin _)
      mp.aemeasurable mR.aemeasurable ?_ ?_
    · filter_upwards [labels hp] with ω hω
      exact tendsto_pi_nhds.2 fun a => (hω a).2.2.2.comp hs.tendsto_atTop
    · filter_upwards [hc, hver] with y h1 h2
      exact tendsto_pi_nhds.2 fun a => by rw [h2 a]; exact h1 a
  have whole := side (whole_ae h)
  have hcons : ∀ᵐ y ∂law, Conserves (R.tree Φ y) := by
    filter_upwards [whole, hver] with y h2 h3 using treeLim_conserves h2 h3
  have k1 := P662.ae_map_of_null mR (free_null _) hfree
  have k2 := P662.ae_map_of_null mR conserves_measurable.nullMeasurableSet hcons
  rw [← hlaw] at k1 k2
  exact (ae_of_ae_map mp.aemeasurable k1).and (ae_of_ae_map mp.aemeasurable k2)

/-- **Almost every sample is good.** -/
theorem good_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hp : IsPrimaryExtraction p) :
    ∀ᵐ ω ∂p.law, P1311.Good p ω ∧ Conserves (p.limit ω).tree := by
  have hreq : PrimaryRequests p := hp.2.2.2.2.2.2.2.2.2.2.1
  filter_upwards [labels hp, mesh hp, hreq, hp.2.2.1.2.2.1, trees_ae h1 h3 p hp] with ω k1 k2 k3 k4 ⟨k5, k6⟩
  have hn := fun a => (k1 a).2.2.2
  obtain ⟨⟨root, hr⟩, hL, -⟩ := k4
  have hr' : (p.limit ω).tree [] = .inr root := hr
  have e : start ((p.limit ω).tree []) = (p.limit ω).perimeter [] := by
    unfold PrimaryLimit.perimeter PrimaryLimit.node; rw [hr']; rfl
  exact ⟨⟨hp.1, hn, fun a => (k1 a).1, fun a => (k1 a).2.1, k2.2.2.2.2.ring, k2.2.2.2.2, fun a v hv => (k2.2.1 a 1 one_pos v hv).1,
    hL, blue_limit hp.1 hr (hn []), requested hn k3, fun a v hv κ hκ τ => e ▸ k5 a v hv κ hκ τ⟩, k6⟩

end CriticalFK.P1456
