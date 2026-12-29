import CriticalFK.P1341Nodes

/-! P1341: every node of the limit tree of a marked extraction is good and firm. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1341
open S48 I01 S07 P1160

/-- Free pairs along a subsequence of given scales, with sound limits. -/
theorem free_sound (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (P : ℕ → ℝ) (hP : ∀ j, 0 < P j)
    (hPl : Tendsto P atTop atTop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (p : PrimaryData Y), p.scale = P ∘ s ∧
      IsProbabilityMeasure p.law ∧ (∀ j, Measurable (p.finite j) ∧ p.law.map (p.finite j) = pairLaw (p.scale j)) ∧
      Measurable (fun y => (p.limit y).tree) ∧
      ∀ᵐ y ∂p.law, (∀ a, Tendsto (fun j => finitePrimary (p.finite j y) (p.scale j) (pairAreaUnit (p.scale j)) a) atTop (𝓝 ((p.limit y).tree a))) ∧
        ∀ A, Sound (p.limit y).tree A := by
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
  filter_upwards [hc, P661.tree_version hN, typ, a6] with y h1 h2 h3 ⟨b1, _⟩
  refine ⟨fun A => ?_, fun A => ?_⟩
  · change Tendsto _ atTop (𝓝 (R.tree Φ y A))
    rw [h2 A]
    exact h1 A
  · have e0 : P1311.start (((R.data Φ).limit y).tree []) = (R.q y).2.1 := by
      change P1311.start (R.tree Φ y []) = _
      rw [h2]
      change P661.limPath _ _ 0 0 + P661.limPath _ _ 0 1 = _
      rw [P661.limPath_start]
      change (R.q y).2.1 * Φ.size ((R.q y).2.2 false) [] * S07.perimeter (Φ.path ((R.q y).2.2 false) []) 0 = _
      rw [(h3.pair false).1.one]
      change (R.q y).2.1 * 1 * 1 = _
      ring
    have e1 : ((R.data Φ).limit y).tree A = R.node Φ A y := h2 A
    unfold Sound
    rw [e0, e1]
    exact ⟨fan_good h3 b1 _ _ _ _, limPath_firm ((h3.pair _).1.regular _)
      (mul_pos b1 (P660.size_pos (h3.pair _).2.1 _ [])) _⟩

/-- **Every node of the limit tree is sound**, for each marked extraction. -/
theorem sound_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {Ω : Type} [MeasurableSpace Ω]
    {p : PrimaryData Ω} (hp : IsMarkedPrimaryExtraction p) : ∀ᵐ ω ∂p.law, ∀ A, Sound (p.limit ω).tree A := by
  have hlab := P872.labels_of_marked hp
  obtain ⟨⟨hP, hf, hD, -⟩, -⟩ := hp
  obtain ⟨t, ht, Y, _, y, ys, yp, yf, ym, yg⟩ := free_sound h1 h3 p.scale (fun j => (hf j).1) hP
  have pp : IsProbabilityMeasure p.law := hD.1
  have mt : Measurable fun ω => (p.limit ω).tree := hD.2.1
  obtain ⟨b1, b2⟩ := P661.borel_node
  have b3 : BorelSpace (Unit ⊕ S12.PrimaryNode) := by
    open S12 in exact inferInstance
  have b4 : SecondCountableTopology (Unit ⊕ S12.PrimaryNode) := inferInstance
  have b5 : BorelSpace S12.PrimaryInput := Pi.borelSpace
  have hfin : ∀ P : ℝ, Measurable fun x : PalmSample => finitePrimary x P (pairAreaUnit P) := fun P =>
    Measurable.of_eval fun a => P505.finitePrimary_measurable P (pairAreaUnit P) a
  refine ae_all_iff.2 fun A => ?_
  have mv : Measurable fun t : S12.PrimaryInput => (P1311.start (t []), part (P661.nodePart (t A))) :=
    (P1311.start_measurable.comp (measurable_pi_apply [])).prodMk
      (part_continuous.measurable.comp (P661.nodePart_continuous.measurable.comp (measurable_pi_apply A)))
  have hS : NullMeasurableSet {t : S12.PrimaryInput | Sound t A} (y.law.map fun ω => (y.limit ω).tree) :=
    ((good_null _).preimage (mv.quasiMeasurePreserving _)).inter
      ((firmly_measurable.preimage mv.snd).nullMeasurableSet)
  have hV0 : ∀ j V, MeasurableSet V → p.law (univ ∩ (fun ω => finitePrimary (p.finite (t j) ω) (p.scale (t j))
      (pairAreaUnit (p.scale (t j)))) ⁻¹' V) ≤
      1 * y.law ((fun ω => finitePrimary (y.finite j ω) (y.scale j) (pairAreaUnit (y.scale j))) ⁻¹' V) := by
    intro j V hV
    have e : y.scale j = p.scale (t j) := by rw [ys]; rfl
    have l1 := (hf (t j)).2.2
    have l2 := (yf j).2
    rw [e] at l2 ⊢
    have m := hfin (p.scale (t j)) hV
    rw [univ_inter, one_mul]
    refine le_of_eq ?_
    have q1 := Measure.map_apply (μ := p.law) (hf (t j)).2.1 m
    have q2 := Measure.map_apply (μ := y.law) (yf j).1 m
    rw [l1] at q1
    rw [l2] at q2
    exact q1.symm.trans q2
  have key := limit_null (μ := p.law) (ν := y.law) (K := 1) (W := univ) (Wj := fun _ => univ)
    (f := fun j ω => finitePrimary (p.finite (t j) ω) (p.scale (t j)) (pairAreaUnit (p.scale (t j))))
    (g := fun j ω => finitePrimary (y.finite j ω) (y.scale j) (pairAreaUnit (y.scale j)))
    (fun j => (hfin _).comp (hf _).2.1) (fun j => (hfin _).comp (yf j).1) mt.aemeasurable ym.aemeasurable
    (fun _ => .univ) ENNReal.one_ne_top
    (hlab.mono fun ω h => tendsto_pi_nhds.2 fun a => (h a).2.2.2.comp ht.tendsto_atTop)
    (yg.mono fun ω h => tendsto_pi_nhds.2 h.1) (.of_forall fun _ _ => .of_forall fun _ => mem_univ _) .univ
    (.of_forall hV0) hS (yg.mono fun ω h => h.2 A)
  exact key.mono fun ω h => h (mem_univ _)

end CriticalFK.P1341
#print axioms CriticalFK.P1341.sound_ae
