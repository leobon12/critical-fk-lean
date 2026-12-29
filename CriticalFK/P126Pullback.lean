import CriticalFK.P126Common
import CriticalFK.P126Events

/-! U4.6-pullback, pp. 47–48: the random automorphism is removed with the Haar measure of the automorphism
group of a component; one common translate serves the parent field and the child field. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P126
open CriticalFK.S06 MoT.Anc MoT.S03S2 SmallGammaGeodesics.CC

/-- The comparison for given components. -/
theorem goal_ae (hN : NormalizedProxy proxy) (hV : LocalVersion localProxy) {E Ω : Type} [MeasurableSpace E] [MeasurableSpace Ω]
    {ρ : Measure E} {P : Measure Ω} [IsProbabilityMeasure ρ] [IsProbabilityMeasure P] {U V : Window} {γ : ℝ} {h : Ω → Fld U}
    {f : E → ℂ → ℂ} {a : E × Ω → ℂ → ℂ} {g : E × Ω → Fld V} (hh : Measurable h) (Hh : LocGFF U (P.map h)) (hf : ∀ e, Conf (f e) V U)
    (hg : Measurable g) (Hg : LocGFF V ((ρ.prod P).map g)) (hgf : ∀ᵐ ω ∂ρ.prod P, g ω = chg γ V (f ω.1 ∘ a ω) (h ω.2))
    (ha : ∀ᵐ ω ∂ρ.prod P, ConfOnto (a ω) V V) (hfm : ∀ z, Measurable fun e => f e z)
    {c c' u : ℂ} (hc : c ∈ points V) (hc' : c' ∈ points V) (hu : u ∈ points U) :
    ∀ᵐ ω ∂ρ.prod P, a ω '' points (comp V c) = points (comp V c') → MapsTo (f ω.1) (points (comp V c')) (points (comp U u)) →
      Goal γ (comp V c) (comp U u) (restrictField (comp V c) (g ω)) (restrictField (comp U u) (h ω.2)) (f ω.1 ∘ a ω) := by
  have hCV : comp V c ≤ V := comp_le V c
  have hCV' : comp V c' ≤ V := comp_le V c'
  have hWU : comp U u ≤ U := comp_le U u
  have hcC : IsConnected (points (comp V c)) := comp_conn hc
  have hcC' : IsConnected (points (comp V c')) := comp_conn hc'
  have hcW : IsConnected (points (comp U u)) := comp_conn hu
  have cc' : c' ∈ points (comp V c') := mem_connectedComponentIn hc'
  have mW := Lib.N2_3R.measurable_restrictField hWU
  have mC := Lib.N2_3R.measurable_restrictField hCV
  generalize comp V c = C at *
  generalize comp V c' = C' at *
  by_cases h0 : ∃ ω, ConfOnto (a ω) V V ∧ a ω '' points C = points C'
  swap
  · filter_upwards [ha] with ω h1 h2 using absurd ⟨ω, h1, h2⟩ h0
  by_cases h1 : ∃ e, MapsTo (f e) (points C') (points (comp U u))
  swap
  · exact ae_of_all _ fun ω _ h2 => absurd ⟨_, h2⟩ h1
  obtain ⟨ω₀, hτ, hτC⟩ := h0
  have hτc : Conf (a ω₀) C C' := ⟨hτ.1.mono hCV, hτ.2.injOn.mono hCV, fun z hz => hτC ▸ mem_image_of_mem _ hz⟩
  obtain ⟨f', hf', hfm', hfe⟩ := default_map hf hfm hCV' hcC' cc' h1
  generalize comp U u = W at *
  obtain ⟨S, mS, κ, ev, hκ, hκ0, hev, hevm, hT⟩ := exists_aut C.isOpen hcC
  have hevC : ∀ s, ConfOnto (ev s) C C := hev
  have H1 : LocGFF W (P.map fun ω => restrictField W (h ω)) := by
    have := loc_rest hWU Hh
    rwa [Measure.map_map mW hh] at this
  have H2 : LocGFF C ((ρ.prod P).map fun ω => restrictField C (g ω)) := by
    have := loc_rest hCV Hg
    rwa [Measure.map_map mC hg] at this
  have E3 : ∀ᵐ ω ∂ρ.prod P, InteriorMetric (points W) (localProxy W (restrictField W (h ω.2))) :=
    Measure.quasiMeasurePreserving_snd.ae (ae_of_ae_map (mW.comp hh).aemeasurable (hV.2.1 W _ H1 hcW))
  have E4 : ∀ᵐ ω ∂ρ.prod P, InteriorMetric (points C) (localProxy C (restrictField C (g ω))) :=
    ae_of_ae_map (mC.comp hg).aemeasurable (hV.2.1 C _ H2 hcC)
  filter_upwards [events hN hV (κ := κ) cc' hcC hcW γ hf' hfm' hτc hevC hevm (mW.comp hh) H1 (mC.comp hg) H2, E3, E4, ha, hgf]
    with ω ⟨a1, a2⟩ a3 a4 a5 a6 hCC hfW
  have haC : Conf (a ω) C C' := ⟨a5.1.mono hCV, a5.2.injOn.mono hCV, fun z hz => hCC ▸ mem_image_of_mem _ hz⟩
  obtain ⟨b, hbd, hbb, hb⟩ := exists_quot hτc hτC haC hCC
  obtain ⟨T, hT1, hT2⟩ := hT b hbd hbb
  have : NeZero κ := ⟨hκ0⟩
  obtain ⟨s, b1, b2⟩ := ((hT2 _ a1).and a2).exists
  have hFV : Conf (f ω.1 ∘ a ω) V U := (hf ω.1).comp a5.conf
  have hFC : Conf (f ω.1 ∘ a ω) C W := ⟨hFV.diff.mono hCV, hFV.inj.mono hCV, hfW.comp haC.maps⟩
  refine goal_of_common (Ψ := f' ω.1 ∘ a ω₀ ∘ ev (T s)) hFC (hevC s) ?_ a4 a3 (fun z hz => ?_) (b1 a3) (b2 a4)
  · rw [a6, rest_chg γ hFV hCV, ← chg_rest γ hFC hWU]
  · have h3 : ev (T s) z = b (ev s z) := hT1 s hz
    show f' ω.1 (a ω₀ (ev (T s) z)) = f ω.1 (a ω (ev s z))
    rw [hfe _ hfW, h3, hb _ ((hevC s).conf.maps hz)]

/-- An automorphism of the window permutes its components. -/
theorem image_comp {V : Window} {a : ℂ → ℂ} (ha : ConfOnto a V V) {z : ℂ} (hz : z ∈ points V) :
    a '' points (comp V z) = points (comp V (a z)) := by
  have m0 : ∀ {w}, w ∈ points V → w ∈ points (comp V w) := fun hw => mem_connectedComponentIn hw
  refine Subset.antisymm ?_ ?_
  · exact (comp_conn hz).isPreconnected.image _ (ha.1.continuousOn.mono (comp_le V z)) |>.subset_connectedComponentIn
      (mem_image_of_mem _ (m0 hz)) ((image_mono (comp_le V z)).trans ha.2.mapsTo.image_subset)
  · set ψ := Function.invFunOn a (points V)
    have hψ : ∀ w ∈ points V, ψ (a w) = w := fun w hw => ha.2.injOn.leftInvOn_invFunOn hw
    have hψc : ContinuousOn ψ (points V) := by
      have := continuousOn_leftInv (W := points V) V.isOpen ha.1 ha.2.injOn hψ
      rwa [ha.2.image_eq] at this
    have h1 : ψ '' points (comp V (a z)) ⊆ points (comp V z) :=
      (comp_conn (ha.2.mapsTo hz)).isPreconnected.image _ (hψc.mono (comp_le V _)) |>.subset_connectedComponentIn
        ⟨a z, m0 (ha.2.mapsTo hz), hψ z hz⟩ (by
          rintro _ ⟨w, hw, rfl⟩; exact ha.2.surjOn.mapsTo_invFunOn (comp_le V _ hw))
    exact fun w hw => ⟨ψ w, h1 (mem_image_of_mem _ hw), ha.2.surjOn.rightInvOn_invFunOn (comp_le V _ hw)⟩

theorem exists_den {V : Window} {z : ℂ} (hz : z ∈ points V) : ∃ i, den i ∈ points V ∧ comp V (den i) = comp V z := by
  obtain ⟨n, hw⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open (comp V z).isOpen ⟨z, mem_connectedComponentIn hz⟩
  exact ⟨n, comp_le V z hw, (comp_eq hw).symm⟩

/-- **U4.6-pullback.** -/
theorem U4_6_pullback_repaired_of (h1 : CriticalFK.S06.D4_6_proxy_repaired) : CriticalFK.S06.U4_6_pullback_repaired := by
  intro E Ω _ _ ρ P _ _ U V γ h f a g hh Hh hf ha hg hgf hfm _
  obtain ⟨hN, -, -, -, -, -, -, hV⟩ := h1
  have G : ∀ᵐ ω ∂ρ.prod P, ∀ n i j l, den i ∈ points V → den j ∈ points V → den l ∈ points U →
      a n ω '' points (comp V (den i)) = points (comp V (den j)) → MapsTo (f n ω.1) (points (comp V (den j))) (points (comp U (den l))) →
      Goal γ (comp V (den i)) (comp U (den l)) (restrictField _ (g n ω)) (restrictField _ (h ω.2)) (f n ω.1 ∘ a n ω) := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun l => ?_
    by_cases hi : den i ∈ points V
    swap; · exact ae_of_all _ fun _ h => absurd h hi
    by_cases hj : den j ∈ points V
    swap; · exact ae_of_all _ fun _ _ h => absurd h hj
    by_cases hl : den l ∈ points U
    swap; · exact ae_of_all _ fun _ _ _ h => absurd h hl
    filter_upwards [goal_ae hN hV hh Hh (hf n) (hg n).1 (hg n).2 (hgf n) (ha n) (hfm n) hi hj hl] with ω hω _ _ _ using hω
  have C1 : ∀ᵐ ω ∂ρ.prod P, ∀ z ∈ points U, InteriorMetric (points (comp U z)) (localProxy (comp U z) (restrictField (comp U z) (h ω.2))) ∧
      ∀ (p : ℝ → ℂ) (a b : ℝ), a ≤ b → ContinuousOn p (Icc a b) → (∀ t ∈ Icc a b, p t ∈ points (comp U z)) →
        length (localProxy U (h ω.2)) p a b = length (localProxy (comp U z) (restrictField (comp U z) (h ω.2))) p a b :=
    Measure.quasiMeasurePreserving_snd.ae (ae_of_ae_map hh.aemeasurable (comp_ae hV Hh))
  have C2 := ae_all_iff.2 fun n => ae_of_ae_map (hg n).1.aemeasurable (comp_ae hV (hg n).2)
  filter_upwards [G, C1, C2, ae_all_iff.2 ha] with ω G C1 C2 A n p
  set F := f n ω.1 ∘ a n ω
  have hF : Conf F V U := (hf n ω.1).comp (A n).conf
  have p0 : p.1 0 ∈ points V := p.2 0 (by simp)
  have a0 : a n ω (p.1 0) ∈ points V := (A n).conf.maps p0
  have f0 : F (p.1 0) ∈ points U := hF.maps p0
  obtain ⟨i, hi, ei⟩ := exists_den p0
  obtain ⟨j, hj, ej⟩ := exists_den a0
  obtain ⟨l, hl, el⟩ := exists_den f0
  have hm : MapsTo (f n ω.1) (points (comp V (a n ω (p.1 0)))) (points (comp U (F (p.1 0)))) := by
    have := ((comp_conn a0).isPreconnected.image _ ((hf n ω.1).diff.continuousOn.mono (comp_le V _))).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn a0)) ((image_mono (comp_le V _)).trans (hf n ω.1).maps.image_subset)
    exact fun z hz => this (mem_image_of_mem _ hz)
  have key := G n i j l hi hj hl (by rw [ei, ej]; exact image_comp (A n) p0) (by rw [ej, el]; exact hm)
  rw [ei, el] at key
  obtain ⟨i1, l1⟩ := C2 n _ p0
  obtain ⟨i2, l2⟩ := C1 _ f0
  have hpC := path_comp p
  have hpc : ContinuousOn p.1 (Icc 0 1) := p.1.continuous.continuousOn
  have hqc : ContinuousOn (F ∘ p.1) (Icc 0 1) := hF.diff.continuousOn.comp hpc p.2
  have hqC : ∀ t ∈ Icc (0 : ℝ) 1, (F ∘ p.1) t ∈ points (comp U (F (p.1 0))) := fun t ht =>
    hm (image_comp (A n) p0 ▸ mem_image_of_mem _ (hpC t ht))
  rw [l2 _ _ _ zero_le_one hqc hqC, weightedLength_eq]
  refine (weighted_of_near (φ := fun z => chargeWeight γ * Real.log ‖deriv F z‖) (isTri_of_interior i1) (isTri_of_interior i2) hpc hpC hqC
    ((cont_logderiv hF _).mono (comp_le V _)) fun t₀ ht₀ ε hε => ?_).trans ?_
  · obtain ⟨σ, hσ, H⟩ := key _ (hpC t₀ ht₀) ε hε
    exact ⟨σ, hσ, fun s t hs hst ht hpS => H _ _ _ hst (hpc.mono (Icc_subset_Icc hs ht)) hpS⟩
  · refine darb_congr (fun s t hs hst ht => ?_) fun t ht => ?_
    · have ss : Icc s t ⊆ Icc 0 1 := Icc_subset_Icc hs ht
      exact (l1 _ _ _ hst (hpc.mono ss) fun u hu => hpC u (ss hu)).symm
    · have hpos : 0 < ‖deriv F (p.1 t)‖ := norm_pos_iff.2 (hF.deriv_ne (p.2 t ht))
      show ENNReal.ofReal _ = ENNReal.ofReal _
      rw [Real.rpow_def_of_pos hpos, mul_comm]

end CriticalFK.P126
