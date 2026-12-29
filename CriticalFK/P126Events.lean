import CriticalFK.P126Family
import CriticalFK.P126Haar

/-! U4.6-pullback, pp. 47–48: the two almost sure events for almost every automorphism, and the maps between components. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P126
open CriticalFK.S06 MoT.Anc MoT.S03S2 SmallGammaGeodesics.CC

/-- Joint measurability of a family of continuous maps at random points. -/
theorem meas_at {E Q : Type} [MeasurableSpace E] [MeasurableSpace Q] {C : Set ℂ} {f : E → ℂ → ℂ} (hc : ∀ e, ContinuousOn (f e) C)
    (hf : ∀ z ∈ C, Measurable fun e => f e z) {u : Q → ℂ} (hu : Measurable u) (huC : ∀ q, u q ∈ C) {v : Q → E} (hv : Measurable v) :
    Measurable fun q => f (v q) (u q) := by
  have h := measurable_uncurry_of_continuous_of_measurable (u := fun (z : C) (e : E) => f e z)
    (fun e => (hc e).domRestrict) fun z => hf z z.2
  exact h.comp ((hu.subtype_mk (h := huC)).prodMk hv)

/-- The geometric maps, changed to one fixed map when the image is in another component. -/
theorem default_map {E : Type} [MeasurableSpace E] {U V C' : Window} {f : E → ℂ → ℂ} {c' u : ℂ} (hf : ∀ e, Conf (f e) V U)
    (hfm : ∀ z, Measurable fun e => f e z) (hCV' : C' ≤ V) (hcC' : IsConnected (points C')) (cc' : c' ∈ points C')
    (h1 : ∃ e, MapsTo (f e) (points C') (points (comp U u))) :
    ∃ f' : E → ℂ → ℂ, (∀ e, Conf (f' e) C' (comp U u)) ∧ (∀ z, Measurable fun e => f' e z) ∧
      ∀ e, MapsTo (f e) (points C') (points (comp U u)) → f' e = f e := by
  obtain ⟨e₀, he₀⟩ := h1
  have hmaps : ∀ e, f e c' ∈ points (comp U u) → MapsTo (f e) (points C') (points (comp U u)) := fun e he => by
    have h1 : f e '' points C' ⊆ points (comp U u) := by
      rw [comp_eq he]
      exact ((hcC'.isPreconnected.image _ ((hf e).diff.continuousOn.mono hCV')).subset_connectedComponentIn (mem_image_of_mem _ cc')
        ((image_mono hCV').trans (hf e).maps.image_subset))
    exact fun z hz => h1 (mem_image_of_mem _ hz)
  classical
  refine ⟨fun e => if f e c' ∈ points (comp U u) then f e else f e₀, fun e => ?_, fun z => ?_, fun e he => if_pos (he cc')⟩
  · by_cases he : f e c' ∈ points (comp U u)
    · simp only [he, if_true]; exact ⟨(hf e).diff.mono hCV', (hf e).inj.mono hCV', hmaps e he⟩
    · simp only [he, if_false]; exact ⟨(hf e₀).diff.mono hCV', (hf e₀).inj.mono hCV', he₀⟩
  · have m : MeasurableSet {e | f e c' ∈ points (comp U u)} := (comp U u).isOpen.measurableSet.preimage (hfm c')
    have e1 : (fun e => (if f e c' ∈ points (comp U u) then f e else f e₀) z) = fun e => if f e c' ∈ points (comp U u) then f e z else f e₀ z :=
      funext fun e => by split_ifs <;> rfl
    rw [e1]
    exact Measurable.ite m (hfm z) measurable_const

/-- Two maps of `C` onto `C'` differ by an automorphism of `C`. -/
theorem exists_quot {C C' : Window} {τ a : ℂ → ℂ} (hτ : Conf τ C C') (hτC : τ '' points C = points C') (ha : Conf a C C')
    (haC : a '' points C = points C') :
    ∃ b : ℂ → ℂ, DifferentiableOn ℂ b (points C) ∧ BijOn b (points C) (points C) ∧ ∀ z ∈ points C, τ (b z) = a z := by
  set ψ := Function.invFunOn τ (points C)
  have hψ : ∀ z ∈ points C, ψ (τ z) = z := fun z hz => hτ.inj.leftInvOn_invFunOn hz
  have hψd : DifferentiableOn ℂ ψ (points C') := by
    have := differentiableOn_leftInv (W := points C) C.isOpen hτ.diff hτ.inj hψ
    rwa [hτC] at this
  have hψm : ∀ z ∈ points C', ψ z ∈ points C ∧ τ (ψ z) = z := fun z hz => by
    rw [← hτC] at hz; obtain ⟨w, hw, rfl⟩ := hz; rw [hψ w hw]; exact ⟨hw, rfl⟩
  refine ⟨fun z => ψ (a z), hψd.comp ha.diff ha.maps, ⟨fun z hz => (hψm _ (ha.maps hz)).1, fun z hz w hw e => ha.inj hz hw ?_,
    fun z hz => ?_⟩, fun z hz => (hψm _ (ha.maps hz)).2⟩
  · have := congrArg τ e
    simpa only [(hψm _ (ha.maps hz)).2, (hψm _ (ha.maps hw)).2] using this
  · obtain ⟨w, hw, e⟩ : τ z ∈ a '' points C := by rw [haC]; exact hτ.maps hz
    exact ⟨w, hw, by show ψ (a w) = z; rw [e, hψ z hz]⟩

/-- **The two events**: the parent field with `f' ∘ τ ∘ b` and the child field with `b`, for almost every automorphism `b`. -/
theorem events (hN : NormalizedProxy proxy) (hV : LocalVersion localProxy) {E Ω S : Type} [MeasurableSpace E] [MeasurableSpace Ω]
    [MeasurableSpace S] {ρ : Measure E} {P : Measure Ω} [IsProbabilityMeasure ρ] [IsProbabilityMeasure P] {κ : Measure S}
    [SigmaFinite κ] {C C' W : Window} {c' : ℂ} (cc' : c' ∈ points C') (hcC : IsConnected (points C)) (hcW : IsConnected (points W)) (γ : ℝ)
    {f' : E → ℂ → ℂ} (hf' : ∀ e, Conf (f' e) C' W) (hfm' : ∀ z, Measurable fun e => f' e z) {τ : ℂ → ℂ} (hτ : Conf τ C C')
    {ev : S → ℂ → ℂ} (hev : ∀ s, ConfOnto (ev s) C C) (hevm : ∀ z, Measurable fun s => ev s z)
    {h : Ω → Fld W} (hh : Measurable h) (Hh : LocGFF W (P.map h)) {g : E × Ω → Fld C} (hg : Measurable g)
    (Hg : LocGFF C ((ρ.prod P).map g)) :
    ∀ᵐ ω ∂ρ.prod P,
      (∀ᵐ s ∂κ, InteriorMetric (points W) (localProxy W (h ω.2)) → Cmp (points C) (localProxy C (chg γ C (f' ω.1 ∘ τ ∘ ev s) (h ω.2)))
        (fun x y => localProxy W (h ω.2) ((f' ω.1 ∘ τ ∘ ev s) x) ((f' ω.1 ∘ τ ∘ ev s) y))
          fun x => chargeWeight γ * Real.log ‖deriv (f' ω.1 ∘ τ ∘ ev s) x‖) ∧
      ∀ᵐ s ∂κ, InteriorMetric (points C) (localProxy C (g ω)) → Cmp (points C) (localProxy C (chg γ C (ev s) (g ω)))
        (fun x y => localProxy C (g ω) (ev s x) (ev s y)) fun x => chargeWeight γ * Real.log ‖deriv (ev s) x‖ := by
  classical
  have hm : ∀ z ∈ points C, Measurable fun q : E × S => (f' q.1 ∘ τ ∘ ev q.2) z := fun z hz => by
    have m1 : Measurable ((points C).piecewise τ fun _ => c') :=
      hτ.diff.continuousOn.measurable_piecewise continuousOn_const C.isOpen.measurableSet
    have m2 : Measurable fun q : E × S => τ (ev q.2 z) := by
      have h1 : Measurable fun q : E × S => (points C).piecewise τ (fun _ => c') (ev q.2 z) := m1.comp ((hevm z).comp measurable_snd)
      have h2 : (fun q : E × S => (points C).piecewise τ (fun _ => c') (ev q.2 z)) = fun q : E × S => τ (ev q.2 z) :=
        funext fun q => piecewise_eq_of_mem _ _ _ ((hev q.2).conf.maps hz)
      rwa [h2] at h1
    exact meas_at (fun e => (hf' e).diff.continuousOn) (fun z _ => hfm' z) m2 (fun q => hτ.maps ((hev q.2).conf.maps hz)) measurable_fst
  obtain ⟨M₁, mM₁, hM₁, hM₁'⟩ := as_fam hN hV hcC hcW γ hh Hh (Φ := fun q : E × S => f' q.1 ∘ τ ∘ ev q.2)
    (fun q => (hf' q.1).comp (hτ.comp (hev q.2).conf)) hm
  obtain ⟨M₂, mM₂, hM₂, hM₂'⟩ := as_fam hN hV hcC hcC γ hg Hg (Φ := ev) (fun s => (hev s).conf) fun z _ => hevm z
  have E1 : ∀ᵐ ω ∂ρ.prod P, ∀ᵐ s ∂κ, ((ω.1, s), ω.2) ∈ M₁ := by
    have m : MeasurableSet {x : (E × Ω) × S | ((x.1.1, x.2), x.1.2) ∈ M₁} := by
      refine mM₁.preimage (f := fun x : (E × Ω) × S => ((x.1.1, x.2), x.1.2)) ?_
      exact ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk (measurable_snd.comp measurable_fst)
    refine (Measure.ae_ae_comm (p := fun (ω : E × Ω) s => ((ω.1, s), ω.2) ∈ M₁) m).2 (ae_of_all _ fun s => ?_)
    have m' : MeasurableSet {ω : E × Ω | ((ω.1, s), ω.2) ∈ M₁} :=
      mM₁.preimage (f := fun ω : E × Ω => ((ω.1, s), ω.2)) ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    exact (Measure.ae_prod_iff_ae_ae m').2 (ae_of_all _ fun e => hM₁ (e, s))
  have E2 : ∀ᵐ ω ∂ρ.prod P, ∀ᵐ s ∂κ, (s, ω) ∈ M₂ :=
    (Measure.ae_ae_comm (p := fun (ω : E × Ω) s => (s, ω) ∈ M₂) (mM₂.preimage measurable_swap)).2 (ae_of_all _ hM₂)
  filter_upwards [E1, E2] with ω a1 a2
  exact ⟨a1.mono fun s hs => hM₁' (ω.1, s) ω.2 hs, a2.mono fun s hs => hM₂' s ω hs⟩

end CriticalFK.P126
