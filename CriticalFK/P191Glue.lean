import CriticalFK.P191Seam
import Mathlib.Topology.Homotopy.Basic

/-! Two homeomorphisms onto the sphere which carry the same closed curve onto one simple loop, and are
close along it, are glued along the loop. The result has the orientation of the first one. -/
noncomputable section
open Set Filter Topology Metric
open scoped Classical unitInterval
namespace CriticalFK.P191
open ST3

/-- A homeomorphism of the sphere which is the identity outside of the interior of a simple loop is
homotopic to the identity. -/
theorem homotopic_of_eq_outside {η : Loop} (hs : η.IsSimple)
    (hi : (OnePoint.infty : ST3.Sphere) ∉ η.trace) (g : ST3.Sphere ≃ₜ ST3.Sphere)
    (hg : ∀ z, z ∉ loopInterior η → g z = z) :
    ContinuousMap.Homotopic (ContinuousMap.id ST3.Sphere) ⟨g, g.continuous⟩ := by
  obtain ⟨G, -, hG2⟩ := exists_frame hs hi
  let E : ST3.Sphere ≃ₜ ST3.Sphere := G.onePointCongr
  have hE (z : ℂ) : E (OnePoint.some z) = OnePoint.some (G z) := rfl
  have hinf : (OnePoint.infty : ST3.Sphere) ∉ loopInterior η := fun h =>
    h (Or.inr (mem_connectedComponentIn hi))
  let f : ST3.Sphere ≃ₜ ST3.Sphere := (E.trans g).trans E.symm
  have hfi : f OnePoint.infty = OnePoint.infty := by
    change E.symm (g (E OnePoint.infty)) = _
    rw [show E OnePoint.infty = OnePoint.infty from rfl, hg _ hinf]; rfl
  have hfo (z : ℂ) (hz : 1 ≤ ‖z‖) : f (OnePoint.some z) = OnePoint.some z := by
    change E.symm (g (E (OnePoint.some z))) = _
    rw [hE, hg _ (fun h => absurd ((hG2 z).1 h) hz.not_gt), ← hE, E.symm_apply_apply]
  have hfn (z : ℂ) : f (OnePoint.some z) ≠ OnePoint.infty := fun h =>
    OnePoint.coe_ne_infty z (f.injective (h.trans hfi.symm))
  -- the straight line homotopy in the frame
  let F : I × ST3.Sphere → ST3.Sphere := fun p => if p.2 = OnePoint.infty then OnePoint.infty else
    OnePoint.some ((1 - (p.1 : ℝ) : ℂ) * P192.planeValue p.2 +
      ((p.1 : ℝ) : ℂ) * P192.planeValue (f p.2))
  have hF (t : I) (z : ℂ) : F (t, OnePoint.some z) = OnePoint.some ((1 - (t : ℝ) : ℂ) * z +
      ((t : ℝ) : ℂ) * P192.planeValue (f (OnePoint.some z))) := by
    simp only [F]
    rw [ite_eq_right (OnePoint.coe_ne_infty z)]; rfl
  have hfar (p : I × ST3.Sphere) (hp : ∀ z : ℂ, p.2 = OnePoint.some z → 1 ≤ ‖z‖) : F p = p.2 := by
    obtain ⟨t, z⟩ := p
    cases z using OnePoint.rec with
    | infty => simp only [F, ite_true]
    | coe z =>
      rw [hF, hfo z (hp z rfl)]
      change OnePoint.some (_ * z + _ * z) = _
      congr 1; ring
  have hcF : Continuous F := by
    refine continuous_iff_continuousAt.2 fun ⟨t, z⟩ => ?_
    cases z using OnePoint.rec with
    | infty =>
      have hU : {p : I × ST3.Sphere | p.2 ∉ OnePoint.some '' closedBall (0 : ℂ) 1} ∈
          𝓝 (t, (OnePoint.infty : ST3.Sphere)) := by
        refine IsOpen.mem_nhds ?_ ?_
        · exact (((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed.isOpen_compl).preimage
            continuous_snd
        · rintro ⟨w, -, hw⟩
          exact OnePoint.coe_ne_infty w hw
      refine continuousAt_snd.congr ?_
      filter_upwards [hU] with p hp
      refine (hfar p fun z hz => ?_).symm
      by_contra hc
      exact hp ⟨z, by rw [mem_closedBall_zero_iff]; exact (not_le.1 hc).le, hz.symm⟩
    | coe z =>
      have hU : {p : I × ST3.Sphere | p.2 ≠ OnePoint.infty} ∈ 𝓝 (t, (OnePoint.some z : ST3.Sphere)) :=
        (isOpen_compl_singleton.preimage continuous_snd).mem_nhds (OnePoint.coe_ne_infty z)
      have h1 : ContinuousAt (fun p : I × ST3.Sphere => P192.planeValue p.2) (t, OnePoint.some z) :=
        ContinuousAt.comp (f := Prod.snd) (P192.planeValue_continuousAt (OnePoint.coe_ne_infty z))
          continuousAt_snd
      have h2 : ContinuousAt (fun p : I × ST3.Sphere => P192.planeValue (f p.2)) (t, OnePoint.some z) :=
        ContinuousAt.comp (f := fun p : I × ST3.Sphere => f p.2)
          (P192.planeValue_continuousAt (hfn z)) (f.continuous.comp continuous_snd).continuousAt
      have h0 : Continuous fun p : I × ST3.Sphere => ((p.1 : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)
      have h3 := OnePoint.continuous_coe.continuousAt.comp
        (((continuous_const (y := (1 : ℂ))).sub h0).continuousAt.mul h1 |>.add (h0.continuousAt.mul h2))
      refine h3.congr ?_
      filter_upwards [hU] with p hp
      simp only [F]
      rw [ite_eq_right hp]; rfl
  have hF0 (z : ST3.Sphere) : F (0, z) = z := by
    cases z using OnePoint.rec with
    | infty => simp only [F, ite_true]
    | coe z => rw [hF]; simp
  have hF1 (z : ST3.Sphere) : F (1, z) = f z := by
    cases z using OnePoint.rec with
    | infty => simp only [F, ite_true]; exact hfi.symm
    | coe z => rw [hF]; simpa using P192.coe_planeValue (hfn z)
  refine ⟨⟨⟨fun p => E (F (p.1, E.symm p.2)), ?_⟩, fun z => ?_, fun z => ?_⟩⟩
  · exact E.continuous.comp (hcF.comp (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd)))
  · change E (F (0, E.symm z)) = z
    rw [hF0, E.apply_symm_apply]
  · change E (F (1, E.symm z)) = g z
    rw [hF1]
    change E (E.symm (g (E (E.symm z)))) = _
    rw [E.apply_symm_apply, E.apply_symm_apply]

/-- **Gluing along a simple loop.** -/
theorem exists_glue {η : Loop} (hs : η.IsSimple) (hi : (OnePoint.infty : ST3.Sphere) ∉ η.trace)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ (X : Type) [TopologicalSpace X] [CompactSpace X]
      (H₀ H₁ : X ≃ₜ ST3.Sphere), (∀ x, H₀ x ∈ η.trace ↔ H₁ x ∈ η.trace) →
      (∀ x, H₀ x ∈ loopInterior η ↔ H₁ x ∈ loopInterior η) →
      (∀ x, H₀ x ∈ η.trace → dist (H₀ x) (H₁ x) < δ) →
      ∃ K : X ≃ₜ ST3.Sphere, (∀ x, H₀ x ∉ loopInterior η → K x = H₀ x) ∧
        (∀ x, H₀ x ∈ loopInterior η ∪ η.trace → dist (K x) (H₁ x) < ε) ∧
        (∀ x, K x ∈ loopInterior η ↔ H₀ x ∈ loopInterior η) ∧
        ContinuousMap.Homotopic ⟨H₀, H₀.continuous⟩ ⟨K, K.continuous⟩ := by
  obtain ⟨δ, hδ, hc⟩ := exists_correction hs hi hε
  refine ⟨δ, hδ, fun X _ _ H₀ H₁ ht hin hd => ?_⟩
  obtain ⟨h, h1, h2, h3⟩ := hc (fun u => H₀ (H₁.symm u)) (H₀.continuous.comp H₁.symm.continuous).continuousOn
    (fun u _ v _ e => H₁.symm.injective (H₀.injective e))
    (by
      ext z
      constructor
      · rintro ⟨u, hu, rfl⟩
        rw [ht, H₁.apply_symm_apply]; exact hu
      · intro hz
        refine ⟨H₁ (H₀.symm z), ?_, ?_⟩
        · rw [← ht, H₀.apply_symm_apply]; exact hz
        · change H₀ (H₁.symm (H₁ _)) = z
          rw [H₁.symm_apply_apply, H₀.apply_symm_apply])
    (fun u hu => by
      have := hd (H₁.symm u) (by rw [ht, H₁.apply_symm_apply]; exact hu)
      rwa [H₁.apply_symm_apply] at this)
  have h1' (x : X) (hx : H₀ x ∈ η.trace) : h (H₁ x) = H₀ x := by
    rw [h1 ((ht x).1 hx)]
    change H₀ (H₁.symm (H₁ x)) = _
    rw [H₁.symm_apply_apply]
  have hdis : Disjoint (loopInterior η) η.trace := Set.disjoint_left.2 fun z hz ht => hz (Or.inl ht)
  have hopen : IsOpen (loopInterior η) :=
    P192.isOpen_jordan_inner.preimage
      ((continuous_const (y := (⟨η, hs, hi⟩ : P192.JordanLoop))).prodMk continuous_id)
  have hclosed : IsClosed (loopInterior η ∪ η.trace) := by
    have : loopInterior η ∪ η.trace = (connectedComponentIn η.traceᶜ OnePoint.infty)ᶜ := by
      ext z
      have h0 : z ∈ connectedComponentIn η.traceᶜ OnePoint.infty → z ∉ η.trace := fun hz =>
        connectedComponentIn_subset _ _ hz
      simp only [loopInterior, mem_union, mem_compl_iff]
      tauto
    rw [this]
    exact ((P170.trace_isClosed η).isOpen_compl.connectedComponentIn).isClosed_compl
  let k : X → ST3.Sphere := fun x => if H₀ x ∈ loopInterior η then h (H₁ x) else H₀ x
  have kin {x : X} (hx : H₀ x ∈ loopInterior η) : k x = h (H₁ x) := ite_eq_left hx
  have kout {x : X} (hx : H₀ x ∉ loopInterior η) : k x = H₀ x := ite_eq_right hx
  have kmem (x : X) : k x ∈ loopInterior η ↔ H₀ x ∈ loopInterior η := by
    by_cases hx : H₀ x ∈ loopInterior η
    · rw [kin hx, h3, ← hin]
    · rw [kout hx]
  have kcont : Continuous k := by
    refine continuous_if (fun x hx => h1' x ?_) (h.continuous.comp H₁.continuous).continuousOn
      H₀.continuous.continuousOn
    have h5 : x ∈ closure (H₀ ⁻¹' loopInterior η) \ interior (H₀ ⁻¹' loopInterior η) := hx
    rw [(hopen.preimage H₀.continuous).interior_eq] at h5
    have h6 : H₀ x ∈ loopInterior η ∪ η.trace :=
      closure_minimal (preimage_mono (f := H₀) subset_union_left) (hclosed.preimage H₀.continuous) h5.1
    exact h6.resolve_left h5.2
  have kinj : Function.Injective k := fun x y e => by
    have hxy : H₀ x ∈ loopInterior η ↔ H₀ y ∈ loopInterior η := by rw [← kmem, ← kmem, e]
    by_cases hx : H₀ x ∈ loopInterior η
    · rw [kin hx, kin (hxy.1 hx)] at e
      exact H₁.injective (h.injective e)
    · rw [kout hx, kout (mt hxy.2 hx)] at e
      exact H₀.injective e
  have ksurj : Function.Surjective k := fun z => by
    by_cases hz : z ∈ loopInterior η
    · refine ⟨H₁.symm (h.symm z), ?_⟩
      have : H₀ (H₁.symm (h.symm z)) ∈ loopInterior η := by
        rw [hin, H₁.apply_symm_apply, ← h3, h.apply_symm_apply]; exact hz
      rw [kin this, H₁.apply_symm_apply, h.apply_symm_apply]
    · refine ⟨H₀.symm z, ?_⟩
      rw [kout (by rwa [H₀.apply_symm_apply]), H₀.apply_symm_apply]
  let K : X ≃ₜ ST3.Sphere := kcont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective k ⟨kinj, ksurj⟩)
  have hK (x : X) : K x = k x := rfl
  refine ⟨K, fun x hx => kout hx, fun x hx => ?_, fun x => kmem x, ?_⟩
  · rw [hK]
    have : k x = h (H₁ x) := by
      rcases hx with hx | hx
      · exact kin hx
      · rw [kout (Set.disjoint_right.1 hdis hx), h1' x hx]
    rw [this]
    exact h2 _
  · have h7 := homotopic_of_eq_outside hs hi (H₀.symm.trans K) fun z hz => by
      change K (H₀.symm z) = z
      rw [hK, kout (by rwa [H₀.apply_symm_apply]), H₀.apply_symm_apply]
    have h8 := h7.comp (ContinuousMap.Homotopic.refl (⟨H₀, H₀.continuous⟩ : C(X, ST3.Sphere)))
    have e : (⟨H₀.symm.trans K, (H₀.symm.trans K).continuous⟩ : C(ST3.Sphere, ST3.Sphere)).comp
        ⟨H₀, H₀.continuous⟩ = ⟨K, K.continuous⟩ := by
      ext x
      change K (H₀.symm (H₀ x)) = K x
      rw [H₀.symm_apply_apply]
    rw [e] at h8
    exact h8

#print axioms exists_glue
end CriticalFK.P191
