import CriticalFK.S49DefsTree
import CriticalFK.P192JordanBase
import CriticalFK.P266Geometry
import CriticalFK.P230Valid
import IGBlueprint.Lib.N7_4FreeLeft
import IGBlueprint.Lib.N53_1FinETop
import MoT.S12E2
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! P611, part 2: simple loops through ∞, and the loop which runs along the real line. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P611
open ST3 (LoopCollection Loop Occurrence occurrenceLoop LoopCircle ParametrizedLoop NonconstantLoop)
open S49 (flat LoopsBy WithEdge withEdge)

variable {L L' : Loop}

theorem trace_closed (L : Loop) : IsClosed L.trace := (isCompact_range (Quot.out L : ParametrizedLoop).continuous).isClosed

instance : Nontrivial LoopCircle := by
  refine ⟨((0 : ℝ) : AddCircle (1 : ℝ)), ((1/2 : ℝ) : AddCircle (1 : ℝ)), fun h => ?_⟩
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (by norm_num) (by norm_num)).mp h
  norm_num at this

/-- ∞ is not isolated in a simple loop. -/
theorem in_closed (h : L.IsSimple) {C : Set Sph} (hC : IsClosed C) (hs : flat L.trace ⊆ flat C) : L.trace ⊆ C := by
  intro z hz
  induction z using OnePoint.rec with
  | coe z => exact hs hz
  | infty =>
    obtain ⟨η, rfl, hi⟩ := h
    rw [ST3.trace_loopOf] at hz hs
    obtain ⟨t, ht⟩ := hz
    have h1 : Tendsto η (𝓝[≠] t) (𝓝 (η t)) := (η.continuous.tendsto t).mono_left nhdsWithin_le_nhds
    rw [← ht]
    refine hC.mem_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have h2 : η u ≠ pole := fun h => hu (hi (h.trans ht.symm))
    have h3 : ∀ q : Sph, q ≠ pole → q ∈ range η → q ∈ C := by
      intro q hq hr
      induction q using OnePoint.rec with
      | infty => exact absurd rfl hq
      | coe q => exact hs hr
    exact h3 _ h2 ⟨u, rfl⟩

theorem flat_nonempty (h : L.IsSimple) : (flat L.trace).Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty] at hn
  have h1 := in_closed h isClosed_empty (by rw [hn]; exact empty_subset _)
  obtain ⟨η, rfl, -⟩ := h
  rw [ST3.trace_loopOf] at h1
  exact h1 ⟨0, rfl⟩

theorem pole_compact (h : L.IsSimple) : pole ∉ L.trace ↔ IsCompact (flat L.trace) := by
  constructor
  · intro hp
    have e : pt '' flat L.trace = L.trace := by
      refine image_preimage_eq_of_subset fun z hz => ?_
      induction z using OnePoint.rec with
      | infty => exact absurd hz hp
      | coe z => exact ⟨z, rfl⟩
    exact (OnePoint.isClosed_image_coe.1 (e.symm ▸ trace_closed L)).2
  · intro hc hp
    have h1 : IsClosed (pt '' flat L.trace) := (hc.image OnePoint.continuous_coe).isClosed
    have h2 := in_closed h h1 (fun z hz => ⟨z, hz, rfl⟩) hp
    obtain ⟨z, -, e⟩ := h2
    exact OnePoint.coe_ne_infty z e

/-- A homeomorphism of plane sets which carries one simple loop to another keeps the relation to ∞. -/
theorem pole_transfer (h : L.IsSimple) (h' : L'.IsSimple) {A A' : Set ℂ} {φ ψ : ℂ → ℂ} (hA : flat L.trace ⊆ A) (hφ : ContinuousOn φ A)
    (hA' : flat L'.trace ⊆ A') (hψ : ContinuousOn ψ A') (hl : LeftInvOn ψ φ A) (e : flat L'.trace = φ '' flat L.trace) :
    pole ∈ L.trace ↔ pole ∈ L'.trace := by
  rw [← not_iff_not, pole_compact h, pole_compact h', e]
  refine ⟨fun hc => hc.image_of_continuousOn (hφ.mono hA), fun hc => ?_⟩
  have h1 := hc.image_of_continuousOn (hψ.mono (e ▸ hA'))
  rwa [← image_comp, (show EqOn (ψ ∘ φ) id (flat L.trace) from fun z hz => hl (hA hz)).image_eq, image_id] at h1

/-! ## The real line as a loop -/

theorem edge_range : range (OnePoint.map (fun r : ℝ => (r : ℂ)) : OnePoint ℝ → Sph) = frontier half := by
  ext z
  constructor
  · rintro ⟨r, rfl⟩
    rw [Lib.N7_4.frontier_half_eq]
    constructor
    · induction r using OnePoint.rec with
      | infty => exact Lib.N1_1.pole_mem_closure_half
      | coe r => exact Lib.N9_8.realPt_mem_closure_half r
    · induction r using OnePoint.rec with
      | infty => exact S12E2.pole_not_half
      | coe r => exact S12E2.real_not_half r
  · intro hz
    rcases Lib.N53_1Fin.closure_half_cases (frontier_subset_closure hz) with h | rfl | ⟨r, rfl⟩
    · rw [Lib.N7_4.frontier_half_eq] at hz; exact absurd h hz.2
    · exact ⟨OnePoint.infty, rfl⟩
    · exact ⟨(r : OnePoint ℝ), rfl⟩

theorem edge_cont : Continuous (OnePoint.map (fun r : ℝ => (r : ℂ)) : OnePoint ℝ → Sph) := by
  refine OnePoint.continuous_map Complex.continuous_ofReal ?_
  rw [coclosedCompact_eq_cocompact, coclosedCompact_eq_cocompact]
  exact Complex.isometry_ofReal.isClosedEmbedding.tendsto_cocompact

theorem edge_inj : Function.Injective (OnePoint.map (fun r : ℝ => (r : ℂ)) : OnePoint ℝ → Sph) := by
  intro a b h
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => rfl
    | coe b => exact absurd h.symm (OnePoint.coe_ne_infty (b : ℂ))
  | coe a =>
    induction b using OnePoint.rec with
    | infty => exact absurd h (OnePoint.coe_ne_infty (a : ℂ))
    | coe b => rw [Complex.ofReal_injective (OnePoint.coe_injective h)]

theorem exists_circle : Nonempty (LoopCircle ≃ₜ OnePoint ℝ) := by
  have h : Module.finrank ℝ ℝ + 1 = Fintype.card (Fin 2) := by simp
  let e1 : OnePoint ℝ ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := onePointEquivSphereOfFinrankEq h
  let e2 : Metric.sphere (0 : ℂ) 1 ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by simp
  exact ⟨P192.circleEquiv.trans (e2.trans e1.symm)⟩

/-- The boundary of the half-plane is a simple loop. -/
theorem exists_edge : ∃ L : Loop, L.IsSimple ∧ L.trace = frontier half := by
  obtain ⟨e⟩ := exists_circle
  let η : ParametrizedLoop := ⟨fun t => OnePoint.map (fun r : ℝ => (r : ℂ)) (e t), edge_cont.comp e.continuous⟩
  refine ⟨ST3.loopOf η, ⟨η, rfl, edge_inj.comp e.injective⟩, ?_⟩
  rw [ST3.trace_loopOf, ← edge_range]
  exact e.surjective.range_comp (OnePoint.map (fun r : ℝ => (r : ℂ)) : OnePoint ℝ → Sph)

/-- One more loop. -/
theorem exists_add (Γ : LoopCollection) (a : NonconstantLoop) : ∃ Δ : LoopCollection, ∃ b : Option (Occurrence Γ) ≃ Occurrence Δ,
    (∀ i, occurrenceLoop (b (some i)) = occurrenceLoop i) ∧ occurrenceLoop (b none) = a.1 := by
  let Δ : LoopCollection :=
    { multiplicity := fun c => Γ.multiplicity c + if c = a then 1 else 0
      locallyFinite := fun ε hε => ((Γ.locallyFinite ε hε).union (finite_singleton a)).subset fun c hc => by
        by_cases h : c = a
        · exact Or.inr h
        · refine Or.inl ⟨hc.1, ?_⟩
          have := hc.2
          simpa [h] using this }
  let f : Option (Occurrence Γ) → Occurrence Δ
    | none => ⟨(a, Γ.multiplicity a), by simp [Δ]⟩
    | some i => ⟨i.1, i.2.trans_le (Nat.le_add_right _ _)⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro (_ | i) (_ | j) h
      · rfl
      · have h1 : (a, Γ.multiplicity a) = j.1 := congrArg Subtype.val h
        have h2 := j.2
        rw [← h1] at h2; exact absurd h2 (lt_irrefl _)
      · have h1 : i.1 = (a, Γ.multiplicity a) := congrArg Subtype.val h
        have h2 := i.2
        rw [h1] at h2; exact absurd h2 (lt_irrefl _)
      · have h1 : (f (some i)).1 = (f (some j)).1 := by rw [h]
        exact congrArg some (Subtype.ext h1)
    · rintro ⟨⟨c, n⟩, hn⟩
      by_cases h : n < Γ.multiplicity c
      · exact ⟨some ⟨(c, n), h⟩, rfl⟩
      · have hn' : n < Γ.multiplicity c + if c = a then 1 else 0 := hn
        by_cases hc : c = a
        · subst hc
          rw [ite_eq_left rfl] at hn'
          obtain rfl : n = Γ.multiplicity c := by omega
          exact ⟨none, rfl⟩
        · rw [ite_eq_right hc] at hn'; omega
  exact ⟨Δ, Equiv.ofBijective f hf, fun i => rfl, rfl⟩

theorem withEdge_spec (Γ : LoopCollection) : WithEdge Γ (withEdge Γ) := by
  refine Classical.epsilon_spec (p := WithEdge Γ) ?_
  obtain ⟨L, ⟨η, rfl, hi⟩, ht⟩ := exists_edge
  obtain ⟨Δ, b, h1, h2⟩ := exists_add Γ ⟨ST3.loopOf η, P266.simple_diameter hi⟩
  exact ⟨Δ, b, h1, h2 ▸ ⟨η, rfl, hi⟩, h2 ▸ ht⟩

/-- The boundary is added in every chart in the same way. -/
theorem withEdge_dil {Γ Δ : LoopCollection} {a : ℝ} (ha : 0 < a) (h : LoopsBy (dilation a) univ univ Γ Δ) :
    LoopsBy (dilation a) univ univ (withEdge Γ) (withEdge Δ) := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨g, g1, g2, g3⟩ := withEdge_spec Γ
  obtain ⟨k, k1, k2, k3⟩ := withEdge_spec Δ
  let b' : Occurrence Δ ≃ Occurrence Γ := b.trans (Equiv.subtypeUnivEquiv fun i => subset_univ _)
  let B : Occurrence (withEdge Δ) ≃ Occurrence (withEdge Γ) := k.symm.trans ((Equiv.optionCongr b').trans g)
  refine ⟨B.trans (Equiv.subtypeUnivEquiv fun i => subset_univ _).symm, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := k.surjective i
  show _ ∧ _ ∧ (occurrenceLoop (g (Equiv.optionCongr b' (k.symm (k j))))).trace = _
  rw [k.symm_apply_apply]
  rcases j with _ | j
  · refine ⟨k2, subset_univ _, ?_⟩
    show (occurrenceLoop (g none)).trace = _
    rw [g3, k3]
    have hd : ∀ {a : ℝ}, 0 < a → MapsTo (dilation a) (frontier half) (frontier half) := fun {a} ha => by
      rw [← edge_range]
      rintro _ ⟨r, rfl⟩
      refine ⟨OnePoint.map (fun r : ℝ => a * r) r, ?_⟩
      induction r using OnePoint.rec with
      | infty => rfl
      | coe r => show pt ((a * r : ℝ) : ℂ) = pt ((a : ℂ) * (r : ℂ)); push_cast; rfl
    refine Subset.antisymm (fun z hz => ⟨dilation a⁻¹ z, hd (inv_pos.2 ha) hz, ?_⟩) (hd ha).image_subset
    induction z using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show pt ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z)) = pt z
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]
  · obtain ⟨h1, -, h3⟩ := hb j
    refine ⟨k1 j ▸ h1, subset_univ _, ?_⟩
    show (occurrenceLoop (g (some (b' j)))).trace = _
    rw [g1, k1]; exact h3

end CriticalFK.P611
