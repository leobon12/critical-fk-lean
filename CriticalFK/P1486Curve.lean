import CriticalFK.P1486Web
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! P1486: closed curves which are injective up to the end, and the two sides of a simple closed curve. -/
noncomputable section
open Set Function Topology MoT.Top.Moore
open scoped Classical
namespace CriticalFK.P1486

variable {X : Type*} [TopologicalSpace X]

theorem scc_of_curve (γ : C(unitInterval, X)) (h0 : γ 0 = γ 1) (hi : InjOn γ {t | (t : ℝ) < 1}) :
    IsSCC (range γ) := by
  let f : ℝ → X := fun t => γ (projIcc 0 1 zero_le_one t)
  have hf : Continuous f := γ.continuous.comp continuous_projIcc
  have h01 : f 0 = f (0 + 1) := by simpa [f] using h0
  let F : AddCircle (1 : ℝ) → X := AddCircle.liftIco 1 0 f
  have hF : Continuous F := AddCircle.liftIco_continuous h01 hf.continuousOn
  have hv : ∀ t ∈ Ico (0 : ℝ) 1, F t = f t := fun t ht => AddCircle.liftIco_coe_apply (by simpa using ht)
  have hs : ∀ z : AddCircle (1 : ℝ), ∃ t ∈ Ico (0 : ℝ) 1, (t : AddCircle (1 : ℝ)) = z := by
    intro z
    have := AddCircle.coe_image_Ico_eq (1 : ℝ) 0
    obtain ⟨t, ht, rfl⟩ : z ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Ico 0 (0 + 1) := by rw [this]; trivial
    exact ⟨t, by simpa using ht, rfl⟩
  have hp : ∀ t (ht : t ∈ Ico (0 : ℝ) 1), f t = γ ⟨t, ht.1, ht.2.le⟩ := fun t ht => by
    simp only [f]; rw [projIcc_of_mem zero_le_one ⟨ht.1, ht.2.le⟩]
  have hFi : Injective F := by
    intro a b hab
    obtain ⟨s, hs1, rfl⟩ := hs a
    obtain ⟨t, ht1, rfl⟩ := hs b
    rw [hv s hs1, hv t ht1, hp s hs1, hp t ht1] at hab
    have := congrArg Subtype.val (hi (show (_ : ℝ) < 1 from hs1.2) (show (_ : ℝ) < 1 from ht1.2) hab)
    exact congrArg _ this
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  refine ⟨F ∘ e.symm, hF.comp e.symm.continuous, hFi.comp e.symm.injective, ?_⟩
  rw [e.symm.surjective.range_comp]
  ext z; constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨s, hs1, rfl⟩ := hs a
    rw [hv s hs1, hp s hs1]; exact mem_range_self _
  · rintro ⟨t, rfl⟩
    rcases eq_or_lt_of_le t.2.2 with h | h
    · have : t = 1 := Subtype.ext h
      refine ⟨((0 : ℝ) : AddCircle (1 : ℝ)), ?_⟩
      rw [hv 0 (by simp), hp 0 (by simp), this, ← h0]; rfl
    · exact ⟨((t : ℝ) : AddCircle (1 : ℝ)), by rw [hv _ ⟨t.2.1, h⟩, hp _ ⟨t.2.1, h⟩]⟩

/-- The side of a simple closed curve at a point off the curve. -/
theorem side_facts (h : SphereLike X) {C : Set X} (hC : IsSCC C) {x : X} (hx : x ∉ C) :
    IsOpen (connectedComponentIn Cᶜ x) ∧ IsConnected (connectedComponentIn Cᶜ x) ∧
      frontier (connectedComponentIn Cᶜ x) = C ∧
      closure (connectedComponentIn Cᶜ x) = connectedComponentIn Cᶜ x ∪ C := by
  obtain ⟨⟨h1, h2, -⟩, h3⟩ := MoT.Pf.S01_M4.face_component h hC hx
  refine ⟨h1, h2, h3, ?_⟩
  rw [closure_eq_self_union_frontier, h3]

/-- A curve in a closed set which does not separate does not separate the complement of a component of
its complement: closed discs. -/
theorem off_disc (h : SphereLike X) {C I : Set X} (hC : IsSCC C) (hI : IsOpen I) (hIne : I.Nonempty)
    (hIC : Disjoint I C) (hIc : IsPreconnected I) (hcl : IsClosed (I ∪ C)) {x y : X} (hx : x ∉ I ∪ C)
    (hy : y ∉ I ∪ C) : Off (I ∪ C) x y := by
  obtain ⟨U, V, hU, hV, -, -, hUV, hc⟩ := MoT.Pf.S01_M4.SphereLike.jordan h hC
  have key : ∀ U V : Set X, IsFace U → IsFace V → Disjoint U V → Cᶜ = U ∪ V → (I ∩ U).Nonempty →
      Off (I ∪ C) x y := by
    intro U V hU hV hUV hc hne
    have hIU : I ⊆ U := hIc.subset_left_of_subset_union hU.1 hV.1 hUV
      (hc ▸ fun z hz => disjoint_left.1 hIC hz) hne
    have hUI : U ⊆ I := by
      refine hU.2.1.isPreconnected.subset_left_of_subset_union hI hcl.isOpen_compl
        (disjoint_compl_right.mono_left subset_union_left) (fun z hz => ?_) (by rwa [inter_comm])
      by_cases hz' : z ∈ I
      · exact .inl hz'
      · refine .inr fun h => h.elim hz' fun h => ?_
        exact (hc ▸ (.inl hz : z ∈ U ∪ V) : z ∈ Cᶜ) h
    have hmem : ∀ z, z ∉ I ∪ C → z ∈ V := fun z hz => by
      have : z ∈ Cᶜ := fun h => hz (.inr h)
      rw [hc] at this
      exact this.resolve_left fun h => hz (.inl (hUI h))
    refine off_iff.2 ⟨V, hV.2.1.isPreconnected, hmem x hx, hmem y hy, ?_⟩
    refine disjoint_union_right.2 ⟨(hUV.mono_left hIU).symm, disjoint_left.2 fun z hz hz' => ?_⟩
    exact (hc ▸ (.inr hz : z ∈ U ∪ V) : z ∈ Cᶜ) hz'
  obtain ⟨z, hz⟩ := hIne
  have : z ∈ U ∪ V := hc ▸ disjoint_left.1 hIC hz
  rcases this with h1 | h1
  · exact key U V hU hV hUV hc ⟨z, hz, h1⟩
  · exact key V U hV hU hUV.symm (by rw [hc, union_comm]) ⟨z, hz, h1⟩

end CriticalFK.P1486
