import CriticalFK.P202Dirichlet
import CriticalFK.P202Fibre
import IGBlueprint.Lib.N11_4TgkLog
import IGBlueprint.Lib.N25_1ZeroOnly

/-! P202: the cells of a set which is connected to the boundary are again Dirichlet domains. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric LQGMetric QuantumZipper
open Lib.SphereTopology

namespace CriticalFK.P202
open S10

/-- The plane without a point is not admissible. -/
theorem not_adm_punct {U : Window} {k : ℂ} (h : points U = {k}ᶜ) : ¬ ZBAdmissible U := by
  intro hU
  have hne : (U : Set ℂ).Nonempty := ⟨k + 1, by show k + 1 ∈ points U; rw [h]; simp⟩
  have hA := Lib.N22_1Fin.anch_of_adm hU hne
  apply Lib.N25_3Fin.not_adm_top
  have key : ∀ ρ : ℂ → ℝ, Continuous ρ → HasCompactSupport ρ →
      IsAdmissibleDual ((⊤ : Window) : Set ℂ) (zeroSpace ((⊤ : Window) : Set ℂ)) (testMeasPos ρ) := by
    intro ρ hρ hc
    obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℂ)
    have hfin : IsFiniteMeasure (testMeasPos ρ) := (K3.isGoodMeas_withDensity hρ hc).1
    have hz : ∀ z ∉ tsupport ρ, ρ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
    refine ⟨hfin, ⟨_, hc.isCompact, by simp, ?_⟩, ?_⟩
    · unfold testMeasPos
      rw [withDensity_apply _ (isClosed_tsupport ρ).isOpen_compl.measurableSet]
      refine (setLIntegral_congr_fun (isClosed_tsupport ρ).isOpen_compl.measurableSet
        (g := fun _ => 0) fun z hz' => ?_).trans (by simp)
      show ENNReal.ofReal (ρ z) = 0
      rw [hz z hz', ENNReal.ofReal_zero]
    · have h1 := Lib.N25_3Fin.dual_lt_top hA (hρ.max continuous_const) (fun z => le_max_right (ρ z) 0) (R := R)
        fun z hz' => by rw [hz z fun h => hz' (hR h), max_self]
      have e : (volume.withDensity fun z => ENNReal.ofReal (max (ρ z) 0)) = testMeasPos ρ := by
        unfold testMeasPos
        congr 1
        funext z
        rcases le_total (ρ z) 0 with h | h
        · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
        · rw [max_eq_left h]
      rw [e] at h1
      have hS : testMeasPos ρ (({k} : Finset ℂ) : Set ℂ) = 0 :=
        withDensity_absolutelyContinuous _ _ (({k} : Finset ℂ).finite_toSet.measure_zero volume)
      have h2 := Lib.N25_1.dualNormSq_sdiff_finset (U := univ) isOpen_univ {k} hS
      have h3 : (univ : Set ℂ) \ (({k} : Finset ℂ) : Set ℂ) = (U : Set ℂ) := by
        show _ = points U
        rw [h]; ext z; simp
      rw [h3] at h2
      have h4 : dualNormSq (univ : Set ℂ) (zeroSpace univ) (testMeasPos ρ) < ⊤ := by rw [← h2]; exact h1
      exact h4
  exact fun φ => ⟨key φ φ.continuous φ.hasCompactSupport, key (fun z => -φ z) φ.continuous.neg φ.hasCompactSupport.neg⟩

/-- An open connected set of the sphere without its pole is connected. -/
theorem pole_punct {V : Set Sph} (hV : IsOpen V) (hc : IsPreconnected V) (a : ℂ) : IsPreconnected (V \ {pole}) := by
  have h1 := Lib.N11_4Tgk.open_punct ((toPole a).isOpenMap _ hV) (hc.image _ (toPole a).continuous.continuousOn) 0
  have h2 := h1.image _ (toPole a).symm.continuous.continuousOn
  have e : (toPole a).symm '' (toPole a '' V \ {pt 0}) = V \ {pole} := by
    have : (toPole a) pole = pt 0 := by
      simp [toPole, invertHomeo, Homeomorph.onePointCongr, pole, pt]
      rfl
    rw [← this, image_sdiff (toPole a).symm.injective, image_image, image_singleton]
    simp
  rwa [e] at h2

theorem dirichlet_of_component {F : Set Sph} (hF : IsClosed F) (hFc : IsConnected F) (hFn : F.Nontrivial) {K : Set ℂ}
    (hK : ∀ z, pt z ∈ F ↔ z ∈ K) {C : Window} {z0 : ℂ} (hz0 : z0 ∉ K) (hC : points C = connectedComponentIn Kᶜ z0)
    (hb : Bornology.IsBounded (points C) ∨ pole ∉ F) : IsDirichletDomain C := by
  set V := connectedComponentIn Fᶜ (pt z0) with hVdef
  have hz : pt z0 ∈ Fᶜ := fun h => hz0 ((hK z0).1 h)
  have hVc : IsComp Fᶜ V := ⟨pt z0, hz, rfl⟩
  have hR := isRegion_of_isComp hF.isOpen_compl hVc
  have hzV : pt z0 ∈ V := mem_connectedComponentIn hz
  have h1 : onSphere C ⊆ V := by
    have hc : IsPreconnected (onSphere C) := by
      unfold onSphere
      rw [hC]
      exact isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn
    refine hc.subset_connectedComponentIn ⟨z0, by rw [hC]; exact mem_connectedComponentIn hz0, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩ h
    rw [hC] at hw
    exact connectedComponentIn_subset _ _ hw ((hK w).1 h)
  have h2 : V \ {pole} ⊆ onSphere C := by
    have hc := pole_punct hR.1 hR.2.isPreconnected 0
    have hp : pt ⁻¹' (V \ {pole}) ⊆ points C := by
      rw [hC]
      refine IsPreconnected.subset_connectedComponentIn ?_ ⟨hzV, OnePoint.coe_ne_infty _⟩ ?_
      · refine (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 ?_
        show IsPreconnected (pt '' (pt ⁻¹' (V \ {pole})))
        rwa [image_preimage_eq_of_subset]
        rintro v ⟨-, hv⟩
        induction v using OnePoint.rec with
        | infty => exact absurd rfl hv
        | coe w => exact ⟨w, rfl⟩
      · intro w hw hwK
        exact connectedComponentIn_subset _ _ hw.1 ((hK w).2 hwK)
    rintro v hv
    induction v using OnePoint.rec with
    | infty => exact absurd rfl hv.2
    | coe w => exact ⟨w, hp hv, rfl⟩
  have hcc := isConnected_compl_of_isComp hF hFc hVc
  have hn : (Vᶜ).Nontrivial := hFn.mono fun v hv h => connectedComponentIn_subset _ _ h hv
  obtain ⟨f, hf⟩ := exists_uniformization hR hcc hn
  have hpC : pole ∉ onSphere C := by rintro ⟨_, _, h⟩; exact OnePoint.coe_ne_infty _ h
  by_cases hp : pole ∈ V
  · right
    refine ⟨f, ?_⟩
    have e : onSphere C ∪ {pole} = V := by
      refine Subset.antisymm (union_subset h1 (singleton_subset_iff.2 hp)) fun v hv => ?_
      by_cases h : v = pole
      · exact Or.inr h
      · exact Or.inl (h2 ⟨hv, h⟩)
    rwa [e]
  · left
    have e : onSphere C = V := Subset.antisymm h1 fun v hv => h2 ⟨hv, fun h => hp (h ▸ hv)⟩
    refine ⟨⟨f, by rwa [e]⟩, ?_⟩
    rcases hb with hb | hb
    · exact hb
    -- the component of the pole contains a neighbourhood of infinity
    set V' := connectedComponentIn Fᶜ pole with hV'
    have hV'o : IsOpen V' := (isRegion_of_isComp hF.isOpen_compl ⟨pole, hb, rfl⟩).1
    have hpV : pole ∈ V' := mem_connectedComponentIn hb
    have hk := ((OnePoint.isOpen_iff_of_mem hpV).1 hV'o).2
    refine hk.isBounded.subset fun w hw hwV => hp ?_
    have h3 : pt w ∈ V := h1 ⟨w, hw, rfl⟩
    have h4 : connectedComponentIn Fᶜ (pt z0) = connectedComponentIn Fᶜ pole :=
      (connectedComponentIn_eq h3).trans (connectedComponentIn_eq hwV).symm
    rw [hVdef, h4]
    exact hpV

theorem bounded_compl {U : Window} (h : ∃ f, IsUniformization f disc (onSphere U ∪ {pole})) :
    Bornology.IsBounded (points U)ᶜ := by
  obtain ⟨f, -, hR, -⟩ := h
  have hk := ((OnePoint.isOpen_iff_of_mem (Or.inr rfl : pole ∈ onSphere U ∪ {pole})).1 hR.1).2
  refine hk.isBounded.subset fun w hw hwV => ?_
  rcases hwV with ⟨u, hu, h⟩ | h
  · exact hw (pt_inj h ▸ hu)
  · exact OnePoint.coe_ne_infty _ h

theorem closure_pt {K : Set ℂ} (hKc : IsClosed K) (hb : ¬ Bornology.IsBounded K) :
    closure (pt '' K) = pt '' K ∪ {pole} := by
  refine Subset.antisymm (closure_minimal subset_union_left ?_) (union_subset subset_closure ?_)
  · rw [← isOpen_compl_iff, OnePoint.isOpen_iff_of_notMem (by simp [pole])]
    convert hKc.isOpen_compl using 1
    ext w
    simp [pt, pole]
  · rintro _ rfl
    rw [_root_.mem_closure_iff]
    intro O hO hp
    by_contra h
    apply hb
    have h2 := ((OnePoint.isOpen_iff_of_mem hp).1 hO).2
    refine h2.isBounded.subset fun w hw hwO => h ⟨pt w, hwO, w, hw, rfl⟩

/-- **The cells are Dirichlet domains.** -/
theorem dirichlet_cell {U : Window} (hU : IsDirichletDomain U) {A : Layer} (hA : IsConnected (A.trace ∪ (points U)ᶜ))
    (hT : Bornology.IsBounded A.trace) {i : ℕ} (hi : CellIndex U A i) : IsDirichletDomain (cell U A i) := by
  set K := A.trace ∪ (points U)ᶜ with hK
  have hKc : IsClosed K := A.closed.isClosed.union U.isOpen.isClosed_compl
  have e : Kᶜ = points U \ A.trace := by
    rw [hK, compl_union, compl_compl, inter_comm]; rfl
  have hC : points (cell U A i) = connectedComponentIn Kᶜ (rationalPoint i) := by rw [e, points_cell hi]
  have hz : rationalPoint i ∉ K := by
    have := hi.1; rwa [← e] at this
  have hptK : IsConnected (pt '' K) := hA.image _ OnePoint.continuous_coe.continuousOn
  obtain ⟨u, hu⟩ := (ne_univ_iff_exists_notMem _).1 (ne_univ_of_dirichlet hU)
  by_cases hb : Bornology.IsBounded K
  · have hKk : IsCompact K := isCompact_of_isClosed_isBounded hKc hb
    refine dirichlet_of_component (F := pt '' K) (hKk.image OnePoint.continuous_coe).isClosed hptK ?_
      (fun z => ⟨fun ⟨w, hw, h⟩ => pt_inj h ▸ hw, fun h => ⟨z, h, rfl⟩⟩) hz hC (Or.inr ?_)
    · have hKn : K.Nontrivial := by
        by_contra hn
        have hs := not_nontrivial_iff.1 hn
        refine not_adm_punct (U := U) (k := u) ?_ (admissible_of_dirichlet hU)
        ext w
        constructor
        · rintro hw rfl; exact hu hw
        · intro hw
          by_contra h
          exact hw (hs (Or.inr h) (Or.inr hu))
      exact hKn.image fun _ _ h => pt_inj h
    · rintro ⟨_, _, h⟩; exact OnePoint.coe_ne_infty _ h
  · have hUb : Bornology.IsBounded (points U) := by
      rcases hU with h | h
      · exact h.2
      · exact absurd (hT.union (bounded_compl h)) hb
    have hcl := closure_pt hKc hb
    refine dirichlet_of_component (F := closure (pt '' K)) isClosed_closure hptK.closure ?_ (fun z => ?_) hz hC
      (Or.inl (hUb.subset (cell_le' U A i)))
    · rw [hcl]
      exact ⟨pt u, Or.inl ⟨u, Or.inr hu, rfl⟩, pole, Or.inr rfl, OnePoint.coe_ne_infty _⟩
    · rw [hcl]
      constructor
      · rintro (⟨w, hw, h⟩ | h)
        · exact pt_inj h ▸ hw
        · exact absurd h (OnePoint.coe_ne_infty _)
      · exact fun h => Or.inl ⟨z, h, rfl⟩

end CriticalFK.P202
