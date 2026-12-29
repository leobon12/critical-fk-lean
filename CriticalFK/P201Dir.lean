import CriticalFK.P201Conn
import CriticalFK.P201Disk
import CriticalFK.P202Cells
import MoT.S05M7B

/-! P201: the windows which are Dirichlet domains form a Borel set. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace IGBlueprint CriticalFK.S10
open scoped Classical

namespace CriticalFK.P201

/-- An open set of a connected space with connected frontier has a connected complement. -/
theorem compl_of_frontier {X : Type} [TopologicalSpace X] [PreconnectedSpace X] {U : Set X} (hU : IsOpen U)
    (hne : U.Nonempty) (hF : IsPreconnected (frontier U)) : IsPreconnected Uᶜ := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed hU.isClosed_compl]
  have key : ∀ K F : Set X, IsClosed K → IsClosed F → Uᶜ ⊆ K ∪ F → Disjoint K F → frontier U ⊆ K →
      Uᶜ ⊆ K := by
    intro K F hK hF' hc hd hfr
    have e : F ∩ Uᶜ = interior Uᶜ ∩ Kᶜ := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩
        have h3 : x ∉ K := fun h => hd.le_bot ⟨h, h1⟩
        refine ⟨by_contra fun h4 => h3 (hfr ?_), h3⟩
        rw [← frontier_compl]; exact ⟨subset_closure h2, h4⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(hc (interior_subset h1)).resolve_left h2, interior_subset h1⟩
    have hcl : IsClopen (F ∩ Uᶜ) := ⟨hF'.inter hU.isClosed_compl, by
      rw [e]; exact isOpen_interior.inter hK.isOpen_compl⟩
    rcases isClopen_iff.1 hcl with h | h
    · intro x hx
      refine (hc hx).resolve_right fun h' => ?_
      have : x ∈ F ∩ Uᶜ := ⟨h', hx⟩
      rw [h] at this; exact this
    · obtain ⟨x, hx⟩ := hne
      have : x ∈ F ∩ Uᶜ := h ▸ mem_univ x
      exact absurd hx this.2
  intro K F hK hF' hc hd
  have hfU : frontier U ⊆ Uᶜ := by
    rw [hU.frontier_eq]; exact fun x hx => hx.2
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_frontier).1 hF K F hK hF'
    (hfU.trans hc) hd with h | h
  · exact Or.inl (key K F hK hF' hc hd h)
  · exact Or.inr (key F K hF' hK (by rwa [union_comm]) hd.symm h)

/-- The complement of a conformal image of the disc in the sphere is connected. -/
theorem compl_conn {f : SphereMap} {V : Region} (hf : IsUniformization f disc V) (hne : (V)ᶜ.Nonempty) :
    IsConnected Vᶜ := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨M, hM, hg⟩ := MoT.S05M7.move (MoT.S05M7.disc_half hf) x
  have hp : pole ∉ M '' V := by
    rintro ⟨y, hy, e⟩
    exact hx (M.injective (hM.trans e.symm) ▸ hy)
  have h1 := compl_of_frontier hg.2.1.1 hg.2.1.2.nonempty (MoT.S05M7.frontier_preconnected hg hp)
  rw [← image_compl_eq M.bijective] at h1
  exact ⟨⟨x, hx⟩, M.isPreconnected_image.1 h1⟩

theorem mem_onSphere {U : Window} {z : ℂ} : pt z ∈ onSphere U ↔ z ∈ points U :=
  ⟨fun ⟨w, hw, e⟩ => OnePoint.coe_injective e ▸ hw, fun h => ⟨z, h, rfl⟩⟩

theorem pole_onSphere (U : Window) : pole ∉ onSphere U := by
  rintro ⟨w, -, e⟩; exact OnePoint.coe_ne_infty w e

theorem conn_of_unif {U : Window} {f : SphereMap} (hf : IsUniformization f disc (onSphere U)) :
    IsConnected (points U) := by
  have h := hf.2.1.2
  exact ⟨h.nonempty.of_image, (OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isPreconnected_image).1
    h.isPreconnected⟩

/-- Bounded Dirichlet domains in topological words. -/
theorem dirichlet_iff1 {U : Window} : ((∃ f, IsUniformization f disc (onSphere U)) ∧
    Bornology.IsBounded (points U)) ↔
    IsConnected (points U) ∧ Bornology.IsBounded (points U) ∧ IsConnected (points U)ᶜ := by
  constructor
  · rintro ⟨⟨f, hf⟩, hb⟩
    refine ⟨conn_of_unif hf, hb, (connected_iff (O := U) hb).2 ?_⟩
    rintro ⟨s, h1, h2⟩
    have hc := compl_conn hf ⟨pole, pole_onSphere U⟩
    have hopen : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
    have hK : IsClosed (pt '' closure (fu s : Set ℂ)) :=
      ((Metric.isCompact_of_isClosed_isBounded isClosed_closure (fu_bdd s).closure).image
        hopen.continuous).isClosed
    obtain ⟨z, hz, hz'⟩ := not_subset.1 h2
    obtain ⟨v, hv, ⟨w, hw, rfl⟩, hv2⟩ := hc.isPreconnected (pt '' (fu s : Set ℂ)) (pt '' closure (fu s : Set ℂ))ᶜ
      (hopen.isOpenMap _ (fu s).isOpen) hK.isOpen_compl (fun y hy => by
        by_cases h : y ∈ pt '' closure (fu s : Set ℂ)
        · obtain ⟨w, hw, rfl⟩ := h
          left
          refine ⟨w, by_contra fun h' => hy (mem_onSphere.2 (h1 ⟨hw, ?_⟩)), rfl⟩
          rwa [(fu s).isOpen.interior_eq]
        · exact Or.inr h) ⟨pt z, fun h => hz' (mem_onSphere.1 h), ⟨z, hz, rfl⟩⟩
        ⟨pole, pole_onSphere U, fun ⟨w, _, e⟩ => OnePoint.coe_ne_infty w e⟩
    exact hv2 ⟨w, subset_closure hw, rfl⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨uniformize h2 h1 h3, h2⟩

theorem ext_compl (U : Window) : (onSphere U ∪ {pole})ᶜ = pt '' (points U)ᶜ := by
  ext x
  induction x using OnePoint.rec with
  | infty => exact ⟨fun h => absurd (Or.inr rfl) h, fun ⟨w, _, e⟩ => absurd e (OnePoint.coe_ne_infty w)⟩
  | coe z =>
    constructor
    · intro h; exact ⟨z, fun h' => h (Or.inl ⟨z, h', rfl⟩), rfl⟩
    · rintro ⟨w, hw, e⟩ (h | h)
      · exact hw (OnePoint.coe_injective e ▸ mem_onSphere.1 h)
      · exact OnePoint.coe_ne_infty z h

/-- Exterior Dirichlet domains in topological words. -/
theorem dirichlet_iff2 {U : Window} : (∃ f, IsUniformization f disc (onSphere U ∪ {pole})) ↔
    IsConnected (points U) ∧ (Bornology.IsBounded (points U)ᶜ ∧ IsConnected (points U)ᶜ) ∧
      (points U)ᶜ.Nontrivial := by
  have hopen : IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  constructor
  · rintro ⟨f, hf⟩
    have hD : IsDirichletDomain U := Or.inr ⟨f, hf⟩
    have hb := P202.bounded_compl ⟨f, hf⟩
    have hne : (points U)ᶜ.Nonempty := nonempty_compl.2 (P202.ne_univ_of_dirichlet hD)
    have h1 := compl_conn hf (by rw [ext_compl]; exact hne.image _)
    rw [ext_compl] at h1
    have h2 : IsConnected (points U)ᶜ := ⟨hne, hopen.isEmbedding.isInducing.isPreconnected_image.1 h1.isPreconnected⟩
    refine ⟨⟨?_, ?_⟩, ⟨hb, h2⟩, ?_⟩
    · by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h, compl_empty] at hb
      exact NormedSpace.unbounded_univ ℝ ℂ hb
    · have h3 := P202.pole_punct hf.2.1.1 hf.2.1.2.isPreconnected 0
      have e : (onSphere U ∪ {pole}) \ {pole} = onSphere U := by
        ext x
        exact ⟨fun h => h.1.resolve_right h.2, fun h => ⟨Or.inl h, fun h' => pole_onSphere U (h' ▸ h)⟩⟩
      rw [e] at h3
      exact hopen.isEmbedding.isInducing.isPreconnected_image.1 h3
    · by_contra h
      rw [not_nontrivial_iff] at h
      obtain ⟨k, hk⟩ := hne
      have e : points U = {k}ᶜ := by
        rw [← h.eq_singleton_of_mem hk, compl_compl]
      exact P202.not_adm_punct e (P202.admissible_of_dirichlet hD)
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    refine P202.exists_uniformization ⟨?_, ?_⟩ ?_ ?_
    · have : (onSphere U ∪ {pole}) = (pt '' (points U)ᶜ)ᶜ := by rw [← ext_compl, compl_compl]
      rw [this]
      exact ((Metric.isCompact_of_isClosed_isBounded U.isOpen.isClosed_compl h2).image
        hopen.continuous).isClosed.isOpen_compl
    · have h5 : IsConnected (onSphere U) := h1.image _ hopen.continuous.continuousOn
      refine IsConnected.subset_closure h5 subset_union_left ?_
      rintro x (h | h)
      · exact subset_closure h
      · rw [mem_singleton_iff] at h
        subst h
        have hub : ¬ Bornology.IsBounded (points U) := fun hb => by
          have := hb.union h2
          rw [union_compl_self] at this
          exact NormedSpace.unbounded_univ ℝ ℂ this
        have : pole ∈ closure (pt '' (closure (points U))) := by
          rw [P202.closure_pt isClosed_closure fun hb => hub (hb.subset subset_closure)]
          exact Or.inr rfl
        exact closure_minimal ((image_closure_subset_closure_image hopen.continuous)) isClosed_closure this
    · rw [ext_compl]; exact h3.image _ hopen.continuous.continuousOn
    · rw [ext_compl]; exact h4.image hopen.injective

/-! ### Measurability -/

theorem meas_wle {X : Type} [MeasurableSpace X] {f g : X → Window} (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | f x ≤ g x} := by
  have e : {x | f x ≤ g x} = ⋂ n, {x | (bl n : Set ℂ) ⊆ points (f x)}ᶜ ∪ {x | (bl n : Set ℂ) ⊆ points (g x)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro h n
      by_cases h1 : (bl n : Set ℂ) ⊆ points (f x)
      · exact Or.inr (h1.trans h)
      · exact Or.inl h1
    · intro h z hz
      obtain ⟨n, h1, h2⟩ := exists_bl (f x).isOpen hz
      exact (h n).resolve_left (fun h3 => h3 h2) h1
  rw [e]
  exact MeasurableSet.iInter fun n => (hf (meas_sub (bl n).isOpen)).compl.union (hg (meas_sub (bl n).isOpen))

theorem meas_wconn : MeasurableSet {U : Window | IsConnected (points U)} := by
  have e : {U : Window | IsConnected (points U)} =
      ⋃ n, {U : Window | rationalPoint n ∈ points U} ∩ {U : Window | U ≤ cmp U n} := by
    ext U
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    constructor
    · intro h
      obtain ⟨z, hz⟩ := h.nonempty
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 U.isOpen z hz
      obtain ⟨n, hn⟩ := rat_dense (z := z) hε
      have hn' : rationalPoint n ∈ points U := hb hn
      exact ⟨n, hn', h.isPreconnected.subset_connectedComponentIn hn' Subset.rfl⟩
    · rintro ⟨n, h1, h2⟩
      have : points U = connectedComponentIn (points U) (rationalPoint n) :=
        Subset.antisymm h2 (connectedComponentIn_subset _ _)
      rw [this]; exact isConnected_connectedComponentIn_iff.2 h1
  rw [e]
  exact MeasurableSet.iUnion fun n => (meas_mem _).inter (meas_wle measurable_id (meas_cmp n))

theorem meas_nontriv : MeasurableSet {U : Window | (points U)ᶜ.Nontrivial} := by
  have e : {U : Window | (points U)ᶜ.Nontrivial} =
      ⋃ p : {p : ℕ × ℕ // Disjoint (bl p.1 : Set ℂ) (bl p.2)},
        {U : Window | (bl p.1.1 : Set ℂ) ⊆ points U}ᶜ ∩ {U : Window | (bl p.1.2 : Set ℂ) ⊆ points U}ᶜ := by
    ext U
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_compl_iff, Subtype.exists, Prod.exists,
      exists_prop]
    constructor
    · rintro ⟨z, hz, w, hw, hzw⟩
      obtain ⟨A, B, hA, hB, h1, h2, h3⟩ := t2_separation hzw
      obtain ⟨n, h4, h5⟩ := exists_bl hA h1
      obtain ⟨m, h6, h7⟩ := exists_bl hB h2
      exact ⟨n, m, h3.mono h5 h7, fun h => hz (h h4), fun h => hw (h h6)⟩
    · rintro ⟨n, m, hd, h1, h2⟩
      obtain ⟨z, hz, hz'⟩ := not_subset.1 h1
      obtain ⟨w, hw, hw'⟩ := not_subset.1 h2
      exact ⟨z, hz', w, hw', fun h => hd.le_bot ⟨hz, h ▸ hw⟩⟩
  rw [e]
  exact MeasurableSet.iUnion fun p : {p : ℕ × ℕ // Disjoint (bl p.1 : Set ℂ) (bl p.2)} =>
    (meas_sub (bl p.1.1).isOpen).compl.inter (meas_sub (bl p.1.2).isOpen).compl

/-- **Dirichlet domains form a Borel set.** -/
theorem meas_dirichlet : MeasurableSet {U : Window | IsDirichletDomain U} := by
  have e : {U : Window | IsDirichletDomain U} = ({U : Window | IsConnected (points U)} ∩
      {O : Window | Bornology.IsBounded (O : Set ℂ) ∧ IsConnected (O : Set ℂ)ᶜ}) ∪
      ({U : Window | IsConnected (points U)} ∩
      ({O : Window | Bornology.IsBounded (O : Set ℂ)ᶜ ∧ IsConnected (O : Set ℂ)ᶜ} ∩
        {U : Window | (points U)ᶜ.Nontrivial})) := by
    ext U
    show IsDirichletDomain U ↔ _
    unfold IsDirichletDomain
    rw [dirichlet_iff1, dirichlet_iff2]
    rfl
  rw [e]
  exact (meas_wconn.inter meas_ring1).union (meas_wconn.inter (meas_ring2.inter meas_nontriv))

end CriticalFK.P201
