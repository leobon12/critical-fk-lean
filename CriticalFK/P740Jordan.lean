import CriticalFK.P221Plan
import CriticalFK.P38JordanEvents

/-! P740. The spherical boundary of a window, read from its finite frontier, and the
event that it is a simple loop. The event is analytic, hence completion measurable;
no Borel measurability of the Jordan predicate is asserted. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory TopologicalSpace IGBlueprint
open scoped Classical
namespace CriticalFK.P740
open S10 S11 ST3 P221

local instance : MeasurableSpace (Compacts Sphere) := borel _
local instance : BorelSpace (Compacts Sphere) := ⟨rfl⟩

/-- The closed finite frontier on the sphere. Also meaningful for exterior windows. -/
def rim (W : Window) : Compacts Sphere :=
  ⟨closure (pt '' frontier (points W)), isClosed_closure.isCompact⟩

theorem measurable_rim : Measurable rim := by
  apply P38.measurable_compacts_of_hits
  intro O hO
  have he : {W : Window | ((rim W : Set Sphere) ∩ O).Nonempty} =
      {W : Window | (frontier (points W) ∩ pt ⁻¹' O).Nonempty} := by
    ext W
    change (closure (pt '' frontier (points W)) ∩ O).Nonempty ↔ _
    rw [closure_inter_open_nonempty_iff hO]
    exact image_inter_nonempty_iff
  rw [he]
  exact P223.measurable_frontier_hit (hO.preimage OnePoint.continuous_coe)

/-- The rim is a simple loop. -/
def Rimmed (W : Window) : Prop := P38.JordanTrace (rim W)

theorem null_rimmed : P38.FiniteUniversallyMeasurable {W : Window | Rimmed W} :=
  P38.null_jordanTrace.preimage measurable_rim

theorem rim_eq {V : Set Sph} {W : Window} (hV : pt ⁻¹' V = points W)
    (hp : pole ∉ frontier V) : (rim W : Set Sph) = frontier V := by
  change closure (pt '' frontier (points W)) = _
  have he : pt '' frontier (points W) = frontier V := by
    rw [← hV, ← preimage_frontier_pt]
    apply Subset.antisymm (image_preimage_subset _ _)
    intro x hx
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.mp fun h : x = pole => hp (h ▸ hx)
    exact ⟨z, hx, rfl⟩
  rw [he, isClosed_frontier.closure_eq]

theorem rimmed_of_jordan {G : Set Sph} {W : Window} (hG : JordanDisk G)
    (hV : pt ⁻¹' G = points W) (hp : pole ∉ frontier G) : Rimmed W := by
  obtain ⟨η, he, hη⟩ := (P38.jordanBoundary_spec G hG).1
  refine ⟨η, hη, ?_⟩
  rw [rim_eq hV hp, ← trace_loopOf η, he]
  exact (P38.jordanBoundary_spec G hG).2

/-- An open connected set whose frontier is a simple loop is a Jordan disk. -/
theorem jordan_of_frontier {G : Set Sph} (ho : IsOpen G) (hc : IsConnected G)
    {a : ST3.Loop} (ha : a.IsSimple) (hf : a.trace = frontier G) : JordanDisk G := by
  obtain ⟨x, hx⟩ := hc.nonempty
  have hd : Disjoint G a.trace := by
    rw [hf, ho.frontier_eq]; exact disjoint_sdiff_right
  obtain ⟨A, B, h⟩ := P209.exists_twoSides ha (disjoint_left.mp hd hx)
  have key : ∀ {A B : Set Sph}, P209.TwoSides a.trace A B → G ⊆ A → JordanDisk G := by
    intro A B h hGA
    have hAG : A ⊆ G := by
      have hs : A ⊆ G ∪ (closure G)ᶜ := by
        intro y hy
        by_cases hyc : y ∈ closure G
        · refine Or.inl ?_
          by_contra hyG
          apply disjoint_left.mp h.disjA hy
          rw [hf, ho.frontier_eq]; exact ⟨hyc, hyG⟩
        · exact Or.inr hyc
      exact h.connA.isPreconnected.subset_left_of_subset_union ho
        isClosed_closure.isOpen_compl
        (disjoint_compl_right.mono_left subset_closure) hs ⟨x, hGA hx, hx⟩
    rw [hGA.antisymm hAG]
    exact P205.jordan_side ha h
  rcases h.side_of hc.isPreconnected hd with h1 | h1
  · exact key h h1
  · exact key h.symm h1

/-- The spherical domain of a Dirichlet window: the pole is added in the exterior case. -/
theorem sphere_domain {W : Window} (hW : IsDirichletDomain W) :
    ∃ G : Set Sph, IsOpen G ∧ IsConnected G ∧ pt ⁻¹' G = points W ∧ pole ∉ frontier G ∧
      (G = onSphere W ∧ Bornology.IsBounded (points W) ∨ G = onSphere W ∪ {pole}) := by
  rcases hW with ⟨⟨f, hf⟩, hb⟩ | ⟨f, hf⟩
  · refine ⟨onSphere W, hf.2.1.1, hf.2.1.2,
      preimage_image_eq _ OnePoint.coe_injective, ?_, Or.inl ⟨rfl, hb⟩⟩
    rw [P38.frontier_onSphere_of_bounded hb]
    rintro ⟨z, _, hz⟩
    exact OnePoint.coe_ne_infty z hz
  · refine ⟨_, hf.2.1.1, hf.2.1.2, ?_, ?_, Or.inr rfl⟩
    · ext z
      constructor
      · rintro (⟨w, hw, he⟩ | h)
        · exact OnePoint.coe_injective he ▸ hw
        · exact absurd h (OnePoint.coe_ne_infty z)
      · exact fun hz => Or.inl ⟨z, hz, rfl⟩
    · rw [hf.2.1.1.frontier_eq]
      exact fun h => h.2 (Or.inr rfl)

theorem jordan_of_rimmed {W : Window} (hW : IsDirichletDomain W) (hr : Rimmed W) :
    ∃ G : Set Sph, JordanDisk G ∧ pt ⁻¹' G = points W ∧
      (G = onSphere W ∧ Bornology.IsBounded (points W) ∨ G = onSphere W ∪ {pole}) := by
  obtain ⟨G, ho, hc, he, hp, hcase⟩ := sphere_domain hW
  obtain ⟨η, hη, hr⟩ := hr
  refine ⟨G, jordan_of_frontier ho hc ⟨η, rfl, hη⟩ ?_, he, hcase⟩
  rw [trace_loopOf, hr, rim_eq he hp]

end CriticalFK.P740
