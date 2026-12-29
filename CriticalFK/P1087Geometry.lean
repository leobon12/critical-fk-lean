import CriticalFK.P1015Clusters
import CriticalFK.P209Enc

/-! P1087: small loops have small sides away from a fixed set, and the nodes
of a side tree are exactly the sides of the walls on that side. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric IGBlueprint
open scoped Classical
namespace CriticalFK.P1087
open S10 P801 P202 P209

/-- Arbitrarily small neighbourhoods with connected complement. -/
theorem exists_small_cap {x a : Sph} (ha : a ≠ x) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ U : Set ST3.Sphere, IsOpen U ∧ x ∈ U ∧ IsPreconnected Uᶜ ∧ a ∉ U ∧ U ⊆ ball x ρ := by
  have hf : ∃ f : Sph ≃ₜ Sph, f x = pole := by
    cases x using OnePoint.rec with
    | infty => exact ⟨Homeomorph.refl _, rfl⟩
    | coe z => exact ⟨IGBlueprint.Lib.SphereTopology.toPole z,
        IGBlueprint.Lib.SphereTopology.toPole_self z⟩
  obtain ⟨f, hf⟩ := hf
  let N : Set ST3.Sphere := ball x ρ ∩ {a}ᶜ
  have hN : IsOpen N := isOpen_ball.inter isClosed_singleton.isOpen_compl
  have hxN : x ∈ N := ⟨mem_ball_self hρ, fun h => ha (mem_singleton_iff.1 h).symm⟩
  have hO : IsOpen (f '' N) := f.isOpenMap _ hN
  have hp : (OnePoint.infty : Sph) ∈ f '' N := ⟨x, hxN, hf⟩
  obtain ⟨-, hc⟩ := (OnePoint.isOpen_iff_of_mem (X := ℂ) hp).1 hO
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : ℂ)
  let A : Set Sph := pt '' closedBall (0 : ℂ) R
  have hA : IsClosed A :=
    ((isCompact_closedBall 0 R).image OnePoint.continuous_coe).isClosed
  have hsub : (f ⁻¹' A)ᶜ ⊆ N := by
    intro y hy
    by_contra hyN
    have h1 : f y ∉ f '' N := fun ⟨z, hz, he⟩ => hyN (f.injective he ▸ hz)
    apply hy
    change f y ∈ A
    generalize f y = u at h1
    cases u using OnePoint.rec with
    | infty => exact (h1 hp).elim
    | coe w => exact ⟨w, hR h1, rfl⟩
  refine ⟨(f ⁻¹' A)ᶜ, (hA.preimage f.continuous).isOpen_compl, ?_, ?_, ?_, ?_⟩
  · intro h
    have h1 : f x ∈ A := h
    rw [hf] at h1
    obtain ⟨u, -, hu⟩ := h1
    exact OnePoint.coe_ne_infty u hu
  · rw [compl_compl, ← f.image_symm]
    exact (((convex_closedBall (0 : ℂ) R).isPreconnected.image _
      OnePoint.continuous_coe.continuousOn)).image _ f.symm.continuous.continuousOn
  · exact fun h => (hsub h).2 rfl
  · exact hsub.trans inter_subset_left

/-- A side of a small loop which avoids a fixed nontrivial set is small. -/
theorem small_side {A : Set ST3.Sphere} (hA : A.Nontrivial) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ X : S10.Wall, X.Valid → X.loop.diameter < δ → ∀ t,
      Disjoint A (X.side t) → ∀ y ∈ X.side t, ∀ z ∈ X.side t, dist y z < η := by
  have h1 : ∀ x : ST3.Sphere, ∃ U : Set ST3.Sphere, IsOpen U ∧ x ∈ U ∧ IsPreconnected Uᶜ ∧
      (A ∩ Uᶜ).Nonempty ∧ U ⊆ ball x (η / 2) := by
    intro x
    obtain ⟨a, ha, hax⟩ := hA.exists_ne x
    obtain ⟨U, h1, h2, h3, h4, h5⟩ := exists_small_cap hax (half_pos hη)
    exact ⟨U, h1, h2, h3, ⟨a, ha, h4⟩, h5⟩
  choose U hUo hxU hUc hUA hUb using h1
  obtain ⟨δ, hδ, hball⟩ := lebesgue_number_lemma_of_metric (s := (univ : Set ST3.Sphere))
    (c := U) isCompact_univ hUo fun x _ => mem_iUnion.2 ⟨x, hxU x⟩
  refine ⟨δ, hδ, fun X hX hd t hAt => ?_⟩
  obtain ⟨x, hx⟩ := (trace_connected hX).nonempty
  obtain ⟨i, hi⟩ := hball x (mem_univ _)
  have hXU : X.loop.trace ⊆ U i := fun y hy => hi <| by
    rw [mem_ball]
    exact (dist_le_diam_of_mem (P39.traceCompact X.loop).isCompact.isBounded hy hx).trans_lt hd
  have hdU : Disjoint (U i)ᶜ X.loop.trace := (disjoint_compl_left (a := U i)).mono_right hXU
  obtain ⟨a, haA, haU⟩ := hUA i
  have hsub : X.side t ⊆ U i := by
    rcases (sides hX t).side_of (hUc i) hdU with h | h
    · exact (hAt.le_bot ⟨haA, h haU⟩).elim
    · intro y hy
      by_contra hyU
      exact (sides hX t).disj.le_bot ⟨hy, h hyU⟩
  intro y hy z hz
  have h2 := hUb i (hsub hy)
  have h3 := hUb i (hsub hz)
  rw [mem_ball] at h2 h3
  linarith [dist_triangle_right y z i]

theorem univ_of_side {V : S10.Wall} (hV : V.Valid) (t : Side) (x : Sph) :
    x ∈ V.side t ∨ x ∈ V.side t.opp ∨ x ∈ V.loop.trace := by
  by_cases h : x ∈ V.loop.trace
  · exact Or.inr (Or.inr h)
  · rcases ((sides hV t).union ▸ h : x ∈ V.side t ∪ V.side t.opp) with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-- Only one side of a loop inside a side is contained in that side. -/
theorem inner_unique {W V : S10.Wall} (hW : W.Valid) (hV : V.Valid) {s t u : Side}
    (htr : V.loop.trace ⊆ W.side s) (ht : V.side t ⊆ W.side s)
    (hu : V.side u ⊆ W.side s) : u = t := by
  refine (side_cases t u).resolve_right fun h => ?_
  subst h
  obtain ⟨x, hx⟩ := (trace_connected hW).nonempty
  have : x ∈ W.side s := by
    rcases univ_of_side hV t x with h | h | h
    · exact ht h
    · exact hu h
    · exact htr h
  exact (side_disj hW s).le_bot ⟨this, hx⟩

variable {p : Bool} {k : PlaneField} {T : WallSystem}

/-- Every nonroot node is a side of a wall, with its loop inside the root. -/
theorem node_wall (hT : ValidSystem p T) {V : S10.Wall} {t : Side} {E : JordanHierarchy}
    (hE : SideTree k T V t E) {a : List ℕ} (ha : a ≠ []) (haa : E.tree.active a) :
    ∃ X u, Occurs T X ∧ X.side u = E.tree.domain a ∧ realSideMean k X u = E.height a ∧
      X.loop.trace = frontier (E.tree.domain a) ∧
      X.loop.trace ⊆ V.side t ∧ X.side u ⊆ V.side t := by
  obtain ⟨X, u, hX, he, hh⟩ := hE.2.2.1 a ha haa
  have hXv := valid_of hT hX
  have hc : closure (E.tree.domain a) ⊆ V.side t := by
    rw [← hE.1]
    simpa only [List.append_nil] using
      E.tree.closure_proper_suffix ha [] (by simpa using haa)
  have hf : X.loop.trace = frontier (E.tree.domain a) := by
    rw [← he, (sides hXv u).frontierA]
  exact ⟨X, u, hX, he, hh, hf, hf ▸ frontier_subset_closure.trans hc,
    he ▸ subset_closure.trans hc⟩

/-- Conversely every contained side of a listed wall is a nonroot node, with
the right height. -/
theorem wall_node (hT : ValidSystem p T) {V : S10.Wall} (hV : Occurs T V) {t : Side}
    {E : JordanHierarchy} (hE : SideTree k T V t E) {X : S10.Wall} {u : Side}
    (hX : Occurs T X) (htr : X.loop.trace ⊆ V.side t) (hu : X.side u ⊆ V.side t) :
    ∃ a, a ≠ [] ∧ E.tree.active a ∧ X.side u = E.tree.domain a ∧
      realSideMean k X u = E.height a := by
  have hXv := valid_of hT hX
  obtain ⟨a, v, ha, haa, he⟩ := hE.2.2.2 X hX htr
  obtain ⟨Y, w, hY, hYe, hYh, hYf, -, hYs⟩ := node_wall hT hE ha haa
  have hvu : v = u := inner_unique (valid_of hT hV) hXv htr hu (by rw [he, ← hYe]; exact hYs)
  subst hvu
  have htrace : X.loop.trace = Y.loop.trace := by
    rw [hYf, ← he, (sides hXv v).frontierA]
  obtain ⟨y, hy⟩ := (trace_connected hXv).nonempty
  have hXY : Y = X := P208.wall_eq_of_common_point hT hY hX (htrace ▸ hy) hy
  subst hXY
  have hwv : w = v := inner_unique (valid_of hT hV) hXv htr hu hYs
  subst hwv
  exact ⟨a, ha, haa, he, hYh⟩

theorem side_eq_of_same {W V : S10.Wall} (h : SameWall W V) (s : Side) :
    W.side s = V.side s := by
  cases s
  · exact h.2.1
  · show W.right = V.right
    simp only [S10.Wall.right, h.1, h.2.1]

/-- Heights modulo the common period. -/
def Cong (a b : ℝ) : Prop := ∃ m : ℤ, a = b + (m : ℝ) * commonPeriod

theorem Cong.symm {a b : ℝ} (h : Cong a b) : Cong b a := by
  obtain ⟨m, rfl⟩ := h
  exact ⟨-m, by push_cast; ring⟩

theorem Cong.trans {a b c : ℝ} (h : Cong a b) (h' : Cong b c) : Cong a c := by
  obtain ⟨m, rfl⟩ := h
  obtain ⟨n, rfl⟩ := h'
  exact ⟨n + m, by push_cast; ring⟩

/-- The stored integer level determines the class of the actual height. -/
theorem mean_cong {h : PlaneField} {W : S10.Wall} (hW : IsActualLevel h W (actualLevel h W))
    (s : Side) : Cong (realSideMean h W s) (W.datum s) := by
  obtain ⟨m, hm⟩ := hW.1
  exact ⟨m, by unfold realSideMean S10.Wall.datum sideHeight; rw [hm]; ring⟩

/-- Both kinds of steps have one class modulo the period. -/
theorem step_cong (E : JordanHierarchy) {i : ℕ} {a : List ℕ} (h : E.tree.active (i :: a)) :
    Cong (E.height (i :: a)) (E.height a + 2 * heightGap) := by
  rcases E.steps i a h with h | h
  · exact ⟨-1, by rw [h]; unfold commonPeriod; push_cast; ring⟩
  · exact ⟨0, by rw [h]; push_cast; ring⟩

/-- The two sides of one wall have different classes. -/
theorem datum_not_cong (W : S10.Wall) : ¬ Cong (W.datum .left) (W.datum .right) := by
  rintro ⟨m, hm⟩
  have hg := heightGap_pos
  have h1 : ((4 * m + 2 : ℤ) : ℝ) * heightGap = 0 := by
    simp only [S10.Wall.datum, sideHeight, Side.sign, commonPeriod] at hm
    push_cast
    linear_combination -hm
  have h2 := (mul_eq_zero.1 h1).resolve_right hg.ne'
  have h3 : (4 * m + 2 : ℤ) = 0 := by exact_mod_cast h2
  omega

end CriticalFK.P1087
