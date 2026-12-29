import CriticalFK.P221Plan
import CriticalFK.P214Peano
import CriticalFK.P202Cells
import CriticalFK.P1139Layer

/-! `P221.Gap8`: the complementary components of a finite ball of the wall graph form a null family.

The proof is deterministic. A ball is made from one loop by attaching, finitely many times, a null family of loops.
Such a set has property S, so it is locally connected, and `MoT.S31T.finite_large_comps` applies on the sphere.
Neither the side-ball identities nor `L6_8` is used, and the exterior side needs no special treatment. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P741
open S10 S11 P221 P214

/-- All distances in `A` are at most `ε`. -/
def Small (ε : ℝ) (A : Set Sph) : Prop := ∀ x ∈ A, ∀ y ∈ A, sdist x y ≤ ε

/-- **Attaching a null family of connected sets keeps property S.** -/
theorem propS_attach {K : Set Sph} (hK : PropS K) {ι : Type*} (I : Set ι) (T : ι → Set Sph)
    (hT : ∀ i ∈ I, PropS (T i)) (hc : ∀ i ∈ I, IsPreconnected (T i)) (ht : ∀ i ∈ I, (T i ∩ K).Nonempty)
    (hn : ∀ ε > 0, {i ∈ I | ¬ Small ε (T i)}.Finite) :
    PropS (closure (K ∪ ⋃ i ∈ I, T i)) := by
  intro ε hε
  have h3 : 0 < ε / 3 := by positivity
  obtain ⟨F, hF, hFU, hFA⟩ := hK _ h3
  set L := {i ∈ I | ¬ Small (ε / 3) (T i)} with hL
  have hLf : L.Finite := hn _ h3
  have hbig : ∀ i, ∃ G : Set (Set Sph), G.Finite ∧ (i ∈ L → ⋃₀ G = T i) ∧
      ∀ A ∈ G, IsClosed A ∧ IsPreconnected A ∧ ∀ x ∈ A, ∀ y ∈ A, sdist x y ≤ ε / 3 := by
    intro i
    by_cases hi : i ∈ L
    · obtain ⟨G, h1, h2, h4⟩ := hT i hi.1 _ h3
      exact ⟨G, h1, fun _ => h2, h4⟩
    · exact ⟨∅, finite_empty, fun h => absurd h hi, by simp⟩
  choose G hG hGU hGA using hbig
  let S : Set Sph → Set ι := fun A => {i ∈ I | i ∉ L ∧ (T i ∩ A).Nonempty}
  let att : Set Sph → Set Sph := fun A => A ∪ ⋃ i ∈ S A, T i
  have hsmall : ∀ i ∈ I, i ∉ L → Small (ε / 3) (T i) := fun i hi hl => by
    by_contra h; exact hl ⟨hi, h⟩
  have hfin : ((fun A => closure (att A)) '' F ∪ ⋃ i ∈ L, G i).Finite :=
    (hF.image _).union (hLf.biUnion fun i _ => hG i)
  refine ⟨_, hfin, ?_, ?_⟩
  · rw [← hFU]
    refine Subset.antisymm (sUnion_subset ?_) (closure_minimal (union_subset ?_ ?_) ?_)
    · rintro B (⟨A, hA, rfl⟩ | hB)
      · refine closure_mono (union_subset ((subset_sUnion_of_mem hA).trans subset_union_left) ?_)
        refine iUnion₂_subset fun i hi => ?_
        exact (subset_biUnion_of_mem (u := T) hi.1).trans subset_union_right
      · obtain ⟨i, hi, hB⟩ := mem_iUnion₂.1 hB
        have h1 : B ⊆ T i := by rw [← hGU i hi]; exact subset_sUnion_of_mem hB
        exact h1.trans (((subset_biUnion_of_mem (u := T) hi.1).trans subset_union_right).trans subset_closure)
    · refine sUnion_subset fun A hA => ?_
      exact (subset_union_left.trans subset_closure).trans (subset_sUnion_of_mem (Or.inl ⟨A, hA, rfl⟩))
    · refine iUnion₂_subset fun i hi => ?_
      by_cases hl : i ∈ L
      · intro x hx
        rw [← hGU _ hl] at hx
        obtain ⟨B, hB, hx⟩ := hx
        exact ⟨B, Or.inr (mem_iUnion₂.2 ⟨_, hl, hB⟩), hx⟩
      · obtain ⟨p, hp, hpK⟩ := ht i hi
        obtain ⟨A, hA, hpA⟩ : p ∈ ⋃₀ F := hFU ▸ hpK
        refine Subset.trans ?_ (subset_sUnion_of_mem (Or.inl ⟨A, hA, rfl⟩))
        exact ((subset_biUnion_of_mem (u := T) (show i ∈ S A from ⟨hi, hl, p, hp, hpA⟩)).trans
          subset_union_right).trans subset_closure
    · refine hfin.isClosed_sUnion ?_
      rintro B (⟨A, hA, rfl⟩ | hB)
      · exact isClosed_closure
      · obtain ⟨i, hi, hB⟩ := mem_iUnion₂.1 hB
        exact (hGA i B hB).1
  · rintro B (⟨A, hA, rfl⟩ | hB)
    · obtain ⟨-, h2, h4⟩ := hFA A hA
      refine ⟨isClosed_closure, IsPreconnected.closure ?_, closure_small ?_⟩
      · rcases A.eq_empty_or_nonempty with rfl | ⟨p, hp⟩
        · have : att ∅ = ∅ := by simp [att, S]
          rw [this]; exact isPreconnected_empty
        refine isPreconnected_of_forall p fun y hy => ?_
        rcases hy with hy | hy
        · exact ⟨A, subset_union_left, hp, hy, h2⟩
        · obtain ⟨i, hi, hy⟩ := mem_iUnion₂.1 hy
          obtain ⟨q, hq, hqA⟩ := hi.2.2
          exact ⟨A ∪ T i, union_subset subset_union_left
            ((subset_biUnion_of_mem (u := T) hi).trans subset_union_right), Or.inl hp, Or.inr hy,
            h2.union q hqA hq (hc i hi.1)⟩
      · have near : ∀ x ∈ att A, ∃ p ∈ A, sdist x p ≤ ε / 3 := by
          rintro x (hx | hx)
          · exact ⟨x, hx, by rw [Lib.CurveBorel.sdist_self]; exact h3.le⟩
          · obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 hx
            obtain ⟨q, hq, hqA⟩ := hi.2.2
            exact ⟨q, hqA, hsmall i hi.1 hi.2.1 x hx q hq⟩
        intro x hx y hy
        obtain ⟨p, hp, h5⟩ := near x hx
        obtain ⟨q, hq, h6⟩ := near y hy
        have h7 := h4 p hp q hq
        have h8 := Lib.CurveBorel.sdist_triangle x p y
        have h9 := Lib.CurveBorel.sdist_triangle p q y
        rw [Lib.CurveBorel.sdist_comm q y] at h9
        linarith
    · obtain ⟨i, hi, hB⟩ := mem_iUnion₂.1 hB
      obtain ⟨h5, h6, h7⟩ := hGA i B hB
      exact ⟨h5, h6, fun x hx y hy => (h7 x hx y hy).trans (by linarith)⟩

theorem propS_empty : PropS ∅ := fun _ _ => ⟨∅, finite_empty, by simp, by simp⟩

/-- A loop is a curve on the unit interval. -/
theorem propS_loop (L : ST3.Loop) : PropS L.trace := by
  intro ε hε
  let q : C(ST3.LoopCircle, ST3.Sphere) := Quot.out L
  have hg : Continuous fun t : ℝ => q (t : ST3.LoopCircle) := q.continuous.comp (AddCircle.continuous_mk' 1)
  have he : L.trace = (fun t : ℝ => q (t : ST3.LoopCircle)) '' Icc 0 1 := by
    have h1 := AddCircle.coe_image_Icc_eq (1 : ℝ) 0
    rw [zero_add] at h1
    show range q = _
    rw [← image_univ, ← h1, image_image]
  rw [he]
  exact curve_pieces hg.continuousOn hε

theorem propS_wall (S : WallSystem) (i : ℕ) : PropS (wallTrace S i) := by
  cases h : S i with
  | none => simpa [wallTrace, h] using propS_empty
  | some W => simpa [wallTrace, h] using propS_loop W.loop

theorem wall_preconnected (S : WallSystem) (i : ℕ) : IsPreconnected (wallTrace S i) := by
  cases h : S i with
  | none => simpa [wallTrace, h] using isPreconnected_empty (α := Sph)
  | some W => simpa [wallTrace, h] using (P223.loop_trace_connected W.loop).isPreconnected

/-- **Every ball of the wall graph has property S.** -/
theorem propS_ball {S : WallSystem} (hS : WallNullFamily S) (root n : ℕ) : PropS (fullWallBall S root n) := by
  induction n with
  | zero => exact propS_wall S root
  | succ n ih =>
    rw [← (fullWallBall_closed S hS root (n + 1)).closure_eq]
    refine propS_attach ih {i | (wallTrace S i ∩ fullWallBall S root n).Nonempty} (wallTrace S)
      (fun i _ => propS_wall S i) (fun i _ => wall_preconnected S i) (fun i hi => hi) fun ε hε => ?_
    refine (hS ε hε).subset ?_
    rintro i ⟨-, hi⟩
    cases h : S i with
    | none => exact absurd (by simp [Small, wallTrace, h]) hi
    | some W =>
      refine ⟨W, h, ?_⟩
      by_contra! hd
      refine hi fun x hx y hy => ?_
      have hx' : x ∈ W.loop.trace := by simpa [wallTrace, h] using hx
      have hy' : y ∈ W.loop.trace := by simpa [wallTrace, h] using hy
      have h1 : sdist x y ≤ W.loop.diameter :=
        Metric.dist_le_diam_of_mem (P215.loop_trace_compact W.loop).isBounded hx' hy'
      exact h1.trans hd.le

/-- A planar component of the complement of a closed set is the planar part of the spherical component. -/
theorem component_pre {K : Set Sph} (hK : IsClosed K) {x : ℂ} (hx : x ∈ (pt ⁻¹' K)ᶜ) :
    connectedComponentIn (pt ⁻¹' K)ᶜ x = pt ⁻¹' connectedComponentIn Kᶜ (pt x) := by
  have hx' : pt x ∈ Kᶜ := hx
  apply Subset.antisymm
  · rw [← image_subset_iff]
    refine (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem pt (mem_connectedComponentIn hx)) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact connectedComponentIn_subset (pt ⁻¹' K)ᶜ x hy
  · have h1 := P202.pole_punct (hK.isOpen_compl.connectedComponentIn (x := pt x))
      isPreconnected_connectedComponentIn x
    have h2 := P1139.pre_connected h1 (fun h => h.2 rfl)
    have h3 : pt ⁻¹' (connectedComponentIn Kᶜ (pt x) \ {pole}) = pt ⁻¹' connectedComponentIn Kᶜ (pt x) := by
      ext y
      exact ⟨fun h => h.1, fun h => ⟨h, OnePoint.coe_ne_infty y⟩⟩
    rw [h3] at h2
    exact h2.subset_connectedComponentIn (mem_connectedComponentIn hx')
      fun y hy => connectedComponentIn_subset Kᶜ (pt x) hy

/-- The planar form of `MoT.S31T.finite_large_comps`, with the spherical diameter of the closure. -/
theorem finite_large {K : Set Sph} (hc : IsClosed K) (hK : PropS K) {ε : ℝ} (hε : 0 < ε) :
    (connectedComponentIn (pt ⁻¹' K)ᶜ ''
      {x ∈ (pt ⁻¹' K)ᶜ | ε ≤ sDiam (closure (pt '' connectedComponentIn (pt ⁻¹' K)ᶜ x))}).Finite := by
  have := locallyConnected_of_propS hK
  refine ((MoT.S31T.finite_large_comps hc.isCompact (half_pos hε)).image (preimage pt)).subset ?_
  rintro _ ⟨x, ⟨hx, hd⟩, rfl⟩
  refine ⟨connectedComponentIn Kᶜ (pt x), ⟨⟨pt x, hx, rfl⟩, ?_⟩, (component_pre hc hx).symm⟩
  by_contra! h
  have h1 : Small (ε / 2) (pt '' connectedComponentIn (pt ⁻¹' K)ᶜ x) := by
    rw [component_pre hc hx]
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
    exact (Lib.N51_2Fin.le_diam hu hv).trans h
  have h2 : sDiam (closure (pt '' connectedComponentIn (pt ⁻¹' K)ᶜ x)) ≤ ε / 2 := by
    refine Real.sSup_le ?_ (half_pos hε).le
    rintro _ ⟨u, hu, v, hv, rfl⟩
    exact closure_small h1 u hu v hv
  linarith

/-- The null family for every sample with valid wall systems. Any root slot is allowed, also an empty one. -/
theorem componentNull {J : AuxiliaryField} (h : ∀ p, ValidSystem p (walls p J)) : GraphComponentNull J := by
  intro root W _ _ n ε hε
  have hS := comparisonWalls_null J h
  exact finite_large (fullWallBall_closed _ hS root n) (propS_ball hS root n) hε

/-- **`P221.Gap8`**, from the validity clause of U6.1h only. -/
theorem Gap8_of (hh : CriticalFK.S10.U6_1h) : CriticalFK.P221.Gap8 := by
  intro _
  filter_upwards [ae_all_iff.mpr fun p => (hh p).1.2.2] with J hJ _
  exact componentNull hJ

#print axioms Gap8_of

end CriticalFK.P741
