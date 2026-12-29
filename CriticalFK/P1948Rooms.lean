import CriticalFK.P1948Sample
import CriticalFK.P1587Outside

/-! P1948: a set well inside the core of a disk meets flags of the disk only, from some size on; near any other set there is a point outside of the
disk. From `P1587.outsideStaysOut` and `P1587.limitCells`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1948
open I01 P701 P1432 P1586 P1768

/-- A compact set which does not meet the upper limit does not meet the sets of large number. -/
theorem compact_leaves {O : ℕ → Set ST1.Sphere} {B : Set ST1.Sphere} (hB : IsCompact B) (h : Disjoint B (spatialUpperLimit O)) :
    ∀ᶠ j in atTop, Disjoint B (O j) := by
  let V : ℕ → Set ST1.Sphere := fun k => (closure (⋃ j ≥ k, O j))ᶜ
  have hV : Monotone V := fun k l hkl => compl_subset_compl.2 (closure_mono (iUnion₂_subset fun j hj =>
    subset_biUnion_of_mem (u := O) (show j ≥ k from hkl.trans hj)))
  obtain ⟨k,hk⟩ := hB.elim_directed_cover V (fun k => isClosed_closure.isOpen_compl) (fun z hz => by
    have h1 : z ∉ spatialUpperLimit O := disjoint_left.1 h hz
    simp only [spatialUpperLimit, mem_iInter, not_forall] at h1
    obtain ⟨k,hk⟩ := h1
    exact mem_iUnion.2 ⟨k,hk⟩) hV.directed_le
  filter_upwards [eventually_ge_atTop k] with j hj
  exact disjoint_left.2 fun z hz hz' => hk hz (subset_closure (mem_iUnion₂.2 ⟨j,hj,hz'⟩))

theorem inner_cell {k : ℕ} (x : FiniteSample k) (D : EmbeddedDisk (ST1.representative x.1.1)) : inner x D ⊆ D.cell :=
  fun _ h => Or.inl (Or.inl h)

variable {Ω : Type} [MeasurableSpace Ω]

theorem limit_node {x : RawSurfaceData Ω} {ω : Ω} {a : S12.Address} (h : DiskAt (surfaceInput x ω) a) :
    ∃ v, (x.primary.limit ω).tree a = .inr v ∧ v.2.1 = true ∧ 0 < (x.primary.limit ω).perimeter a := by
  obtain ⟨-,-,v,hv,hpos,hper,-⟩ := h
  have hv' : (x.primary.limit ω).tree a = .inr v := by
    unfold P598.nodeAt at hv
    change (match (x.primary.limit ω).tree a with | .inl _ => none | .inr p => some p) = some v at hv
    cases h : (x.primary.limit ω).tree a with
    | inl u => simp [h] at hv
    | inr w => simp only [h, Option.some.injEq] at hv; rw [hv]
  refine ⟨v,hv',hpos,?_⟩
  have : (x.primary.limit ω).perimeter a = P598.perimOf v := by
    simp only [P598.perimOf, P598.sideOf]
    simp [PrimaryLimit.perimeter, PrimaryLimit.node, hv']
  rw [this]; exact hper

/-- **Rooms.** -/
theorem rooms (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9)
    (x : RawSurfaceData Ω) (hx : IsSurface .free x) : ∀ᵐ ω ∂x.primary.law, ∀ a : S12.Address,
    DiskAt (surfaceInput x ω) a → ∀ A : Set ST1.Sphere,
      (Room (surfaceInput x ω) a A → ∀ᶠ j in atTop, ∀ d, finiteCaller (x.primary.finite j ω) a = some d →
        Within (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A) ∧
      (¬ Room (surfaceInput x ω) a A → ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ d, finiteCaller (x.primary.finite j ω) a = some d →
        Beyond (x.primary.finite j ω).2.1 d (gaugePlacement .marks x ω j) A δ) := by
  filter_upwards [P1587.outsideStaysOut h1 h3 hC h9 Ω x hx, P1587.limitCells h1 h3 Ω x hx] with ω hout hcell a ha A
  obtain ⟨v,hv,hpos,hper⟩ := limit_node ha
  have hout := hout a v ha.1 ha.2.1 hv hpos hper
  let g := gaugeMap .marks (x.sphere ω).1
  have hcore : P598.core .marks (surfaceInput x ω) a = g '' P1587.rawCore (surfaceInput x ω) a := rfl
  constructor
  · intro hR
    have hR' : closure A ⊆ g '' interior (P1587.rawCore (surfaceInput x ω) a) := by
      rw [g.image_interior, ← hcore]; exact hR
    have hK : IsCompact (g.symm '' closure A) := isClosed_closure.isCompact.image g.symm.continuous
    have hd : Disjoint (g.symm '' closure A) (spatialUpperLimit fun j => x.primary.placement ω j '' P1587.flagsOutside (x.primary.finite j ω) a) := by
      refine hout.mono_left ?_
      rintro _ ⟨y,hy,rfl⟩
      obtain ⟨z,hz,rfl⟩ := hR' hy
      rwa [g.symm_apply_apply]
    filter_upwards [compact_leaves hK hd] with j hj d hdj t ⟨y,⟨p,hp,hpy⟩,hy⟩
    by_contra ht
    have hno := disjoint_left.1 hj
    refine @hno (x.primary.placement ω j p) ⟨y,subset_closure hy,?_⟩ (mem_image_of_mem _ ?_)
    · rw [← hpy]; exact g.symm_apply_apply _
    · refine mem_iUnion₂.2 ⟨t,⟨d,hdj,fun hs => ht ?_⟩,hp⟩
      have hg := P873.good_caller hdj
      exact (hg.flags_iff t).2 ((hg.inside_iff t).1 hs)
  · intro hR δ hδ
    obtain ⟨y,hy,hy'⟩ := not_subset.1 hR
    have h2 : y ∈ closure (P598.core .marks (surfaceInput x ω) a)ᶜ := by rwa [closure_compl]
    obtain ⟨u,hu,hu'⟩ := Metric.mem_closure_iff.1 h2 (δ/2) (half_pos hδ)
    obtain ⟨w,hw,hw'⟩ := Metric.mem_closure_iff.1 hy (δ/2) (half_pos hδ)
    have h4 : Disjoint {g.symm u} (spatialUpperLimit fun j => finitePrimaryCell x.primary ω j a) := by
      refine disjoint_singleton_left.2 fun h5 => hu ?_
      rw [hcore]
      exact ⟨_,hcell a h5,g.apply_symm_apply u⟩
    filter_upwards [compact_leaves isCompact_singleton h4] with j hj d hdj
    refine ⟨u,?_,w,hw,?_⟩
    · rintro ⟨p,hp,hpu⟩
      refine disjoint_singleton_left.1 hj ?_
      unfold finitePrimaryCell
      rw [hdj]
      refine ⟨p,inner_cell _ _ hp,?_⟩
      rw [← hpu]; exact (g.symm_apply_apply _).symm
    · linarith [dist_triangle u y w, dist_comm y u]

end CriticalFK.P1948
#print axioms CriticalFK.P1948.rooms
