import CriticalFK.P211Comp
import CriticalFK.P211Side
import CriticalFK.P202Nest
import CriticalFK.P212Contact

/-! P211: the cells of the full layer on a bounded side of a wall are the inner sides of its direct children. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P211
open S10

/-- A window which is the inner side of a wall. -/
def EW (S : WallSystem) (E : Window) : Prop := ∃ V, Occurs S V ∧ ∃ q, V.side q = onSphere E

theorem other_ne {s t : Side} (h : s ≠ t) (W : Wall) (hW : W.Valid) : P209.TwoSides W.loop.trace (W.side s) (W.side t) := by
  have h1 := P209.wall_sides hW
  cases s <;> cases t <;> first | exact absurd rfl h | exact h1 | exact h1.symm

theorem exists_other (s : Side) : ∃ t, s ≠ t := by cases s; exacts [⟨.right, by simp⟩, ⟨.left, by simp⟩]

theorem side_two {W : Wall} (hW : W.Valid) (s : Side) : ∃ t, P209.TwoSides W.loop.trace (W.side s) (W.side t) :=
  let ⟨t, h⟩ := exists_other s; ⟨t, other_ne h W hW⟩

theorem pt_mem {A : Set ℂ} {z : ℂ} : pt z ∈ pt '' A ↔ z ∈ A :=
  ⟨fun ⟨_, hw, he⟩ => P202.pt_inj he ▸ hw, fun h => ⟨z, h, rfl⟩⟩

theorem inj_pt : Function.Injective (pt : ℂ → Sph) := fun _ _ h => P202.pt_inj h

theorem cont_pt : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe

/-- The boundary of a window, read on the sphere, when the window is bounded. -/
theorem frontier_onSphere {E : Window} (hb : Bornology.IsBounded (points E)) :
    frontier (onSphere E) = pt '' frontier (points E) := by
  have hcl : closure (onSphere E) = pt '' closure (points E) :=
    (image_closure_of_isCompact hb.isCompact_closure cont_pt.continuousOn).symm
  have hf : frontier (points E) = closure (points E) \ points E := IsOpen.frontier_eq E.isOpen
  rw [(isOpen_onSphere' E).frontier_eq, hcl, hf, image_sdiff inj_pt]
  rfl
where isOpen_onSphere' (E : Window) : IsOpen (onSphere E) := OnePoint.isOpenEmbedding_coe.isOpenMap _ E.isOpen

theorem closure_onSphere {E : Window} (hb : Bornology.IsBounded (points E)) :
    closure (onSphere E) = pt '' closure (points E) :=
  (image_closure_of_isCompact hb.isCompact_closure cont_pt.continuousOn).symm

theorem onSphere_mono {D E : Window} (h : points D ⊆ points E) : onSphere D ⊆ onSphere E := image_mono h

theorem onSphere_inj {D E : Window} (h : onSphere D = onSphere E) : D = E :=
  TopologicalSpace.Opens.ext (image_injective.2 inj_pt h)

section
variable {p : Bool} {S : WallSystem} (hS : ValidSystem p S) {W : Wall} (hW : W.Valid) {s : Side}
include hS hW

/-- A direct child has an inner side. -/
theorem exists_inner {V : Wall} (h : DirectChild S W s V) : ∃ t, V.side t ⊆ W.side s := by
  have hV := P202.valid_of hS h.1
  have hd : Disjoint W.loop.trace V.loop.trace := ((P202.side_disj hW s).mono_left h.2.1).symm
  obtain ⟨t', ht'⟩ := P202.exists_side hV (P202.trace_connected hW).isPreconnected hd
  obtain ⟨t, ht⟩ := side_two hV t'
  refine ⟨t, ?_⟩
  have hc : IsConnected (V.side t ∪ V.loop.trace) := P202.side_union_connected hV t
  have h1 : Disjoint (V.side t ∪ V.loop.trace) W.loop.trace :=
    disjoint_union_left.2 ⟨ht.disj.symm.mono_right ht', hd.symm⟩
  obtain ⟨x, hx⟩ := (P202.trace_connected hV).nonempty
  exact subset_union_left.trans (P202.sub_side hW hc.isPreconnected h1 ⟨x, Or.inr hx, h.2.1 hx⟩)

omit hS hW in
theorem side_eq_onSphere {V : Wall} (hV : V.Valid) (hb : pole ∉ W.side s) {t : Side} (ht : V.side t ⊆ W.side s) :
    onSphere (sideWindow V t) = V.side t := by
  show pt '' points (sideWindow V t) = _
  rw [P209.points_sideWindow hV t]
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩; exact hz
  · intro hx
    cases x using OnePoint.rec with
    | infty => exact (hb (ht hx)).elim
    | coe z => exact ⟨z, hx, rfl⟩

omit hS hW in
theorem side_window_conn {V : Wall} (hV : V.Valid) (hb : pole ∉ W.side s) {t : Side} (ht : V.side t ⊆ W.side s) :
    (points (sideWindow V t)).Nonempty ∧ IsPreconnected (points (sideWindow V t)) := by
  have he := side_eq_onSphere hV hb ht
  obtain ⟨B, hB⟩ := P205.side_twoSides hV t
  rw [← he] at hB
  refine ⟨image_nonempty.1 hB.connA.nonempty, ?_⟩
  exact (OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image).1 hB.connA.isPreconnected

variable {A : Layer} (hb : Bornology.IsBounded (points (sideWindow W s)))
  (hA : pt '' A.trace = sideCarpet S W s \ {pole})
include hb hA

/-- The inner side of a direct child is a cell. -/
theorem child_cell {V : Wall} (h : DirectChild S W s V) {t : Side} (ht : V.side t ⊆ W.side s) :
    ∃ n, CellIndex (sideWindow W s) A n ∧ sideWindow V t = cell (sideWindow W s) A n := by
  have hV := P202.valid_of hS h.1
  have hp := bounded_no_pole hW hb
  have he := side_eq_onSphere hV hp ht
  obtain ⟨hne, hcn⟩ := side_window_conn hV hp ht
  have hsub : points (sideWindow V t) ⊆ points (sideWindow W s) := by
    rw [P209.points_sideWindow hV, P209.points_sideWindow hW]; exact preimage_mono ht
  refine is_cell hne hcn hsub ?_ ?_
  · refine disjoint_left.2 fun z hz hzA => ?_
    have h1 : pt z ∈ sideCarpet S W s := (hA ▸ (pt_mem.2 hzA) : pt z ∈ sideCarpet S W s \ {pole}).1
    refine h1.2 ?_
    simp only [mem_iUnion, exists_prop]
    exact ⟨V, h, t, ht, he ▸ pt_mem.2 hz⟩
  · intro z hz
    have h1 : pt z ∈ frontier (onSphere (sideWindow V t)) := P212.frontier_pt hz
    obtain ⟨B, hB⟩ := P205.side_twoSides hV t
    rw [he, hB.frontierA] at h1
    have h2 : pt z ∈ sideCarpet S W s \ {pole} :=
      ⟨P202.trace_sub_sideCarpet hS h h1, OnePoint.coe_ne_infty z⟩
    rw [← hA] at h2
    exact pt_mem.1 h2

/-- Every cell is the inner side of a direct child. -/
theorem cell_child {n : ℕ} (hn : CellIndex (sideWindow W s) A n) :
    ∃ V t, DirectChild S W s V ∧ V.side t ⊆ W.side s ∧ sideWindow V t = cell (sideWindow W s) A n ∧
      V.side t = onSphere (cell (sideWindow W s) A n) := by
  have hz := cell_nonempty hn
  have h1 := P214.cell_subset (sideWindow W s) A n hz
  set z := rationalPoint n
  have h2 : pt z ∉ sideCarpet S W s := fun h => h1.2 (pt_mem.1 (hA ▸ ⟨h, OnePoint.coe_ne_infty z⟩))
  have h3 : pt z ∈ W.side s := by
    have := h1.1
    rwa [P209.points_sideWindow hW] at this
  have h4 : pt z ∈ ⋃ V, ⋃ (_ : DirectChild S W s V), ⋃ t, ⋃ (_ : V.side t ⊆ W.side s), V.side t := by
    by_contra h; exact h2 ⟨subset_closure h3, h⟩
  simp only [mem_iUnion, exists_prop] at h4
  obtain ⟨V, hV, t, ht, hzV⟩ := h4
  have hVv := P202.valid_of hS hV.1
  obtain ⟨m, hm, e⟩ := child_cell hS hW hb hA hV ht
  have h5 : z ∈ points (sideWindow V t) := by rw [P209.points_sideWindow hVv]; exact hzV
  have : n = m := P202.cell_unique hz (e ▸ h5)
  subst this
  exact ⟨V, t, hV, ht, e, by rw [← e, side_eq_onSphere hVv (bounded_no_pole hW hb) ht]⟩

theorem cell_ew {n : ℕ} (hn : CellIndex (sideWindow W s) A n) : EW S (cell (sideWindow W s) A n) :=
  let ⟨V, t, h, _, _, e⟩ := cell_child hS hW hb hA hn; ⟨V, h.1, t, e⟩
end

/-- **The first step**: the cells of the asymmetric layer are walls of the other parity. -/
theorem parent_cell {p q : Bool} {S T : WallSystem} (_ : ValidSystem q T) (hS : ValidSystem p S) {W P : Wall}
    (hW : W.Valid) {s r : Side} (hb : Bornology.IsBounded (points (sideWindow W s)))
    (hP : EnclosingParent S (W.side s) P r) (hx : ∀ V, Occurs S V → NoCrossing V W) {A : Layer}
    (hA : (closure (W.side s) ∩ (sideCarpet S P r ∪ W.loop.trace)) \ {pole} = pt '' A.trace) {n : ℕ}
    (hn : CellIndex (sideWindow W s) A n) : EW S (cell (sideWindow W s) A n) := by
  have hz := cell_nonempty hn
  have h1 := P214.cell_subset (sideWindow W s) A n hz
  set z := rationalPoint n with hzdef
  have hPv := P202.valid_of hS hP.1
  have hzp : pt z ≠ pole := OnePoint.coe_ne_infty z
  have h3 : pt z ∈ W.side s := by
    have := h1.1
    rwa [P209.points_sideWindow hW] at this
  have h2 : pt z ∉ sideCarpet S P r := fun h =>
    h1.2 (pt_mem.1 (hA ▸ ⟨⟨subset_closure h3, Or.inl h⟩, hzp⟩))
  have h4 : pt z ∈ ⋃ V, ⋃ (_ : DirectChild S P r V), ⋃ t, ⋃ (_ : V.side t ⊆ P.side r), V.side t := by
    by_contra h; exact h2 ⟨hP.2.1 (subset_closure h3), h⟩
  simp only [mem_iUnion, exists_prop] at h4
  obtain ⟨V, hV, t, ht, hzV⟩ := h4
  have hVv := P202.valid_of hS hV.1
  obtain ⟨s', hs'⟩ := side_two hW s
  obtain ⟨t', ht'⟩ := side_two hVv t
  obtain ⟨r', hr'⟩ := side_two hPv r
  -- the position of the loop
  have hpos : V.loop.trace ⊆ closure (W.side s) ∨ V.loop.trace ⊆ closure (W.side s') := by
    have hss : s ≠ s' := fun e => by
      subst e; exact hs'.connA.nonempty.elim fun x hx => hs'.disj.le_bot ⟨hx, hx⟩
    have := hx V hV.1
    cases s <;> cases s' <;> first
      | exact absurd rfl hss
      | exact this
      | exact this.symm
  have hin : V.side t ⊆ W.side s := by
    rcases hpos with h | h
    · have hd : Disjoint (W.side s') V.loop.trace :=
        (hs'.disj.symm.closure_right hs'.openB).mono_right h
      rcases ht'.side_of hs'.connB.isPreconnected hd with h5 | h5
      · exfalso
        obtain ⟨x, hx⟩ := hr'.connB.nonempty
        have h6 : closure (W.side s) ∪ W.side s' ⊆ closure (P.side r) :=
          union_subset hP.2.1 ((h5.trans ht).trans subset_closure)
        have h7 : x ∈ closure (W.side s) ∪ W.side s' := by
          rw [hs'.closureA]
          by_cases hxT : x ∈ W.loop.trace
          · exact Or.inl (Or.inr hxT)
          · rcases (hs'.union ▸ hxT : x ∈ W.side s ∪ W.side s') with h | h
            · exact Or.inl (Or.inl h)
            · exact Or.inr h
        exact (hr'.disj.symm.closure_right hr'.openB).le_bot ⟨hx, h6 h7⟩
      · refine P202.sub_side hW ht'.connA.isPreconnected ?_ ⟨_, hzV, h3⟩
        have h6 : Disjoint (V.side t) (closure (W.side s')) :=
          (ht'.disj.mono_right h5).closure_right ht'.openA
        exact h6.mono_right hs'.clB
    · exfalso
      have hd : Disjoint (W.side s) V.loop.trace := (hs'.disj.closure_right hs'.openA).mono_right h
      have h5 := P202.sub_side hVv hs'.connA.isPreconnected hd ⟨_, h3, hzV⟩
      exact hP.2.2 ⟨V, t, hV, h5, ht⟩
  have hp := bounded_no_pole hW hb
  have he : onSphere (sideWindow V t) = V.side t := side_eq_onSphere hVv hp hin
  obtain ⟨hne, hcn⟩ := side_window_conn hVv hp hin
  have hsub : points (sideWindow V t) ⊆ points (sideWindow W s) := by
    rw [P209.points_sideWindow hVv, P209.points_sideWindow hW]; exact preimage_mono hin
  obtain ⟨m, hm, e⟩ : ∃ m, CellIndex (sideWindow W s) A m ∧ sideWindow V t = cell (sideWindow W s) A m := by
    refine is_cell hne hcn hsub ?_ ?_
    · refine disjoint_left.2 fun w hw hwA => ?_
      have h5 : pt w ∈ V.side t := he ▸ pt_mem.2 hw
      have h6 := (hA.symm ▸ pt_mem.2 hwA : pt w ∈ (closure (W.side s) ∩ (sideCarpet S P r ∪ W.loop.trace)) \ {pole})
      rcases h6.1.2 with h7 | h7
      · refine h7.2 ?_
        simp only [mem_iUnion, exists_prop]
        exact ⟨V, hV, t, ht, h5⟩
      · exact (P202.side_disj hW s).le_bot ⟨hin h5, h7⟩
    · intro w hw
      have h5 : pt w ∈ frontier (onSphere (sideWindow V t)) := P212.frontier_pt hw
      rw [he, ht'.frontierA] at h5
      refine pt_mem.1 (hA ▸ ⟨⟨?_, Or.inl (P202.trace_sub_sideCarpet hS hV h5)⟩, OnePoint.coe_ne_infty w⟩)
      exact closure_mono hin (ht'.clA h5)
  have h5 : z ∈ points (sideWindow V t) := by rw [P209.points_sideWindow hVv]; exact hzV
  have : n = m := P202.cell_unique hz (e ▸ h5)
  subst this
  exact ⟨V, hV.1, t, by rw [← e, he]⟩

end CriticalFK.P211
