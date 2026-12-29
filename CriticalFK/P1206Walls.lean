import CriticalFK.P1206Window
import CriticalFK.P1065Defs
import CriticalFK.P1198

/-! P1206, 8: the wall data of a side under a homeomorphism: outer walls, direct
children, child cells, and the piecewise constant height. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1206
open S10 P1018 P1065 P1064

section
variable (f : ST3.Sphere ≃ₜ ST3.Sphere)

theorem trace_map (W : S10.Wall) : (mapWall f W).loop.trace = f '' W.loop.trace :=
  P38.loop_map_trace f W.loop

theorem occurs_map {S : WallSystem} {X : S10.Wall} :
    Occurs (mapSystem f S) X ↔ ∃ V, Occurs S V ∧ mapWall f V = X := by
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨V, hV, he⟩ := (P1063.mapSystem_eq_some f).1 hn
    exact ⟨V, ⟨n, hV⟩, he⟩
  · rintro ⟨V, hV, rfl⟩
    exact occurs_mapSystem hV

theorem trace_sub {W V : S10.Wall} (hW : W.Valid) (s : Side) :
    (mapWall f V).loop.trace ⊆ (mapWall f W).side s ↔ V.loop.trace ⊆ W.side s := by
  rw [trace_map, side_mapWall f hW, image_subset_image_iff f.injective]

theorem side_sub_map {W V : S10.Wall} (hW : W.Valid) (hV : V.Valid) (s t : Side) :
    (mapWall f V).side t ⊆ (mapWall f W).side s ↔ V.side t ⊆ W.side s := by
  rw [side_mapWall f hV, side_mapWall f hW, image_subset_image_iff f.injective]

theorem loop_ne {W V : S10.Wall} : (mapWall f V).loop ≠ (mapWall f W).loop ↔ V.loop ≠ W.loop :=
  (P1063.loop_map_injective f).ne_iff

theorem child_map {S : WallSystem} (hS : ValidSystem false S) {W V : S10.Wall}
    (hW : W.Valid) (hV : Occurs S V) (s : Side) :
    DirectChild (mapSystem f S) (mapWall f W) s (mapWall f V) ↔ DirectChild S W s V := by
  unfold DirectChild
  rw [trace_sub f hW]
  refine ⟨fun h => ⟨hV, h.2.1, fun ⟨X, hX, h1, h2, t, h3, h4⟩ => h.2.2 ?_⟩,
    fun h => ⟨occurs_mapSystem hV, h.2.1, fun ⟨X', hX', h1, h2, t, h3, h4⟩ => h.2.2 ?_⟩⟩
  · have hXv := (hS.1 X hX).1
    exact ⟨mapWall f X, occurs_mapSystem hX, (loop_ne f).2 h1, (trace_sub f hW s).2 h2, t,
      (trace_sub f hXv t).2 h3, (side_sub_map f hW hXv s t).2 h4⟩
  · obtain ⟨X, hX, rfl⟩ := (occurs_map f).1 hX'
    have hXv := (hS.1 X hX).1
    exact ⟨X, hX, (loop_ne f).1 h1, (trace_sub f hW s).1 h2, t,
      (trace_sub f hXv t).1 h3, (side_sub_map f hW hXv s t).1 h4⟩

theorem childAt_map {S : WallSystem} (hS : ValidSystem false S) {W : S10.Wall}
    (hW : W.Valid) (s : Side) (n : ℕ) (X : S10.Wall) (u : Side) :
    ChildAt (mapSystem f S) (mapWall f W) s n X u ↔
      ∃ V, ChildAt S W s n V u ∧ mapWall f V = X := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨V, hV, rfl⟩ := (P1063.mapSystem_eq_some f).1 h1
    have hVv := (hS.1 V ⟨n, hV⟩).1
    exact ⟨V, ⟨hV, (child_map f hS hW ⟨n, hV⟩ s).1 h2, (side_sub_map f hW hVv s u).1 h3⟩, rfl⟩
  · rintro ⟨V, ⟨h1, h2, h3⟩, rfl⟩
    exact ⟨(P1063.mapSystem_eq_some f).2 ⟨V, h1, rfl⟩, (child_map f hS hW ⟨n, h1⟩ s).2 h2,
      (side_sub_map f hW (hS.1 V ⟨n, h1⟩).1 s u).2 h3⟩

/-- The cells of slot `n`, read through the homeomorphism. -/
theorem cell_map {S : WallSystem} (hS : ValidSystem false S) {W : S10.Wall} (hW : W.Valid)
    (s : Side) (n : ℕ) (x : ST3.Sphere) :
    (∃ X u, ChildAt (mapSystem f S) (mapWall f W) s n X u ∧ x ∈ X.side u) ↔
      ∃ X u, ChildAt S W s n X u ∧ f.symm x ∈ X.side u := by
  have key : ∀ V : S10.Wall, V.Valid → ∀ u, (x ∈ (mapWall f V).side u ↔ f.symm x ∈ V.side u) :=
    fun V hV u => by rw [side_mapWall f hV, f.image_eq_preimage_symm]; rfl
  constructor
  · rintro ⟨X, u, h, hx⟩
    obtain ⟨V, hV, rfl⟩ := (childAt_map f hS hW s n X u).1 h
    exact ⟨V, u, hV, (key V (hS.1 V ⟨n, hV.1⟩).1 u).1 hx⟩
  · rintro ⟨V, u, hV, hx⟩
    exact ⟨mapWall f V, u, (childAt_map f hS hW s n _ u).2 ⟨V, hV, rfl⟩,
      (key V (hS.1 V ⟨n, hV.1⟩).1 u).2 hx⟩

theorem counting_map (S : WallSystem) :
    P203.wallCounting (mapSystem f S) = (P203.wallCounting S).map (mapWall f) := by
  have hm := P1063.measurable_mapWall f
  unfold P203.wallCounting
  rw [Measure.map_sum hm.aemeasurable]
  congr 1
  funext n
  rcases h : S n with _ | V
  · simp [mapSystem, h]
  · have h1 : Measure.dirac (mapWall f V) = (Measure.dirac V).map (mapWall f) :=
      (Measure.map_dirac' hm V).symm
    simpa [mapSystem, selectedWall, h] using h1

theorem outer_map {S : WallSystem} {W : S10.Wall} (hW : W.Valid) (s : Side) :
    (P203.wallCounting (mapSystem f S)).restrict {V | ¬ V.loop.trace ⊆ (mapWall f W).side s} =
      ((P203.wallCounting S).restrict {V | ¬ V.loop.trace ⊆ W.side s}).map (mapWall f) := by
  have hs : MeasurableSet {V : S10.Wall | ¬ V.loop.trace ⊆ (mapWall f W).side s} :=
    (P203.measurableSet_wallTrace_subset_open
      (P209.side_open (P204.wallImage_valid f hW) s)).compl
  rw [counting_map, Measure.restrict_map (P1063.measurable_mapWall f) hs]
  congr 2
  ext V
  exact not_congr (trace_sub f hW s)
end

section
variable (g : Generator) {S : WallSystem} {W : S10.Wall} {s : Side}

theorem sphere_side (hp : pole ∉ W.side s) : onSphere (sideWindow W s) = W.side s := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (P206.points_side W s).subset hz
  · intro hx
    rcases x with _ | z
    · exact (hp hx).elim
    · exact ⟨z, (P206.points_side W s).superset hx, rfl⟩

theorem sideWindow_map (hW : W.Valid) (hp : pole ∉ W.side s) :
    sideWindow (mapWall g.homeo W) s = mvW g (sideWindow W s) := by
  refine TopologicalSpace.Opens.ext (Set.ext fun z => ?_)
  show z ∈ points _ ↔ z ∈ points _
  rw [mem_mvW, sphere_side hp, P206.points_side, mem_preimage, side_mapWall g.homeo hW,
    g.homeo.image_eq_preimage_symm]
  rfl

theorem points_child (hS : ValidSystem false S) (W : S10.Wall) (s : Side) :
    points (childWindow S W s) = pt ⁻¹' {z | ∃ n X u, ChildAt S W s n X u ∧ z ∈ X.side u} := by
  have ho : IsOpen {z : ST3.Sphere | ∃ n X u, ChildAt S W s n X u ∧ z ∈ X.side u} := by
    have e : {z : ST3.Sphere | ∃ n X u, ChildAt S W s n X u ∧ z ∈ X.side u} =
        ⋃ n, ⋃ X, ⋃ u, ⋃ (_ : ChildAt S W s n X u), X.side u := by
      ext z; simp only [mem_iUnion, exists_prop]; rfl
    rw [e]
    exact isOpen_iUnion fun n => isOpen_iUnion fun X => isOpen_iUnion fun u =>
      isOpen_iUnion fun h => P209.side_open (hS.1 X ⟨n, h.1⟩).1 u
  exact (ho.preimage OnePoint.continuous_coe).interior_eq

theorem childWindow_map (hS : ValidSystem false S) (hW : W.Valid) (hp : pole ∉ W.side s) :
    childWindow (mapSystem g.homeo S) (mapWall g.homeo W) s = mvW g (childWindow S W s) := by
  refine TopologicalSpace.Opens.ext (Set.ext fun z => ?_)
  show z ∈ points _ ↔ z ∈ points _
  rw [mem_mvW, points_child (P1063.mapSystem_valid g.homeo hS)]
  simp only [mem_preimage, mem_ofPred_eq, cell_map g.homeo hS hW s]
  constructor
  · rintro ⟨n, X, u, h, hx⟩
    rcases hz : g.homeo.symm (pt z) with _ | w
    · rw [hz] at hx
      exact (hp (h.2.2 hx)).elim
    · rw [hz] at hx
      exact ⟨w, (points_child hS W s).superset ⟨n, X, u, h, hx⟩, rfl⟩
  · rintro ⟨w, hw, he⟩
    obtain ⟨n, X, u, h, hx⟩ := (points_child hS W s).subset hw
    exact ⟨n, X, u, h, he ▸ hx⟩

/-- The height of the moved cell at `z` is the old height at the old point. -/
theorem childValue_map (hS : ValidSystem false S) (hW : W.Valid) (κ : ℕ → ℝ) (c : ℝ) {z : ℂ}
    (hz : z ≠ 0) : childValue (mapSystem g.homeo S) (mapWall g.homeo W) s κ c z =
      childValue S W s κ c (g.backCoord z) := by
  have h : ∀ n, (∃ X u, ChildAt (mapSystem g.homeo S) (mapWall g.homeo W) s n X u ∧
      pt z ∈ X.side u) ↔ ∃ X u, ChildAt S W s n X u ∧ pt (g.backCoord z) ∈ X.side u := fun n => by
    rw [cell_map g.homeo hS hW, P1198.symm_pt g hz]
  have h' := funext fun n => propext (h n)
  unfold childValue
  simp only [h']

/-- The slot of the cell at `z`. -/
def tag (S : WallSystem) (W : S10.Wall) (s : Side) (z : ℂ) : Option ℕ :=
  if h : ∃ n X u, ChildAt S W s n X u ∧ pt z ∈ X.side u then some (Nat.find h) else none

theorem childValue_tag (κ : ℕ → ℝ) (c : ℝ) (z : ℂ) :
    childValue S W s κ c z = (tag S W s z).elim c κ := by
  unfold childValue tag
  split_ifs <;> rfl

theorem measurable_childValue (hS : ValidSystem false S) (κ : ℕ → ℝ) (c : ℝ) :
    Measurable (childValue S W s κ c) := by
  let A : ℕ → Set ℂ := fun n => {z | ∃ X u, ChildAt S W s n X u ∧ pt z ∈ X.side u}
  have hA : ∀ n, MeasurableSet (A n) := fun n => by
    have e : A n = ⋃ X, ⋃ u, ⋃ (_ : ChildAt S W s n X u), pt ⁻¹' X.side u := by
      ext z; simp only [mem_iUnion, exists_prop]; rfl
    rw [e]
    exact (isOpen_iUnion fun X => isOpen_iUnion fun u => isOpen_iUnion fun h =>
      (P209.side_open (hS.1 X ⟨n, h.1⟩).1 u).preimage OnePoint.continuous_coe).measurableSet
  have ht : Measurable (tag S W s) := by
    refine measurable_to_countable' fun o => ?_
    cases o with
    | none =>
      have e : tag S W s ⁻¹' {none} = ⋂ n, (A n)ᶜ := by
        ext z
        by_cases h : ∃ n X u, ChildAt S W s n X u ∧ pt z ∈ X.side u
        · obtain ⟨n, hn⟩ := id h
          simp only [mem_preimage, tag, dite_eq_left h, mem_singleton_iff, reduceCtorEq, mem_iInter,
            false_iff, not_forall]
          exact ⟨n, fun hc => hc hn⟩
        · simp only [mem_preimage, tag, dite_eq_right h, mem_singleton_iff, mem_iInter, true_iff]
          exact fun n hn => h ⟨n, hn⟩
      rw [e]
      exact MeasurableSet.iInter fun n => (hA n).compl
    | some n =>
      have e : tag S W s ⁻¹' {some n} = A n ∩ ⋂ m, ⋂ (_ : m < n), (A m)ᶜ := by
        ext z
        by_cases h : ∃ n X u, ChildAt S W s n X u ∧ pt z ∈ X.side u
        · simp only [mem_preimage, tag, dite_eq_left h, mem_singleton_iff, Option.some.injEq,
            mem_inter_iff, mem_iInter]
          exact (Nat.find_eq_iff h).trans Iff.rfl
        · simp only [mem_preimage, tag, dite_eq_right h, mem_singleton_iff, reduceCtorEq, false_iff]
          exact fun hn => h ⟨n, hn.1⟩
      rw [e]
      exact (hA n).inter (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (hA m).compl)
  have h2 : childValue S W s κ c = (fun o : Option ℕ => o.elim c κ) ∘ tag S W s :=
    funext fun z => childValue_tag κ c z
  rw [h2]
  exact (measurable_of_countable _).comp ht

theorem childValue_bound {κ : ℕ → ℝ} {c : ℝ}
    (hκ : ∀ n X, S n = some X → DirectChild S W s X →
      κ n = c + 2 * heightGap ∨ κ n = c - 2 * heightGap) (z : ℂ) :
    |childValue S W s κ c z| ≤ |c| + 2 * heightGap := by
  have h0 := heightGap_pos
  unfold childValue
  split_ifs with h
  · obtain ⟨X, u, h1, -⟩ := Nat.find_spec h
    rcases hκ _ X h1.1 h1.2.1 with e | e <;> rw [e, abs_le] <;>
      constructor <;> linarith [neg_abs_le c, le_abs_self c]
  · linarith

end
end CriticalFK.P1206
