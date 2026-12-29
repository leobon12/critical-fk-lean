import MoT.S12E2

/-! P439, part 6: the pasted map when one piece has a hole.

`Way x y φ φ' P Q E E' g g'`: `φ` is the map of the three arcs of `x` onto those of `y`, `φ'` its inverse; the pieces are `P i`, `Q i`; the chart of
the piece `i` of `x` goes off the closed set `E i` to the chart of the piece `i` of `y` off `E' i` by `g i`, with the inverse `g' i`; on the boundary
this is `φ`. Only the piece `i₀` has a hole. The pasted map `psi` is continuous off the hole, and the pasted map of the other direction is its inverse. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S12E1 MoT.S12E2
open scoped Classical

namespace CriticalFK.P439

attribute [local instance] Lib.CurveBorel.sphMetric

variable {x y : Weld} {φ φ' : SphereMap} {ι : Type} {P Q : ι → Piece} {E E' : ι → Set Sph} {g g' : ι → SphereMap} {i₀ : ι}

structure Way (x y : Weld) (φ φ' : SphereMap) (P Q : ι → Piece) (E E' : ι → Set Sph) (g g' : ι → SphereMap) (i₀ : ι) : Prop where
  piece : ∀ i, ∃ s, PieceOf x s (P i)
  piece' : ∀ i, ∃ s, PieceOf y s (Q i)
  inj : Function.Injective fun i => (P i).U
  inj' : Function.Injective fun i => (Q i).U
  cover : ∀ U, IsComp (half \ x.c.trace) U → ∃ i, (P i).U = U
  small : ∀ ε > 0, {i | ¬ ∀ u ∈ closure (P i).U, ∀ v ∈ closure (P i).U, dist u v ≤ ε}.Finite
  small' : ∀ ε > 0, {i | ¬ ∀ u ∈ closure (Q i).U, ∀ v ∈ closure (Q i).U, dist u v ≤ ε}.Finite
  sub : arcs x ⊆ closure half
  sub' : arcs y ⊆ closure half
  cont : ContinuousOn φ (arcs x)
  maps : MapsTo φ (arcs x) (arcs y)
  left : LeftInvOn φ' φ (arcs x)
  inner : ∀ z ∈ arcs x, (φ z ∈ half ↔ z ∈ half)
  top : φ pole = pole
  chord : MapsTo φ x.c.trace y.c.trace
  closed : ∀ i, IsClosed (E i)
  only : ∀ i, i ≠ i₀ → E i = ∅
  gsub' : ∀ i, E' i ⊆ closure half
  gcont : ∀ i, ContinuousOn (g i) (closure half \ E i)
  gmaps : ∀ i, MapsTo (g i) (closure half \ E i) (closure half \ E' i)
  gleft : ∀ i, LeftInvOn (g' i) (g i) (closure half \ E i)
  gid : ∀ i, i ≠ i₀ → g i = id
  ghalf : ∀ i, MapsTo (g i) (half \ E i) half
  bdry : ∀ i, ∀ w ∈ closure half, w ∉ half → w ∉ E i → φ ((P i).F w) = (Q i).F (g i w)
  /-- the boundary points of the hole of `y` are the images of those of the hole of `x` -/
  hole : ∀ i, ∀ w' ∈ E' i, w' ∉ half → ∃ w ∈ E i, w ∈ closure half ∧ w ∉ half ∧ φ' ((Q i).F w') = (P i).F w

/-- **The pasted map.** -/
def psi (x : Weld) (φ : SphereMap) (P Q : ι → Piece) (g : ι → SphereMap) (z : Sph) : Sph :=
  if z ∈ arcs x then φ z else
    if h : ∃ i, z ∈ (P i).U then (Q h.choose).F (g h.choose (InverseOn (P h.choose).F half z)) else z

theorem psi_arcs {z : Sph} (hz : z ∈ arcs x) : psi x φ P Q g z = φ z := ite_eq_left hz

theorem cont_union {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} {A B S : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (h1 : ContinuousOn f (A \ S)) (h2 : ContinuousOn f (B \ S)) : ContinuousOn f ((A ∪ B) \ S) := by
  have key : ∀ {A : Set X}, IsClosed A → ContinuousOn f (A \ S) → ∀ z ∉ S, ContinuousWithinAt f (A \ S) z := by
    intro A hA h z hz
    by_cases hzA : z ∈ A
    · exact h z ⟨hzA, hz⟩
    · exact continuousWithinAt_of_notMem_closure fun h' => hzA (hA.closure_eq ▸ closure_mono sdiff_subset h')
  intro z hz
  rw [union_sdiff_distrib]
  exact (key hA h1 z hz.2).union (key hB h2 z hz.2)

/-- A map is continuous on the image of a compact set, off the image of a part, if its composition with the parametrization is, off this part. -/
theorem cont_image_off {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    {K E : Set X} (hK : IsCompact K) {F : X → Y} (hF : ContinuousOn F K) {f : Y → Z} (hf : ContinuousOn (f ∘ F) (K \ E)) :
    ContinuousOn f (F '' K \ F '' (E ∩ K)) := by
  rw [continuousOn_iff_isClosed]
  intro t ht
  obtain ⟨u, hu, e⟩ := continuousOn_iff_isClosed.1 hf t ht
  refine ⟨F '' (u ∩ K), ((hK.inter_left hu).image_of_continuousOn (hF.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h, ⟨w, hw, rfl⟩, hn⟩
    have hwE : w ∉ E := fun h' => hn ⟨w, ⟨h', hw⟩, rfl⟩
    have h1 : w ∈ u ∩ (K \ E) := e ▸ ⟨h, hw, hwE⟩
    exact ⟨⟨w, ⟨h1.1, hw⟩, rfl⟩, ⟨w, hw, rfl⟩, hn⟩
  · rintro ⟨⟨w, hw, rfl⟩, h, hn⟩
    have hwE : w ∉ E := fun h' => hn ⟨w, ⟨h', hw.2⟩, rfl⟩
    have h1 : w ∈ (f ∘ F) ⁻¹' t ∩ (K \ E) := e ▸ ⟨hw.1, hw.2, hwE⟩
    exact ⟨h1.1, h, hn⟩

namespace Way

variable (W : Way x y φ φ' P Q E E' g g' i₀)
include W

theorem chart (i : ι) : ∃ a b, ChordChart (P i).F (P i).U a b := (W.piece i).elim fun _ h => piece_chart h
theorem chart' (i : ι) : ∃ a b, ChordChart (Q i).F (Q i).U a b := (W.piece' i).elim fun _ h => piece_chart h

theorem off (i : ι) {z : Sph} (hz : z ∈ (P i).U) : z ∉ arcs x := (W.piece i).elim fun _ h => piece_off h hz
theorem off' (i : ι) {z : Sph} (hz : z ∈ (Q i).U) : z ∉ arcs y := (W.piece' i).elim fun _ h => piece_off h hz

theorem uniq {i j : ι} {z : Sph} (hi : z ∈ (P i).U) (hj : z ∈ (P j).U) : i = j := by
  obtain ⟨s, hs⟩ := W.piece i
  obtain ⟨t, ht⟩ := W.piece j
  exact W.inj (comp_eq (piece_comp hs) (piece_comp ht) hi hj)

theorem uniq' {i j : ι} {z : Sph} (hi : z ∈ (Q i).U) (hj : z ∈ (Q j).U) : i = j := by
  obtain ⟨s, hs⟩ := W.piece' i
  obtain ⟨t, ht⟩ := W.piece' j
  exact W.inj' (comp_eq (piece_comp hs) (piece_comp ht) hi hj)

theorem in_half (i : ι) {w : Sph} (hw : w ∈ half) : (P i).F w ∈ (P i).U := by
  obtain ⟨_, _, c⟩ := W.chart i
  exact c.1.1.2.2.1.mapsTo hw

theorem in_half' (i : ι) {w : Sph} (hw : w ∈ half) : (Q i).F w ∈ (Q i).U := by
  obtain ⟨_, _, c⟩ := W.chart' i
  exact c.1.1.2.2.1.mapsTo hw

theorem on_arcs (i : ι) {w : Sph} (hw : w ∈ closure half) (hn : w ∉ half) : (P i).F w ∈ arcs x :=
  (W.piece i).elim fun _ h => piece_bdry h hw hn

theorem on_arcs' (i : ι) {w : Sph} (hw : w ∈ closure half) (hn : w ∉ half) : (Q i).F w ∈ arcs y :=
  (W.piece' i).elim fun _ h => piece_bdry h hw hn

/-- **In a piece the pasted map is the given map of the charts.** -/
theorem psi_piece (i : ι) {w : Sph} (hw : w ∈ closure half) (hE : w ∉ E i) :
    psi x φ P Q g ((P i).F w) = (Q i).F (g i w) := by
  by_cases h : w ∈ half
  · obtain ⟨_, _, c⟩ := W.chart i
    have hU := W.in_half i h
    have hex : ∃ j, (P i).F w ∈ (P j).U := ⟨i, hU⟩
    have hj : hex.choose = i := W.uniq hex.choose_spec hU
    have hinv : InverseOn (P i).F half ((P i).F w) = w := by
      have := Classical.epsilon_spec (p := fun u => u ∈ half ∧ (P i).F u = (P i).F w) ⟨w, h, rfl⟩
      exact c.1.1.2.2.1.injOn this.1 h this.2
    rw [psi, ite_eq_right (W.off i hU), dite_eq_left hex, hj, hinv]
  · rw [psi_arcs (W.on_arcs i hw h), W.bdry i w hw h hE]

theorem in_piece {z : Sph} (hz : z ∈ half) (hn : z ∉ x.c.trace) : ∃ i, ∃ w ∈ half, (P i).F w = z := by
  obtain ⟨i, hi⟩ := W.cover _ ⟨z, ⟨hz, hn⟩, rfl⟩
  obtain ⟨_, _, c⟩ := W.chart i
  exact ⟨i, c.1.1.2.2.1.surjOn (hi ▸ mem_connectedComponentIn ⟨hz, hn⟩)⟩

/-- A point of the closed half-plane is on the arcs or inside a piece. -/
theorem cases {z : Sph} (hz : z ∈ closure half) : z ∈ arcs x ∨ ∃ i, ∃ w ∈ half, (P i).F w = z := by
  by_cases h : z ∈ arcs x
  · exact Or.inl h
  · refine Or.inr (W.in_piece ?_ fun h' => h (Or.inl h'))
    rcases Lib.N53_1Fin.closure_half_cases hz with h' | rfl | ⟨r, rfl⟩
    · exact h'
    · exact absurd (Or.inr (Or.inl rfl)) h
    · exact absurd (Or.inr (Or.inr ⟨r, rfl⟩)) h

theorem piece_sub_half (i : ι) : (P i).F '' closure half ⊆ closure half := by
  obtain ⟨s, hs⟩ := W.piece i
  obtain ⟨_, _, c⟩ := W.chart i
  rw [chart_closure c]
  exact closure_mono fun z hz => (piece_sub hs hz).1

theorem piece_sub_half' (i : ι) : (Q i).F '' closure half ⊆ closure half := by
  obtain ⟨s, hs⟩ := W.piece' i
  obtain ⟨_, _, c⟩ := W.chart' i
  rw [chart_closure c]
  exact closure_mono fun z hz => (piece_sub hs hz).1

theorem not_hole {i : ι} {w : Sph} (hw : w ∈ closure half) (h : (P i).F w ∉ (P i₀).F '' E i₀) : w ∉ E i := by
  intro h'
  rcases eq_or_ne i i₀ with rfl | hi
  · exact h ⟨w, h', rfl⟩
  · rw [W.only i hi] at h'; exact h'

/-- **The pasted map is continuous off the hole.** -/
theorem psi_cont (hE : E i₀ ⊆ closure half) : ContinuousOn (psi x φ P Q g) (closure half \ (P i₀).F '' E i₀) := by
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have cl : ∀ i, (P i).F '' closure half = closure (P i).U := fun i => by
    obtain ⟨_, _, c⟩ := W.chart i; exact chart_closure c
  have cl' : ∀ i, (Q i).F '' closure half = closure (Q i).U := fun i => by
    obtain ⟨_, _, c⟩ := W.chart' i; exact chart_closure c
  -- the arcs with the pieces without a hole
  have h1 : ContinuousOn (psi x φ P Q g) (arcs x ∪ ⋃ i : {i // i ≠ i₀}, (P i).F '' closure half) := by
    have hp : ∀ i : {i // i ≠ i₀}, ∀ w ∈ closure half, psi x φ P Q g ((P i).F w) = (Q i).F w := fun i w hw => by
      rw [W.psi_piece i hw (by rw [W.only i i.2]; exact notMem_empty _), W.gid i i.2]; rfl
    refine paste_cont (arcs_closed x) (fun i => cl i ▸ isClosed_closure) (W.cont.congr fun z hz => psi_arcs hz)
      (fun i => ?_) (fun i => ?_) (fun ε hε => ?_) fun ε hε => ?_
    · obtain ⟨_, _, c1⟩ := W.chart i
      obtain ⟨_, _, c2⟩ := W.chart' i
      exact cont_image hK c1.1.2 (c2.1.2.congr fun w hw => hp i w hw)
    · exact ⟨_, mem_image_of_mem _ Lib.N1_1.pole_mem_closure_half, W.on_arcs i Lib.N1_1.pole_mem_closure_half pole_not_half⟩
    · refine ((W.small ε hε).preimage (f := fun i : {i // i ≠ i₀} => (i : ι)) Subtype.val_injective.injOn).subset fun i hi h => hi ?_
      rw [cl i]; exact h
    · refine ((W.small' ε hε).preimage (f := fun i : {i // i ≠ i₀} => (i : ι)) Subtype.val_injective.injOn).subset fun i hi h => hi ?_
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      rw [hp i u hu, hp i v hv]
      exact h _ (cl' i ▸ mem_image_of_mem _ hu) _ (cl' i ▸ mem_image_of_mem _ hv)
  -- the piece with the hole
  have h2 : ContinuousOn (psi x φ P Q g) ((P i₀).F '' closure half \ (P i₀).F '' E i₀) := by
    obtain ⟨_, _, c1⟩ := W.chart i₀
    obtain ⟨_, _, c2⟩ := W.chart' i₀
    have := cont_image_off hK c1.1.2 (E := E i₀) (f := psi x φ P Q g)
      ((c2.1.2.comp (W.gcont i₀) ((W.gmaps i₀).mono_right sdiff_subset)).congr fun w hw => W.psi_piece i₀ hw.1 hw.2)
    rwa [inter_eq_left.2 hE] at this
  have hU : arcs x ∪ ⋃ i : {i // i ≠ i₀}, (P i).F '' closure half = closure half \ (P i₀).U := by
    refine Subset.antisymm (union_subset (fun z hz => ⟨W.sub hz, fun h => W.off i₀ h hz⟩) (iUnion_subset fun i => ?_)) ?_
    · rintro _ ⟨w, hw, rfl⟩
      refine ⟨W.piece_sub_half i ⟨w, hw, rfl⟩, fun h => ?_⟩
      by_cases hh : w ∈ half
      · exact i.2 (W.uniq (W.in_half i hh) h)
      · exact W.off i₀ h (W.on_arcs i hw hh)
    · rintro z ⟨hz, hn⟩
      rcases W.cases hz with h | ⟨i, w, hw, rfl⟩
      · exact Or.inl h
      · exact Or.inr (mem_iUnion.2 ⟨⟨i, fun h => hn (h ▸ W.in_half i hw)⟩, w, subset_closure hw, rfl⟩)
  have hc : IsClosed (arcs x ∪ ⋃ i : {i // i ≠ i₀}, (P i).F '' closure half) := by
    obtain ⟨_, _, c1⟩ := W.chart i₀
    rw [hU]; exact isClosed_closure.sdiff c1.1.1.2.1.1
  refine (cont_union hc (cl i₀ ▸ isClosed_closure : IsClosed ((P i₀).F '' closure half)) (h1.mono sdiff_subset) h2).mono ?_
  refine sdiff_subset_sdiff_left fun z hz => ?_
  by_cases h : z ∈ (P i₀).U
  · exact Or.inr (cl i₀ ▸ subset_closure h)
  · exact Or.inl (hU ▸ ⟨hz, h⟩)

/-- The pasted map goes from the outside of the one hole to the outside of the other. -/
theorem psi_maps : MapsTo (psi x φ P Q g) (closure half \ (P i₀).F '' E i₀) (closure half \ (Q i₀).F '' E' i₀) := by
  rintro z ⟨hz, hn⟩
  rcases W.cases hz with h | ⟨i, w, hw, rfl⟩
  · rw [psi_arcs h]
    refine ⟨W.sub' (W.maps h), ?_⟩
    rintro ⟨w', hw', e⟩
    by_cases hh : w' ∈ half
    · exact W.off' i₀ (W.in_half' i₀ hh) (e ▸ W.maps h)
    · obtain ⟨w, hw, -, -, e'⟩ := W.hole i₀ w' hw' hh
      rw [e, W.left h] at e'
      exact hn ⟨w, hw, e'.symm⟩
  · have hE := W.not_hole (subset_closure hw) hn
    have hg := W.ghalf i ⟨hw, hE⟩
    rw [W.psi_piece i (subset_closure hw) hE]
    refine ⟨W.piece_sub_half' i ⟨_, subset_closure hg, rfl⟩, ?_⟩
    rintro ⟨w', hw', e⟩
    by_cases hh : w' ∈ half
    · obtain rfl := W.uniq' (W.in_half' i₀ hh) (e ▸ W.in_half' i hg)
      obtain ⟨_, _, c2⟩ := W.chart' i₀
      have := c2.1.1.2.2.1.injOn hh hg e
      exact (W.gmaps i₀ ⟨subset_closure hw, hE⟩).2 (this ▸ hw')
    · exact W.off' i (W.in_half' i hg) (e ▸ W.on_arcs' i₀ (W.gsub' i₀ hw') hh)

/-- Interior points go to interior points. -/
theorem psi_half {z : Sph} (hz : z ∈ half) (hn : z ∉ (P i₀).F '' E i₀) : psi x φ P Q g z ∈ half := by
  rcases W.cases (subset_closure hz) with h | ⟨i, w, hw, rfl⟩
  · rw [psi_arcs h]; exact (W.inner z h).2 hz
  · have hE := W.not_hole (subset_closure hw) hn
    rw [W.psi_piece i (subset_closure hw) hE]
    obtain ⟨s, hs⟩ := W.piece' i
    exact (piece_sub hs (W.in_half' i (W.ghalf i ⟨hw, hE⟩))).1

/-- **The pasted map of the other direction is the inverse.** -/
theorem psi_left (W' : Way y x φ' φ Q P E' E g' g i₀) {z : Sph} (hz : z ∈ closure half) (hn : z ∉ (P i₀).F '' E i₀) :
    psi y φ' Q P g' (psi x φ P Q g z) = z := by
  rcases W.cases hz with h | ⟨i, w, hw, rfl⟩
  · rw [psi_arcs h, psi_arcs (W.maps h), W.left h]
  · have hE := W.not_hole (subset_closure hw) hn
    have hw' : w ∈ closure half \ E i := ⟨subset_closure hw, hE⟩
    rw [W.psi_piece i hw'.1 hE, W'.psi_piece i (W.gmaps i hw').1 (W.gmaps i hw').2, W.gleft i hw']

theorem psi_top : psi x φ P Q g pole = pole := by rw [psi_arcs (Or.inr (Or.inl rfl)), W.top]

end Way

end CriticalFK.P439
