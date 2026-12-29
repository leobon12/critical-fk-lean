import CriticalFK.P989Plan
import CriticalFK.P468Addresses

/-! P1032: a terminal disk which meets a bead is contained in one immediate piece of the bead. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped Classical
namespace CriticalFK.P1032
open P989 S44 S49
open MoT.S13C0

theorem region_of_dom {v : Node} {z : Sph} (hz : z ∈ dom v) : value z ∈ v.region := by
  obtain ⟨y, ⟨a, ha, rfl⟩, rfl⟩ := hz
  exact ⟨a, ha, rfl⟩

theorem piece_dom_subset {s t : Side} {c : Curve} {v w : Node} {k : ℕ}
    (hw : v.piece s t c k = some w) : dom w ⊆ dom v := by
  obtain ⟨p, hp, hc, _, _⟩ := P468.piece_entry hw
  rintro z ⟨y, hy, rfl⟩
  exact ⟨p.F y, S13S1.sub_half hp ((hp.2 .left).1.1.1.2.2.1.mapsTo hy), by rw [hc]; rfl⟩

/-- Ancestors contain their descendants, on the sphere. -/
theorem ancestor_dom {s : Side} {x : Duo} (ρ τ : List ℕ) {v : Node}
    (hv : bead s x (ρ ++ τ) = some v) : ∃ u, bead s x τ = some u ∧ dom v ⊆ dom u := by
  induction ρ generalizing v with
  | nil => exact ⟨v, hv, Subset.rfl⟩
  | cons k ρ ih =>
    obtain ⟨w, hw, hv⟩ := Option.bind_eq_some_iff.1 hv
    obtain ⟨u, hu, hwu⟩ := ih hw
    exact ⟨u, hu, (piece_dom_subset hv).trans hwu⟩

theorem cell_bead_dom {s : Side} {x : Duo} {σ : List ℕ} {v : Node}
    (hv : cell s x σ = some v) : ∃ u, bead s x σ = some u ∧ dom v ⊆ dom u := by
  obtain ⟨_, u, k, hu, hv⟩ := P468.cell_entry hv
  exact ⟨u, hu, piece_dom_subset hv⟩

/-- The next bead is an occupied piece. -/
theorem child_part {s : Side} {x : Duo} {σ : List ℕ} {k : ℕ} {v u : Node}
    (hv : bead s x σ = some v) (hu : bead s x (k :: σ) = some u) :
    occupied s σ v (if σ = [] then s else s.opp, k) ∧
      dom u = part s σ v (if σ = [] then s else s.opp, k) := by
  have e := S49.bead_cons s x k σ
  rw [hv, Option.bind_some, hu] at e
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 e.symm
  exact ⟨by unfold occupied; rw [hp]; rfl, rfl⟩

/-- The disk of a bead is an occupied piece. -/
theorem cell_part {s : Side} {x : Duo} {σ : List ℕ} {v w : Node}
    (hv : bead s x σ = some v) (hw : cell s x σ = some w) :
    ∃ q, occupied s σ v q ∧ dom w = part s σ v q := by
  obtain ⟨hσ, u, k, hu, hw⟩ := P468.cell_entry hw
  obtain rfl : v = u := Option.some.inj (hv.symm.trans hu)
  have hl : σ.length ≠ 0 := fun h => hσ (List.length_eq_zero_iff.1 h)
  have e : nodeLists s σ.length v s = cutList s s.opp v.duo (nodeLine s σ.length v.duo.2) := by
    unfold nodeLists; rw [ite_eq_right hl]
  unfold Node.piece at hw
  rw [← e] at hw
  obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hw
  exact ⟨(s, k), by unfold occupied; rw [hp]; rfl, rfl⟩

/-- Pieces on opposite sides of one good cut are disjoint, with any bank for the numbering of each list. -/
theorem opposite_disjoint {b : Side → Side} {x : Duo} {c : Curve} (hc : S41.GoodCut 2 (x.1, c))
    {s s' : Side} (hs : s ≠ s') {k j : ℕ} (hk : ((cutList s (b s) x c).out k).isSome)
    (hj : ((cutList s' (b s') x c).out j).isSome) :
    Disjoint ((cutList s (b s) x c).piece k).U ((cutList s' (b s') x c).piece j).U := by
  obtain ⟨d₀, hd₀⟩ := hc.2.2.1
  let d : Side → CutData := fun r =>
    if ∃ m, ((cutList r (b r) x c).out m).isSome then cutList r (b r) x c else d₀ r
  have hd : S41.IsCut 2 (S41.Cut.raw (x.1, c)) d := fun r => by
    dsimp only [d]
    split_ifs with H
    · obtain ⟨m, hm⟩ := H
      exact (P468.cutList_spec hm).1
    · exact hd₀ r
  have ek : d s = cutList s (b s) x c := ite_eq_left ⟨k, hk⟩
  have ej : d s' = cutList s' (b s') x c := ite_eq_left ⟨j, hj⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.1 hj
  have hU := (Sk15.piece_geom (P468.cutList_entry hp).1).1
  have hU' := (Sk15.piece_geom (P468.cutList_entry hp').1).1
  refine disjoint_left.2 fun z hz hz' => hs ?_
  have he := Sk15.comp_eq_of_mem hU hU' hz hz'
  have hsingle : S41.Cut.raw (x.1, c) 0 = some (0, x.1, fun _ => c) := by
    simp [S41.Cut.raw, RawChain.single]
  obtain ⟨q, _, hq⟩ := (hc.2.2.2 d hd).1 0 0 x.1 (fun _ => c) hsingle _ hU
  have h1 : (s, k) = q := hq _ (by
    dsimp only; rw [ek]; exact ⟨hk, P468.cutList_idx hk, rfl⟩)
  have h2 : (s', j) = q := hq _ (by
    dsimp only; rw [ej]; exact ⟨hj, P468.cutList_idx hj, he.symm⟩)
  exact congrArg Prod.fst (h1.trans h2.symm)

/-- First beads on the two sides of the trunk are disjoint. -/
theorem first_disjoint {x : Duo} (hg : good x) {s t : Side} (hs : s ≠ t) {k j : ℕ} {u u' : Node}
    (hu : bead s x [k] = some u) (hu' : bead t x [j] = some u') : Disjoint (dom u) (dom u') := by
  have hc : S41.GoodCut 2 (x.1, S44.line x.2) := by
    simpa [nodeLine] using (hg s [] ⟨0, x, id⟩ rfl).good
  have key : ∀ {r : Side} {m : ℕ} {y : Node}, bead r x [m] = some y →
      ((cutList r r.opp x (S44.line x.2)).out m).isSome ∧
        dom y = ((cutList r r.opp x (S44.line x.2)).piece m).U := by
    intro r m y hy
    have h0 : bead r x [] = some ⟨0, x, id⟩ := rfl
    obtain ⟨ho, hd⟩ := child_part h0 hy
    have e : nodeLists r 0 ⟨0, x, id⟩ r = cutList r r.opp x (S44.line x.2) := by
      simp [nodeLists, nodeLine]
    have ho' : ((nodeLists r 0 ⟨0, x, id⟩ r).out m).isSome := ho
    have hd' : dom y = ((nodeLists r 0 ⟨0, x, id⟩ r).piece m).F '' half := hd
    rw [(P609.piece_facts ho').1] at hd'
    rw [e] at ho' hd'
    exact ⟨ho', hd'⟩
  obtain ⟨h1, e1⟩ := key hu
  obtain ⟨h2, e2⟩ := key hu'
  rw [e1, e2]
  exact opposite_disjoint (b := Side.opp) hc hs h1 h2

theorem Gap1_of : CriticalFK.P989.Gap1 := by
  intro x hg s σ v t τ w hv hw hov
  obtain ⟨z, hzv, hzw⟩ := not_disjoint_iff.1 hov
  have hgood : ∀ r σ v, bead r x σ = some v → GoodNode r σ.length v :=
    fun r σ v h => (hg r σ v h).goodNode
  obtain ⟨u, hu, hwu⟩ := cell_bead_dom hw
  have hτ := (P468.cell_entry hw).1
  rcases eq_or_ne σ [] with rfl | hσ
  · -- the root: the first bead above the cell, on the side of the cell
    obtain rfl : (⟨0, x, id⟩ : Node) = v := Option.some.inj hv
    rw [← List.dropLast_append_getLast hτ] at hu
    obtain ⟨a, ha, hua⟩ := ancestor_dom _ _ hu
    have h0 : bead t x [] = some ⟨0, x, id⟩ := rfl
    obtain ⟨ho, hd⟩ := child_part h0 ha
    refine ⟨(t, τ.getLast hτ), ?_, ?_⟩
    · show ((nodeLists s 0 _ t).out _).isSome
      rw [P609.lists_zero]
      exact ho
    · show dom w ⊆ (_ ∘ ((nodeLists s 0 _ t).piece _).F) '' half
      rw [P609.lists_zero]
      exact (hwu.trans hua).trans hd.subset
  by_cases hst : s = t
  · subst t
    rcases le_total σ.length τ.length with hlen | hlen
    · have hτs := List.take_append_drop (τ.length - σ.length) τ
      generalize hρ : τ.take (τ.length - σ.length) = ρ at hτs
      obtain ⟨a, ha, hua⟩ := ancestor_dom ρ (τ.drop (τ.length - σ.length)) (by rw [hτs]; exact hu)
      have hs := P468.bead_same_level_unique (hgood s) σ hv ha
        (by simp only [List.length_drop]; omega) (region_of_dom hzv) (region_of_dom (hua (hwu hzw)))
      rw [← hs] at hτs
      rcases eq_or_ne ρ [] with h | h
      · rw [h, List.nil_append] at hτs
        subst hτs
        obtain ⟨q, hq, he⟩ := cell_part hv hw
        exact ⟨q, hq, he.subset⟩
      · rw [← hτs, ← List.dropLast_append_getLast h, List.append_assoc, List.singleton_append] at hu
        obtain ⟨y, hy, huy⟩ := ancestor_dom _ _ hu
        obtain ⟨ho, hd⟩ := child_part hv hy
        exact ⟨_, ho, (hwu.trans huy).trans hd.subset⟩
    · have hσs := List.take_append_drop (σ.length - τ.length) σ
      generalize hρ : σ.take (σ.length - τ.length) = ρ at hσs
      obtain ⟨a, ha, hva⟩ := ancestor_dom ρ (σ.drop (σ.length - τ.length)) (by rw [hσs]; exact hv)
      have hs := P468.bead_same_level_unique (hgood s) τ hu ha
        (by simp only [List.length_drop]; omega) (region_of_dom (hwu hzw)) (region_of_dom (hva hzv))
      rw [← hs] at hσs
      rcases eq_or_ne ρ [] with h | h
      · rw [h, List.nil_append] at hσs
        subst hσs
        obtain ⟨q, hq, he⟩ := cell_part hv hw
        exact ⟨q, hq, he.subset⟩
      · rw [← hσs, ← List.dropLast_append_getLast h, List.append_assoc, List.singleton_append] at hv
        obtain ⟨y, hy, hvy⟩ := ancestor_dom _ _ hv
        exact absurd (region_of_dom (hvy hzv))
          (disjoint_left.1 (P468.cell_child_disjoint (hgood s) hw hy) (region_of_dom hzw))
  · rw [← List.dropLast_append_getLast hσ] at hv
    rw [← List.dropLast_append_getLast hτ] at hu
    obtain ⟨a, ha, hva⟩ := ancestor_dom _ _ hv
    obtain ⟨a', ha', hua⟩ := ancestor_dom _ _ hu
    exact absurd (hua (hwu hzw)) (disjoint_left.1 (first_disjoint hg hst ha ha') (hva hzv))

end CriticalFK.P1032

#print axioms CriticalFK.P1032.Gap1_of
