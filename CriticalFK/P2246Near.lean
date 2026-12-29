import CriticalFK.P2246Rows

/-! P2246: both triangles at a corner of a frontier lie near the corner point (`near_corner`), and the corner points in the two scenes are near each other (`corner_move`). -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P2246
open I01 S03 P1856 P2051 P2052 P2247 P2129
open P865 (request_eq)

section one
variable {S : Scene}

/-- The point where a base begins lies near its triangle. -/
theorem near_org {η : ℝ} (hf : S.Fine η) (t : Fl S) {x} (hx : x ∈ S.tile t) : dist x (org S t) ≤ 2 * η := by
  obtain ⟨⟨t₁, h1, h2⟩, -⟩ := corner_tile (S := S) (triangleOf S.map t)
  exact fine_step hf (tile_same S (show label S t = label S t₁ from h1.symm)) hx h2

/-- In a rim the next base begins where the base ends. -/
theorem near_end {D : EmbeddedDisk S.map} (hD : P659.Located D) {η : ℝ} (hf : S.Fine η) {t u : Fl S} (h : Cyc D.boundary (label S t) (label S u)) {x} (hx : x ∈ S.tile t) :
    dist x (org S u) ≤ 2 * η := by
  obtain ⟨i, h, h'⟩ := h
  have hx' := P1118.located_exact hD
  have hi : i < D.filling.1 := by rw [← P656.boundary_length]; exact (List.getElem?_eq_some_iff.1 h).1
  obtain ⟨a, ha⟩ := P487.bd_exists D.filling.2 (by omega) i
  have hb := P487.bd_next D.filling.2 ha
  rw [← P160.boundary_mod] at hb
  rw [P656.boundary_length] at h'
  have e1 := Option.some.inj (h.symm.trans (P656.boundary_get_eq D hi ha))
  have e2 := Option.some.inj (h'.symm.trans (P656.boundary_get_eq D (Nat.mod_lt _ (by omega)) hb))
  have hv := hD.vertex.next a
  rw [hx'.1] at hv
  rw [← P656.sideNumber_injective e1, ← P656.sideNumber_injective e2] at hv
  obtain ⟨-, t₁, h1, h2⟩ := corner_tile (S := S) (triangleOf S.map t)
  rw [← hv] at h2
  exact fine_step hf (tile_same S (show label S t = label S t₁ from h1.symm)) hx h2

theorem front_located (hF : S.Fit) {k v : ℕ} (h : v ∈ front S k) : ∃ D : EmbeddedDisk S.map, P659.Located D ∧ front S k = D.boundary := by
  unfold front at h ⊢
  cases hp : S.piece k with
  | none => simp [hp] at h
  | some p =>
    obtain ⟨i, r, H, rfl⟩ := num_of_piece hp
    rw [hp] at h
    simp only [Option.bind_some, request_eq] at h ⊢
    have key : ∀ {o : Option (PeelState S.map)} {l}, o = mosaicState S.real.sample r.address l → v ∈ (o.map (·.disk.boundary)).getD [] →
        ∃ D : EmbeddedDisk S.map, P659.Located D ∧ (o.map (·.disk.boundary)).getD [] = D.boundary := by
      intro o l ho h
      cases o with
      | none => simp at h
      | some z => exact ⟨z.disk, state_located hF ho.symm, rfl⟩
    have fin : ∀ {o : Option (PeelState S.map)} {l}, o = mosaicState S.real.sample r.address l → front S k = (o.map (·.disk.boundary)).getD [] → v ∈ front S k →
        ∃ D : EmbeddedDisk S.map, P659.Located D ∧ front S k = D.boundary := fun ho hf h => hf ▸ key ho (hf ▸ h)
    have hV := (adm hF).valid i r H.2
    have hf : front S k = match r with
      | .terminal _ _ => ((pc S i r).after.map (·.disk.boundary)).getD []
      | _ => ((pc S i r).before.map (·.disk.boundary)).getD [] := by
      unfold front; rw [H.piece]; simp only [Option.bind_some, request_eq]; cases r <;> rfl
    have hv : v ∈ front S k := by unfold front; rw [H.piece]; simpa only [Option.bind_some, request_eq] using h
    suffices ∃ D : EmbeddedDisk S.map, P659.Located D ∧ front S k = D.boundary by
      unfold front at this; rw [H.piece] at this; simpa only [Option.bind_some, request_eq] using this
    cases r with
    | terminal a t => exact fin (o := (pc S i (.terminal a t)).after) (l := (pc S i (.terminal a t)).first) rfl hf hv
    | sweep a t u => exact fin (o := (pc S i (.sweep a t u)).before) (l := (pc S i (.sweep a t u)).first) rfl hf hv
    | fresh a => exact fin (o := (pc S i (.fresh a)).before) (l := 0) rfl hf hv
    | central t u => exact fin (o := (pc S i (.central t u)).before) (l := 0) rfl hf hv
    | bridge a ε => obtain ⟨z, e, h1, -, h3, -⟩ := P865.jump_before H.2 rfl hV; exact fin (h3.trans h1.symm) hf hv
    | face a ε => obtain ⟨z, e, h1, -, h3, -⟩ := P865.jump_before H.2 rfl hV; exact fin (h3.trans h1.symm) hf hv
    | chunk a ε t u => obtain ⟨z, e, h1, -, h3, -⟩ := P865.jump_before H.2 rfl hV; exact fin (h3.trans h1.symm) hf hv

/-- Every slice of a ring has a triangle. -/
theorem ring_live (hF : S.Fit) {k : ℕ} (h : Ring S k) : Live S k := by
  have key : ∀ {i r}, Num S k i r → P865.isRing r = true → Live S k := by
    intro i r H hr
    have hV := (adm hF).valid i r H.2
    obtain ⟨c, e, z, side, runs, h1, h2, h3, -, -, h4, h5, h6, h7⟩ := P865.ring_read hr hV
    obtain ⟨z', k1, k2, k3, -⟩ := P872.step_data h1 h2
    cases h3.symm.trans k1
    obtain ⟨t, ht⟩ := P865.ring_letter k2 k3 h4 (h5.trans_le h6)
    have hw : range (ST1.flagInclusion (ST1.representative S.real.sample.2.1.1.1).1.val t) ⊆ (pc S i r).cell := by
      rcases h7 with h7 | ⟨h8, h9, h7⟩
      · rw [h7]; exact ht.trans (P865.slice_mono _ le_rfl h5)
      · obtain ⟨z₁, e₁, s₁, runs₁, φ, L⟩ := H.sliced hF hr
        cases h2.symm.trans L.trace
        cases h3.symm.trans L.state
        cases h4.symm.trans L.face
        rw [h7, L.outer]; exact ht.trans (P865.slice_mono _ (Nat.zero_le _) (h5.trans_le h6))
    obtain ⟨a, h8, h9⟩ := (H.place t).2 (P2045.mid_piece H.get (hw ⟨P874.centre, rfl⟩))
    exact ⟨a, t, h8, h9⟩
  rcases h with ⟨a, ε, hr⟩ | ⟨a, ε, t, u, hr⟩
  · obtain ⟨i, H⟩ := num_of_request hr; exact key H rfl
  · obtain ⟨i, H⟩ := num_of_request hr; exact key H rfl

/-- Nothing is older than the central ring. -/
theorem central_first {k : ℕ} (h : Central S k) (D : ℕ) : ¬ Elder S D k := by
  obtain ⟨t, u, hr⟩ := h
  obtain ⟨i, H⟩ := num_of_request hr
  rintro ⟨p, q, h1, h2, h3, h4⟩
  obtain rfl := Option.some.inj (H.piece.symm.trans h2)
  rw [request_eq] at h3 h4
  exact Nat.not_lt_zero _ (h4 (List.prefix_nil.1 h3))

/-- **Both triangles at a corner are near it.** -/
theorem near_corner (hF : S.Fit) {η : ℝ} (hf : S.Fine η) {k d} {t u : Fl S} (h : Beside S k d (label S t) (label S u)) :
    (∀ x ∈ S.tile t, dist x (corner S d t u) ≤ 2 * η) ∧ ∀ x ∈ S.tile u, dist x (corner S d t u) ≤ 2 * η := by
  cases d with
  | true =>
    have h : Cyc (front S k) (label S t) (label S u) := h
    obtain ⟨D, hD, e⟩ := front_located hF h.mem
    exact ⟨fun x hx => near_end hD hf (e ▸ h) hx, fun x hx => near_org hf u hx⟩
  | false =>
    have h : Cyc (front S k) (label S u) (label S t) := h
    obtain ⟨D, hD, e⟩ := front_located hF h.mem
    exact ⟨fun x hx => near_org hf t hx, fun x hx => near_end hD hf (e ▸ h) hx⟩
end one

section two
variable {S S' : Scene} {η : ℝ} {Z : Set ℂ} {N : ℕ}

theorem corner_move (T : Twins S S' η Z N) {d} {a a' : Spot} {t u : Fl S} {t' u' : Fl S'} (H : Two S S' a a' t u t' u') (hη : 0 ≤ η)
    (hZ : Room Z (corner S d t u) (20 * η)) : dist (corner S' d t' u') (corner S d t u) ≤ 6 * η := by
  have key : ∀ {a : Spot} {t : Fl S} {t' : Fl S'}, S.flag a = some t → S'.flag a = some t' → Room Z (org S t) (20 * η) → dist (org S' t') (org S t) ≤ 6 * η := by
    intro a t t' h h' hZ
    obtain ⟨x, hx⟩ := tile_nonempty S t
    obtain ⟨x', hx'⟩ := tile_nonempty S' t'
    have h1 := near_org T.fine t hx
    have h2 := near_org T.drawn.fine t' hx'
    have h3 := T.drawn.close a t t' h h' (.inl ⟨x, hx, hZ x (by linarith)⟩) x hx x' hx'
    linarith [dist_triangle (org S' t') x' (org S t), dist_triangle x' x (org S t), dist_comm x' (org S' t'), dist_comm x x']
  cases d
  · exact key H.one H.one' hZ
  · exact key H.two H.two' hZ
end two
end CriticalFK.P2246
