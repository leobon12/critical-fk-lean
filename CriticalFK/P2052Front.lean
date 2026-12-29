import CriticalFK.P2052Walk

/-! P2052: frontiers. `front S k`: the boundary of the disk in which the piece k begins to work. `Order`: neighbouring slots of a piece are neighbours on its frontier, in a direction which does not
depend on the scene. `FrontBack`: two scenes, one corner of a frontier. Together they give `StepBack`. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2052
open I01 P1856 P2051

/-- Labels on the boundary of the disk in which the piece k begins to work, in cyclic order. -/
def front (S : Scene) (k : ℕ) : List ℕ := (((S.piece k).bind fun p => match p.request with
  | .terminal _ _ => p.after
  | _ => p.before).map (·.disk.boundary)).getD []

/-- w follows v on the frontier of k. -/
def Follows (S : Scene) (k v w : ℕ) : Prop := ∃ i, (front S k)[i]? = some v ∧ (front S k)[(i+1) % (front S k).length]? = some w

/-- w is the neighbour of v in the direction d. -/
def Beside (S : Scene) (k : ℕ) (d : Bool) (v w : ℕ) : Prop := if d then Follows S k v w else Follows S k w v

def isSweep (S : Scene) (k : ℕ) : Bool := match request S k with
  | some (.sweep _ _ _) => true
  | _ => false

/-- Neighbouring slots of a piece are neighbours on its frontier; the direction depends only on the kind of the piece, the side, and on which slot is nearer to the active one. -/
def Order (d : Bool → ℕ → Bool → Bool) (S : Scene) : Prop := ∀ k y n n' v v', Slot S k y n v → (∃ w, Slot S k y n' w) → (n' = n + 1 ∨ n = n' + 1) →
  (v ∈ front S k ∧ (Slot S k y n' v' ↔ Beside S k (d (isSweep S k) y (decide (n < n'))) v v'))

/-- One corner of a frontier. The labels of a and a' are neighbours on the frontier of k in S, the label of a is on the frontier of k in S'. Then they are neighbours in S' too, or near by
a slot of an older piece is not filled alike. -/
def FrontBack (S S' : Scene) (η : ℝ) (Z : Set ℂ) : Prop := ∀ (k : ℕ) (d : Bool) (a a' : Spot) (o : ST1.Sphere) (t u : Fl S) (t' u' : Fl S'), Live S k →
  S.flag a = some t → S.flag a' = some u → S'.flag a = some t' → S'.flag a' = some u' → o ∈ S.spot a → (∀ x, dist x o ≤ 40 * η → x ∈ pt '' Z) →
  Within S o a' (10 * η) → Beside S k d (label S t) (label S u) → label S' t' ∈ front S' k →
  Beside S' k d (label S' t') (label S' u') ∨
  ∃ (D y' e : ℕ) (b : Spot), Elder S D k ∧ (Fill S D y' e b ∨ Fill S' D y' e b) ∧ Within S o b (40 * η) ∧ ¬ Same S S' D y' e

section
variable {S S' : Scene} {η : ℝ} {Z : Set ℂ} {N : ℕ}

theorem sweep_same (h : S.data = S'.data) (k : ℕ) : isSweep S k = isSweep S' k := by
  have h1 := kind_eq h k
  unfold isSweep
  cases e : request S k with
  | none => cases e' : request S' k with
    | none => rfl
    | some u' => simp [e, e'] at h1
  | some u => cases e' : request S' k with
    | none => simp [e, e'] at h1
    | some u' =>
      rw [e, e'] at h1
      cases u <;> cases u' <;> first | rfl | (exfalso; simp [requestKind] at h1; done)

/-- **`StepBack` from its two halves.** -/
theorem stepBack_of (hη : 0 ≤ η) (H : Pair S S' η Z N) {d} (h : Order d S) (h' : Order d S') (hF : FrontBack S S' η Z) : StepBack S S' η Z := by
  intro k y n n' a o hnn hf ho hZ hs hv hno
  have T := H.twins
  obtain ⟨t, ht, hst⟩ := hf
  obtain ⟨t', ht', -, -⟩ := T.shape a ht
  have hst' : Slot S' k y n (label S' t') := (hs a t t' ht ht').1 hst
  obtain ⟨v, hv⟩ := id hv
  obtain ⟨u₀, rfl⟩ := T.facts.slotBase _ _ _ _ hv
  -- a triangle at the slot n' which touches the one at n
  obtain ⟨t₁, u₁, e1, e2, z, hz1, hz2⟩ : ∃ t₁ u₁, label S t₁ = label S t ∧ label S u₁ = label S u₀ ∧ (S.tile t₁ ∩ S.tile u₁).Nonempty := by
    rcases hnn with rfl | rfl
    · exact T.facts.touch k y n t u₀ hst hv
    · obtain ⟨u₁, t₁, e1, e2, z, h1, h2⟩ := T.facts.touch k y n' u₀ t hv hst
      exact ⟨t₁, u₁, e2, e1, z, h2, h1⟩
  rw [← e2] at hv
  rw [spot_eq ht] at ho
  have d1 := fine_step T.fine (tile_same S e1.symm) ho hz1
  have hzo : dist z o ≤ 2 * η := by rwa [dist_comm]
  have hn : (S.tile u₁ ∩ pt '' Z).Nonempty := ⟨z, hz2, hZ z (by linarith)⟩
  have hl := H.live _ _ _ _ hv
  obtain ⟨a', y', p, h1, -⟩ : ∃ a y' p, S.flag a = some u₁ ∧ Open S a y' p := by
    first
    | exact T.cover.openSlot Z T.covers k y n' u₁ hv hn
    | exact T.cover.openSlot Z T.covers k y n' u₁ hv hl hn
  obtain ⟨u', hu', -, -⟩ := T.shape a' h1
  have hv' := ((T.rigid k).slots y n').1 ⟨_, hv⟩
  have b1 := ((h k y n n' _ (label S u₁) hst ⟨_, hv⟩ hnn).2).1 hv
  have b2 := h' k y n n' _ (label S' u') hst' hv' hnn
  rw [← sweep_same H.data] at b2
  rcases hF k _ a a' o t u₁ t' u' hl ht h1 ht' hu' (by rwa [spot_eq ht]) hZ (fun x hx => by
      rw [spot_eq h1] at hx
      linarith [dist_triangle x z o, T.fine u₁ x hx z hz2]) b1 b2.1 with h3 | h3
  · exact absurd (same_of T h1 hu' hv (b2.2.2 h3)) hno
  · exact h3
end
end CriticalFK.P2052
