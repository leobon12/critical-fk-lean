import CriticalFK.P2282Ring
import CriticalFK.P2246Plan

/-! P2282: `P2246.Gap7`, the two root disks. Two bases follow each other on the rim of a root disk exactly if a run of triangles of the other colour leads from one to the other in the central ring. These
triangles have a common corner, near P, so the block holds them, and the contact over their crossed sides is the same in S' (`P2247.crossed_same`): the run is found again in S' (`run_move`). -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P2282
open I01 S03 P1856 P2051 P2052 P2128 P2246
open P2247 (Closed crossed_same)

theorem half {R : Scene} {a : Spot} {v : Fl R} (h : R.flag a = some v) : R.flag (a.1,a.2.1,!a.2.2) = some (seam R.map v) := by
  have e1 := P2046.flag_half R a.1 a.2.1 a.2.2
  have e2 := P2046.flag_half R a.1 a.2.1 (!a.2.2)
  rw [show (a.1,a.2.1,a.2.2) = a from rfl, h] at e1
  cases h0 : R.flag (a.1,a.2.1,false) with
  | none => rw [h0] at e1; simp at e1
  | some w =>
    rw [h0] at e1 e2
    rw [e2]
    cases hb : a.2.2
    · simp [hb] at e1 ⊢; rw [e1]
    · simp [hb] at e1 ⊢; rw [e1, P70.seam_involutive R.map w]

section two
variable {S S' : Scene} {η : ℝ} {Z : Set ℂ} {N : ℕ} {n n' : ℕ} {w : Fin n → Bool} {δ : Fin n → Bool → TutteSide S.map} {w' : Fin n' → Bool} {δ' : Fin n' → Bool → TutteSide S'.map}

/-- The place c shows the second half of the triangle i of the ring of S and of the triangle i' of the ring of S'. -/
def At (S S' : Scene) (δ : Fin n → Bool → TutteSide S.map) (δ' : Fin n' → Bool → TutteSide S'.map) (c : Spot) (i : Fin n) (i' : Fin n') : Prop :=
  ∃ t t', S.flag c = some t ∧ S'.flag c = some t' ∧ δ i true = .inl t ∧ δ' i' true = .inl t'

/-- Half and colour of a triangle are seen in the raw block. -/
theorem read_same (T : Twins S S' η Z N) (K : Cut S w δ) (K' : Cut S' w' δ') {a t t' i i' b b'} (h : S.flag a = some t) (h' : S'.flag a = some t') (hi : δ i b = .inl t) (hi' : δ' i' b' = .inl t') :
    b' = b ∧ w' i' = w i := by
  obtain ⟨u, h1, h2, h3⟩ := T.shape a h
  obtain rfl := Option.some.inj (h1.symm.trans h')
  obtain ⟨a1, a2, -, -⟩ := flag_read K.loop hi
  obtain ⟨b1, b2, -, -⟩ := flag_read K'.loop hi'
  have h4 : u.1.1 ∈ S'.map.2 ↔ t.1.1 ∈ S.map.2 := by
    unfold side at h3
    split_ifs at h3 <;> simp_all
  refine ⟨?_, ?_⟩
  · rw [a1, b1] at h2; simpa using h2
  · rw [a2, b2] at h4; exact Bool.eq_iff_iff.2 h4

/-- A place of the ring, both halves. -/
theorem at_of (T : Twins S S' η Z N) (K : Cut S w δ) (K' : Cut S' w' δ') {a t t' i i' b b'} (h : S.flag a = some t) (h' : S'.flag a = some t') (hi : δ i b = .inl t) (hi' : δ' i' b' = .inl t') :
    ∃ c, At S S' δ δ' c i i' := by
  obtain ⟨rfl, -⟩ := read_same T K K' h h' hi hi'
  cases b' with
  | true => exact ⟨a, t, t', h, h', hi, hi'⟩
  | false => exact ⟨_, _, _, half h, half h', (flag_read K.loop hi).2.2.2, (flag_read K'.loop hi').2.2.2⟩

/-- **One step along the ring.** -/
theorem at_next (P : Pair S S' η Z N) (hC : Closed S Z) (K : Cut S w δ) (K' : Cut S' w' δ') {c i i'} (h : At S S' δ δ' c i i')
    (hZ : ∀ t, δ i true = .inl t → (S.tile (ST1.across S.map.1.val 1 t) ∩ pt '' Z).Nonempty) : ∃ c', At S S' δ δ' c' (cyclicNext i) (cyclicNext i') := by
  obtain ⟨t, t', h1, h2, h3, h4⟩ := h
  obtain ⟨c', hc⟩ := P2045.seen P.fits.1 P.twins.covers (hZ t h3)
  obtain ⟨u, hu, hc'⟩ := crossed_same P hC (a := c) (c := c') ⟨t, h1, hc⟩
  obtain rfl := Option.some.inj (h2.symm.trans hu)
  exact at_of P.twins K K' hc hc' (flag_next K.loop h3) (flag_next K'.loop h4)

/-- **The run between two neighbours is the same in S'.** -/
theorem run_move (P : Pair S S' η Z N) (hC : Closed S Z) (K : Cut S w δ) (K' : Cut S' w' δ') {a a' : Spot} {t u : Fl S} {t' u' : Fl S'} (H : Two S S' a a' t u t' u')
    {i j b} (hi : lab w δ i = label S t) (hj : lab w δ j = label S u) (hw : w i = b) (hr : Run w b i j)
    (hZ : (∀ v, label S v = label S t → S.tile v ⊆ pt '' Z) ∨ ∀ v, label S v = label S u → S.tile v ⊆ pt '' Z) :
    ∃ i' j', Run w' b i' j' ∧ w' i' = b ∧ w' j' = b ∧ lab w' δ' i' = label S' t' ∧ lab w' δ' j' = label S' u' := by
  have T := P.twins
  obtain ⟨m, hm, hwj, hl⟩ := hr
  obtain ⟨ci, hci⟩ := K.at_label hi.symm
  obtain ⟨i', b', hi'⟩ := K'.read H.one' (central_iff P.data (K.central P.fits.1 H.one hci))
  obtain ⟨c₀, h₀⟩ := at_of T K K' H.one H.one' hci hi'
  obtain ⟨t₀, t₀', g1, g2, g3, g4⟩ := id h₀
  -- the common corner lies in Z
  have hX : top S (!b) t₀ ∈ pt '' Z := by
    rcases hZ with h | h
    · exact h t₀ (by rw [K.lab_eq g3, hi]) (top_mem _ _)
    · obtain ⟨v, hv⟩ := K.loop.cross (cyclicNext^[m] i) true
      have h1 := flag_next K.loop hv
      rw [← Function.iterate_succ_apply' (f := cyclicNext), hm] at h1
      refine h _ (by rw [K.lab_eq h1, hj]) ⟨_, ⟨ST1.triangleCorner (tip !b), rfl⟩, ?_⟩
      rw [tip_next]
      exact fan_point K.loop g3 hl m le_rfl v hv
  have walk : ∀ l ≤ m + 1, ∃ c, At S S' δ δ' c (cyclicNext^[l] i) (cyclicNext^[l] i') := by
    intro l
    induction l with
    | zero => exact fun _ => ⟨c₀, h₀⟩
    | succ l ih =>
      intro hle
      obtain ⟨c, hc⟩ := ih (by omega)
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      refine at_next P hC K K' hc fun v hv => ⟨top S (!b) t₀, ⟨_, ⟨ST1.triangleCorner (tip !b), rfl⟩, ?_⟩, hX⟩
      rw [tip_next]
      exact fan_point K.loop g3 hl l (by omega) v hv
  have col : ∀ l ≤ m + 1, w' (cyclicNext^[l] i') = w (cyclicNext^[l] i) := fun l h => by
    obtain ⟨c, v, v', k1, k2, k3, k4⟩ := walk l h
    exact (read_same T K K' k1 k2 k3 k4).2
  obtain ⟨c, v, v', k1, k2, k3, k4⟩ := walk (m+1) le_rfl
  have hj' : w' (cyclicNext^[m+1] i') = b := by rw [col _ le_rfl, hm, hwj]
  refine ⟨i', cyclicNext^[m+1] i', ⟨m, rfl, hj', fun l h => by rw [col _ (by omega), hl l h]⟩, (col 0 (by omega)).trans hw, hj', (K'.lab_eq hi').symm, ?_⟩
  rw [← K'.lab_eq k4]
  refine (label_iff T k1 H.two k2 H.two').1 ?_
  rw [K.lab_eq k3, hm, hj]
end two

theorem near_label {S : Scene} {η : ℝ} (hf : S.Fine η) {Z : Set ℂ} {u : Fl S} (hZ : ∀ x, dist x (org S u) ≤ 2 * η → x ∈ pt '' Z) (v : Fl S) (h : label S v = label S u) : S.tile v ⊆ pt '' Z := by
  intro x hx
  refine hZ x ?_
  have : org S u = org S v := by
    unfold org
    rw [show (Sum.inr (triangleOf S.map u) : TutteSide S.map) = .inr (triangleOf S.map v) from (P656.sideNumber_injective h).symm]
  rw [this]; exact near_org hf v hx

/-- **`P2246.Gap7`: the two root disks.** -/
theorem Gap7_of : CriticalFK.P2246.Gap7 := by
  intro _ S S' η Z N hη P C C' O E c hZ hE _ _ d a a' t u t' u' H hO hn _ _
  refine .inl ?_
  have hE' := central_iff P.data hE
  obtain ⟨n, w, δ, K⟩ := cut_exists P.fits.1 hE
  obtain ⟨n', w', δ', K'⟩ := cut_exists P.fits.2 hE'
  obtain ⟨r1, r2⟩ := K.rim E c hE
  obtain ⟨-, r3⟩ := K'.rim E c hE'
  have hZ' : ∀ x, dist x (corner S d t u) ≤ 2 * η → x ∈ pt '' Z := fun x hx => hZ x (by rw [← hO]; linarith)
  -- the two labels in the order of the rim
  have key : ∀ {a a' : Spot} {t u : Fl S} {t' u' : Fl S'}, Two S S' a a' t u t' u' → (∀ x, dist x (org S u) ≤ 2 * η → x ∈ pt '' Z) →
      Cyc (rear S E c) (label S t) (label S u) → Cyc (rear S' E c) (label S' t') (label S' u') := by
    intro a a' t u t' u' H hZ h
    obtain ⟨i, hi, ei⟩ := r1 _ h.mem
    obtain ⟨j, hj, ej⟩ := r1 _ h.mem'
    cases c with
    | false =>
      obtain ⟨i', j', q1, q2, q3, q4, q5⟩ := run_move P C K K' H ei ej hi ((r2 i j hi hj).2 (by simpa [ei, ej] using h)) (.inr (near_label P.twins.fine hZ))
      have := (r3 i' j' q2 q3).1 q1
      simpa [q4, q5] using this
    | true =>
      obtain ⟨j', i', q1, q2, q3, q4, q5⟩ := run_move P C K K' ⟨H.two, H.one, H.two', H.one'⟩ ej ei hj ((r2 j i hj hi).2 (by simpa [ei, ej] using h)) (.inl (near_label P.twins.fine hZ))
      have := (r3 j' i' q2 q3).1 q1
      simpa [q4, q5] using this
  cases d with
  | true => exact key H hZ' hn
  | false => exact key ⟨H.two, H.one, H.two', H.one'⟩ hZ' hn
end CriticalFK.P2282
#print axioms CriticalFK.P2282.Gap7_of
