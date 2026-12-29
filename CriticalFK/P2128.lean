import CriticalFK.P2128Jump
import CriticalFK.P2128Runs
import CriticalFK.P2051Plan

/-! P2128: **`P2051.Gap2`, rings and sweeps are rigid.** Sweeps: `rigid_sweep` with no exceptions. Slices of rings: `rigid_slice` with at most 22 exceptional places (ends of the slice, the head of a central slice, the root).
The proof uses neither `Base` nor the two hypotheses `Plain` (they follow from `Fit`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2128
open I01 S03 S08 P1856 P2051

section one
variable {S : Scene} {k : ℕ} {p : MosaicPiece S.real.sample}

theorem sweep_read (hF : S.Fit) (hp : S.piece k = some p) {a t u} (hr : request S k = some (.sweep a t u)) :
    ∃ i z w, p = readMosaicPiece S.real.sample S.real.scale (mosaicRequests S.code.key.requests) S.real.marks i (.sweep a t u) ∧ p.before = some z ∧ p.after = some w ∧
      p.first < p.last ∧ p.events.length = p.last - p.first ∧ Swept S (flagR S) k z w p.sides := by
  obtain ⟨i, -, -, h3⟩ := piece_read hr
  have h4 := Option.some.inj (hp.symm.trans h3)
  have hV := piece_valid hF hp
  have hq : p.request = .sweep a t u := by rw [h4]; rfl
  unfold MosaicPiece.Valid at hV
  rw [hq] at hV
  obtain ⟨-, h1, h2, -, -, h5, h6⟩ := hV
  obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 h2
  have ho : p.outputs = w.freshSides z.disk.boundary := by unfold MosaicPiece.outputs; rw [hq, hz, hw]
  have hi : p.inputs = z.freshSides w.disk.boundary := by unfold MosaicPiece.inputs; rw [hq, hz, hw]
  have hrim (y) : P2051.rim S k y = P2051.port S k true y := by
    rw [port_piece hp]; unfold P2051.rim; rw [hp, Option.map_some, Option.getD_some, hq]; rfl
  have mem {n : ℕ+} {M : ST1.Decorated n} (z : PeelState M) (old : List ℕ) (y n v : ℕ) : (v,n) ∈ ((z.freshSides old)[y]?).getD [] ↔
      ∃ s : F14.Side, y = (if s = .left then 0 else 1) ∧ (stk z.frame s)[n]? = some v ∧ v ∉ old := by
    have one (s : F14.Side) : (v,n) ∈ (sideLabels z.frame s).filter (fun a => a.1 ∉ old) ↔ (stk z.frame s)[n]? = some v ∧ v ∉ old := by
      rw [List.mem_filter]
      refine and_congr ?_ (by simp)
      exact List.mem_zipIdx_iff_getElem?
    unfold PeelState.freshSides
    match y with
    | 0 =>
      refine (one .left).trans ⟨fun h => ⟨_, rfl, h⟩, fun ⟨s, h, h'⟩ => ?_⟩
      cases s
      · exact h'
      · simp at h
    | 1 =>
      refine (one .right).trans ⟨fun h => ⟨.right, by simp, h⟩, fun ⟨s, h, h'⟩ => ?_⟩
      cases s
      · simp at h
      · exact h'
    | y+2 =>
      refine iff_of_false (by simp) ?_
      rintro ⟨s, h, -⟩; cases s <;> simp at h
  refine ⟨i, z, w, h4, hz, hw, h5, h6, fun n b => ?_, fun y n v => ?_, fun y n v => ?_, fun y e h => hrim y ▸ h⟩
  · rw [flag_piece hp]; unfold rawSides; rw [hq]
  · unfold P2051.Slot; rw [hr]
    dsimp only
    rw [port_piece hp, hi]
    exact mem z _ y n v
  · rw [hrim, port_piece hp, ho]
    exact mem w _ y n v

/-- Bridges and fresh pieces show no triangle. -/
theorem plain_flag (hF : S.Fit) {r} (hr : request S k = some r) (h : (∃ a, r = .fresh a) ∨ ∃ a ε, r = .bridge a ε) (n b) : flagR S (k,n,b) = none := by
  obtain ⟨i, -, -, hp⟩ := piece_read hr
  have hV := piece_valid hF hp
  refine Option.eq_none_iff_forall_ne_some.2 fun t ht => ?_
  rw [flag_piece hp] at ht
  have h1 : t ∈ Fg (M := S.map) (rawSides (readMosaicPiece S.real.sample S.real.scale (mosaicRequests S.code.key.requests) S.real.marks i r)) := ⟨n, b, ht⟩
  rw [Fg_plain] at h1; · exact h1
  intro t hm
  rcases h with ⟨a, rfl⟩ | ⟨a, ε, rfl⟩
  · simp [rawSides, MosaicPiece.sides, readMosaicPiece] at hm
  · cases hJ : mosaicJump S.real.sample a S.real.scale ε false (S.real.marks.2[i]?.getD 0) with
    | none =>
      have := hV.2.1
      simp only [readMosaicPiece, MosaicRequest.address, hJ] at this
      cases this
    | some y =>
      obtain ⟨l, e⟩ := y
      obtain ⟨-, he, -⟩ := P874.requestJump_spec hJ
      obtain ⟨c, hc⟩ := P1118.caller_of_trace he
      obtain ⟨z, hz, hv, hx, -, -⟩ := P872.step_data hc he
      simp only [rawSides, MosaicPiece.sides, readMosaicPiece, MosaicRequest.address, hJ, hz, Option.map_some, Option.getD_some] at hm
      exact P2138.active_base (P874.active_boundary hv.1) hx hm

theorem slot_none (h : request S k = none) (y n v) : ¬ P2051.Slot S k y n v := by unfold P2051.Slot; rw [h]; exact id
end one

section two
variable {S S' : Scene} {f : Spot → Option (Fl S)} {f' : Spot → Option (Fl S')} {k : ℕ}

/-- Pieces without triangles and slots. -/
theorem rigid_blank (h : ∀ n b, f (k,n,b) = none) (h' : ∀ n b, f' (k,n,b) = none) (s : ∀ y n v, ¬ P2051.Slot S k y n v) (s' : ∀ y n v, ¬ P2051.Slot S' k y n v) : Rigid S S' f f' 0 k where
  shape n b := by rw [h, h']; rfl
  same n b n' b' := by rw [h, h, h', h']; simp
  rim n b y p := iff_of_false (fun ⟨_, a, _⟩ => by rw [h] at a; cases a) fun ⟨_, a, _⟩ => by rw [h'] at a; cases a
  slots y n := iff_of_false (fun ⟨_, a⟩ => s _ _ _ a) fun ⟨_, a⟩ => s' _ _ _ a
  back n b y m := iff_of_false (fun ⟨_, _, _, a⟩ => s _ _ _ a) fun ⟨_, _, _, a⟩ => s' _ _ _ a
  glue y n y' n' := iff_of_false (fun ⟨_, a, _⟩ => s _ _ _ a) fun ⟨_, a, _⟩ => s' _ _ _ a
  inner := by
    refine ⟨∅, by simp, fun a _ ha c _ i _ => ?_⟩
    obtain ⟨k₀, n, b⟩ := a
    obtain rfl : k₀ = k := ha
    exact iff_of_false (fun ⟨_, a, _⟩ => by rw [h] at a; cases a) fun ⟨_, a, _⟩ => by rw [h'] at a; cases a

theorem Rigid.mono {N N' : ℕ} (h : N ≤ N') (H : Rigid S S' f f' N k) : Rigid S S' f f' N' k :=
  { H with inner := by obtain ⟨E, h1, h2⟩ := H.inner; exact ⟨E, h1.trans (by exact_mod_cast h), h2⟩ }

/-- **Rings and sweeps are rigid.** -/
theorem rigid_all (hF : S.Fit) (hF' : S'.Fit) (h : S.data = S'.data) (hS : Sided S S') (hT : ∀ a t, request S k ≠ some (.terminal a t)) : Rigid S S' (flagR S) (flagR S') 22 k := by
  have hk := kc_same h k
  unfold kc at hk
  cases hr : request S k with
  | none =>
    have hr' : request S' k = none := by rw [hr] at hk; exact Option.map_eq_none_iff.1 hk.symm
    exact (rigid_blank (fun n b => flag_none (piece_none hr) n b) (fun n b => flag_none (piece_none hr') n b) (slot_none hr) (slot_none hr')).mono (by omega)
  | some r =>
    rw [hr, Option.map_some] at hk
    obtain ⟨r', hr', hk⟩ := Option.map_eq_some_iff.1 hk.symm
    obtain ⟨hk1, hk2⟩ := Prod.ext_iff.1 hk
    dsimp only at hk1 hk2
    obtain ⟨i, -, -, hp⟩ := piece_read hr
    obtain ⟨i', -, -, hp'⟩ := piece_read hr'
    have blank (g : (∃ a, r = .fresh a) ∨ ∃ a ε, r = .bridge a ε) (g' : (∃ a, r' = .fresh a) ∨ ∃ a ε, r' = .bridge a ε) : Rigid S S' (flagR S) (flagR S') 22 k := by
      refine (rigid_blank (plain_flag hF hr g) (plain_flag hF' hr' g') (no_slot hr ?_ ?_) (no_slot hr' ?_ ?_)).mono (by omega)
      · rcases g with ⟨a, rfl⟩ | ⟨a, ε, rfl⟩ <;> rfl
      · rcases g with ⟨a, rfl⟩ | ⟨a, ε, rfl⟩ <;> exact fun _ _ => nofun
      · rcases g' with ⟨a, rfl⟩ | ⟨a, ε, rfl⟩ <;> rfl
      · rcases g' with ⟨a, rfl⟩ | ⟨a, ε, rfl⟩ <;> exact fun _ _ => nofun
    have ring {a ε a' ε'} (g : r = .face a ε ∨ ∃ t u, r = .chunk a ε t u) (g' : r' = .face a' ε' ∨ ∃ t u, r' = .chunk a' ε' t u) : Rigid S S' (flagR S) (flagR S') 22 k := by
      obtain ⟨N, w, δ, J, R, H, e⟩ := face_slice hF hp hr g
      obtain ⟨N', w', δ', J', R', H', e'⟩ := face_slice hF' hp' hr' g'
      have hd := data_chunk hF hF' h hr hr' (by rcases g with rfl | ⟨t, u, rfl⟩ <;> rfl) (by rcases g' with rfl | ⟨t, u, rfl⟩ <;> rfl) hp hp'
      obtain ⟨d1, d2⟩ := Prod.ext_iff.1 hd
      dsimp only at d1 d2
      have hb : addressBlue a' = addressBlue a := by
        have e1 : r.address = a := by rcases g with rfl | ⟨t, u, rfl⟩ <;> rfl
        have e2 : r'.address = a' := by rcases g' with rfl | ⟨t, u, rfl⟩ <;> rfl
        rw [← e1, ← e2]; exact hk2
      rw [hb] at H'
      refine rigid_slice H H' ?_
      rw [e, e', d1, d2, decide_eq_decide.2 (hS k _ _ hp hp')]
    cases r <;> cases r' <;> first
      | (exfalso; simp only [requestKind] at hk1; omega)
      | exact absurd hr (hT _ _)
      | exact blank (.inl ⟨_, rfl⟩) (.inl ⟨_, rfl⟩)
      | exact blank (.inr ⟨_, _, rfl⟩) (.inr ⟨_, _, rfl⟩)
      | exact ring (.inl rfl) (.inl rfl)
      | exact ring (.inr ⟨_, _, rfl⟩) (.inr ⟨_, _, rfl⟩)
      | skip
    · obtain ⟨j, z, w, h1, h2, h3, h4, h5, H⟩ := sweep_read hF hp hr
      obtain ⟨j', z', w', h1', h2', h3', h4', h5', H'⟩ := sweep_read hF' hp' hr'
      have hd := data_sweep hF hF' h hr hr' hp hp'
      have hn := congrArg List.length hd
      rw [List.length_map, List.length_map] at hn
      have W := sweep_way hF.1.2 hF'.1.2 hk2.symm h1 h1' hd (by omega) h5 h5' h2 h3 h2' h3'
      have W' := sweep_way hF'.1.2 hF.1.2 hk2 h1' h1 hd.symm (by omega) h5' h5 h2' h3' h2 h3
      exact (rigid_sweep H H' W.res W'.res).mono (by omega)
    · obtain ⟨N, w, δ, J, R, H, e⟩ := central_slice hF hp hr
      obtain ⟨N', w', δ', J', R', H', e'⟩ := central_slice hF' hp' hr'
      obtain ⟨d1, d2⟩ := Prod.ext_iff.1 (data_chunk hF hF' h hr hr' rfl rfl hp hp')
      dsimp only at d1 d2
      exact rigid_slice H H' (by rw [e, e', d1, d2])
end two

theorem Gap2_of : CriticalFK.P2051.Gap2 := fun _ => ⟨fun _ => 22, fun S S' hF hF' h _ _ hS _ hT => (rigid_iff S S').2 (rigid_all hF hF' h hS hT)⟩
end CriticalFK.P2128
#print axioms CriticalFK.P2128.Gap2_of
