import CriticalFK.P2277Eat
import CriticalFK.P2246Plan

/-! P2277: **life of a corner** (`P2246.Gap2`). From the door of E there is a way to the state in which k begins (`start_of`). Two neighbours stay neighbours along it, or the
second one is lost at a step (`P2277.step_next`), and then a piece older than k has used it up (`P2277.eat`). -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2277
open I01 S03 P1856 P2051 P2052 P872 P873 P2045 P2138 P2129 P2246 P2247
open P865 (request_eq isRing Under Occurs)

variable {S : Scene}

theorem jump_after (hF : S.Fit) {k i r} (H : Num S k i r) (hj : r.isJump = true) {e} (he : (pc S i r).events = [e]) : (pc S i r).after = some e.after := by
  have hV := (adm hF).valid i r H.2
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 hV.2.2.1
  refine hw.trans (congrArg some ?_)
  cases r <;> simp only [MosaicRequest.isJump, Bool.false_eq_true] at hj
  all_goals
    simp only [readMosaicPiece] at hw he
    split at hw
    · simp at hw
    · next q hq =>
      simp only [hq] at he
      simp only [Option.some.injEq] at hw
      rw [← hw]
      simp only [List.cons.injEq, and_true] at he
      rw [he]

theorem rear_of {E i r} (H : Num S E i r) (hc : ∀ t u, r ≠ .central t u) (c : Bool) :
    rear S E c = (if c then (pc S i r).events.head?.map (·.child.boundary) else (pc S i r).after.map (·.disk.boundary)).getD [] := by
  unfold rear
  rw [H.piece, Option.bind_some, request_eq]
  cases r <;> first | rfl | exact absurd rfl (hc _ _)

/-- **From the door of an older piece there is a way to k.** -/
theorem start_of (hF : S.Fit) {E k : ℕ} {c : Bool} {i r} (H : Num S k i r) (hs : Solid S k) (hc : ∀ t u, r ≠ .central t u) (hD : Door S E c) (hP : Prior S E k) {t : Fl S}
    (ht : label S t ∈ rear S E c) (htk : label S t ∈ P2052.front S k) :
    ∃ (p : Pos) (z : PeelState S.map), mosaicState S.real.sample p.1 p.2 = some z ∧ rear S E c = z.disk.boundary ∧ Way S.real.sample p (Ks S i r) ∧ Clear S p := by
  have A := adm hF
  have hk := kind_of hF H hs hc
  obtain ⟨zk, hzk, hfk⟩ := front_state hF H hk
  obtain ⟨ck, hck⟩ := P1118.caller_of_state hzk
  have fk := P1118.state_fit hzk
  rw [hfk] at htk
  have tk : bs S.map t ∈ St S.real.sample r.address (pc S i r).first := ⟨zk, hzk, ((bd_iff fk.exact fk.injective).1 htk).1⟩
  have tn := st_sub hck _ tk
  have dart : ∀ {D : EmbeddedDisk S.map}, label S t ∈ D.boundary → bs S.map t ∈ range D.dart := fun h => by
    obtain ⟨d, -, h5⟩ := P1312.mem_boundary.1 h
    exact ⟨d, P656.sideNumber_injective h5⟩
  by_cases hCe : Central S E
  · obtain ⟨a, b, hr⟩ := hCe
    obtain ⟨iE, HE⟩ := num_of_request hr
    obtain ⟨pair, hp⟩ := P865.cut_of hck
    have hre : rear S E c = (if c then pair.2 else pair.1).boundary := by
      unfold rear
      rw [HE.piece, Option.bind_some, request_eq]
      simp only [hp, Option.map_some, Option.getD_some]
    have hroot : ∀ ρ, Under ρ r.address → nameDarts S.real.sample r.address ⊆ nameDarts S.real.sample ρ := fun ρ h => (P865.under_some h hck).choose_spec.2
    obtain ⟨r1, r2⟩ := P865.root_darts hp
    have hdis := (P874.central_split S.real.sample hp).1
    have fin : ∀ (ρ : S12.Address) (d : FanCaller S.map), mosaicCaller S.real.sample ρ = some d → rear S E c = d.disk.boundary → Under ρ r.address →
        ∃ (p : Pos) (z : PeelState S.map), mosaicState S.real.sample p.1 p.2 = some z ∧ rear S E c = z.disk.boundary ∧ Way S.real.sample p (Ks S i r) ∧ Clear S p := fun ρ d hd h1 h2 =>
      ⟨(ρ,0), _, P874.requestState_zero hd, h1, (way_down h2 hck).trans (way_on hzk (Nat.zero_le _)), fun _ _ _ _ _ _ => Nat.zero_le _⟩
    rw [hre] at ht
    cases c with
    | false =>
      refine fin [] (freshCaller S.real.sample.2.1 pair.1 true) (by simp [mosaicCaller, hp]) hre ((P865.under_root r.address).resolve_right fun h => ?_)
      exact Set.disjoint_left.1 hdis (dart ht) (r2 ▸ hroot _ h tn)
    | true =>
      refine fin [0] (freshCaller S.real.sample.2.1 pair.2 true) (by simp [mosaicCaller, hp, descendMosaicCaller]) hre ((P865.under_root r.address).resolve_left fun h => ?_)
      exact Set.disjoint_left.1 hdis (r1 ▸ hroot _ h tn) (dart ht)
  -- E has a caller
  obtain ⟨p₀, q₀, e1, e2, hpre, hlt⟩ := (hP.resolve_left hCe).1
  obtain ⟨iE, rE, HE, rfl⟩ := num_of_piece e1
  obtain rfl := Option.some.inj (H.piece.symm.trans e2)
  rw [request_eq, request_eq] at hpre hlt
  have hcE : ∀ a b, rE ≠ .central a b := by rintro a b rfl; exact hCe ⟨a, b, HE.req⟩
  have hkE : Real rE ∨ ∃ a ε, rE = .bridge a ε := kind_of hF HE (hP.resolve_left hCe).2 hcE
  have hV := A.valid iE rE HE.2
  rw [rear_of HE hcE] at ht ⊢
  -- the kind of the door
  have hdoor : (rE.isJump = true) ∨ ((∃ n a b, rE = .sweep n a b) ∧ c = false) := by
    rcases hD with ⟨⟨a, x, y, h⟩, h1⟩ | ⟨a, ε, h⟩ | (⟨a, ε, h⟩ | ⟨a, ε, x, y, h⟩) | h
    · obtain rfl := Option.some.inj (HE.req.symm.trans h); exact .inr ⟨⟨_, _, _, rfl⟩, h1⟩
    · obtain rfl := Option.some.inj (HE.req.symm.trans h); exact .inl rfl
    · obtain rfl := Option.some.inj (HE.req.symm.trans h); exact .inl rfl
    · obtain rfl := Option.some.inj (HE.req.symm.trans h); exact .inl rfl
    · exact absurd h hCe
  have hwE : (∃ n t u, rE = .sweep n t u) ∨ rE.isJump = true := hdoor.symm.imp (·.1) id
  have hfl := first_lt hF HE hwE
  -- the survivor is the state after the last step
  have surv : c = false → ∃ w, mosaicState S.real.sample rE.address (pc S iE rE).last = some w ∧
      (if c then (pc S iE rE).events.head?.map (·.child.boundary) else (pc S iE rE).after.map (·.disk.boundary)).getD [] = w.disk.boundary := by
    rintro rfl
    rcases hdoor with hj | ⟨⟨n, a, b, rfl⟩, -⟩
    · obtain ⟨z, e, -, j2, -, j4⟩ := P865.jump_before HE.2 hj hV
      obtain ⟨c', hc'⟩ := P1118.caller_of_trace j2
      obtain ⟨-, -, -, -, -, hw⟩ := step_data hc' j2
      refine ⟨e.after, by rw [jump_last hF HE hj]; exact hw, ?_⟩
      simp only [Bool.false_eq_true, ite_false, jump_after hF HE hj j4, Option.map_some, Option.getD_some]
    · obtain ⟨z, w, W⟩ := HE.swept hF
      refine ⟨w, W.after, ?_⟩
      simp only [Bool.false_eq_true, ite_false, show (pc S iE (.sweep n a b)).after = some w from W.after, Option.map_some, Option.getD_some]
  have kid : c = true → ∃ e, (mosaicTrace S.real.sample rE.address)[(pc S iE rE).first]? = some e ∧
      (if c then (pc S iE rE).events.head?.map (·.child.boundary) else (pc S iE rE).after.map (·.disk.boundary)).getD [] = e.child.boundary := by
    rintro rfl
    obtain ⟨z, e, -, j2, -, j4⟩ := P865.jump_before HE.2 (hdoor.resolve_right fun h => by cases h.2) hV
    exact ⟨e, j2, by simp [j4]⟩
  -- sweeps after E
  have clear : Clear S (rE.address,(pc S iE rE).last) := by
    intro F i' a b H' h1
    have hi : iE ≠ i' := by
      intro hii
      rw [← hii] at H' h1
      have h2 := Option.some.inj (HE.2.symm.trans H'.2)
      rw [← h2] at h1
      exact lt_irrefl _ h1
    rcases sep_all (A.separate iE rE i' _ HE.2 H'.2 hi) hwE (.inl ⟨_, _, _, rfl⟩) rfl with h | h | ⟨-, h, -⟩
    · exact h
    · exact absurd (h1.trans_le h) (not_lt.2 hfl.le)
    · cases h
  obtain ⟨cE, hcE'⟩ := P865.caller_of hV (not_c hkE)
  have tE : bs S.map t ∈ nameDarts S.real.sample rE.address := by
    cases c with
    | false => obtain ⟨w, h1, h2⟩ := surv rfl; rw [h2] at ht; exact st_sub hcE' _ ⟨w, h1, dart ht⟩
    | true => obtain ⟨e, h1, h2⟩ := kid rfl; rw [h2] at ht; exact st_sub hcE' _ (at_sub _ (child_at hcE' h1 (dart ht)))
  have hu : Under rE.address r.address := by
    rcases P865.nest A.unique ⟨rE, List.mem_of_getElem? HE.2, not_c hkE, .refl⟩ ⟨r, List.mem_of_getElem? H.2, not_c hk, .refl⟩ hcE' hck with h | h | h
    · exact h
    · rw [hpre.eq_of_length (le_antisymm hpre.length_le h.length.1)]; exact .refl
    · exact absurd tn (Set.disjoint_left.1 h tE)
  rcases Relation.ReflTransGen.cases_head hu with hn | ⟨w, ⟨s, rfl⟩, hw⟩
  · have hl := hlt hn
    have hi : iE ≠ i := by
      rintro rfl
      obtain rfl := Option.some.inj (HE.2.symm.trans H.2)
      exact lt_irrefl _ hl
    have hle : (pc S iE rE).last ≤ (pc S i r).first := by
      rcases worker hk with h | ⟨n, a, rfl⟩
      · have := first_lt hF H h
        rcases sep_all (A.separate iE rE i r HE.2 H.2 hi) hwE h hn with h | h | ⟨-, -, h⟩ <;> omega
      · exact (sep_stop (A.separate iE rE i _ HE.2 H.2 hi) hn).2 hwE
    cases c with
    | false =>
      obtain ⟨w, h1, h2⟩ := surv rfl
      refine ⟨_, w, h1, h2, ?_, clear⟩
      rw [← hn] at hzk
      have := way_on hzk hle
      unfold Ks; rw [← hn]; exact this
    | true =>
      obtain ⟨e, h1, h2⟩ := kid rfl
      rw [h2] at ht
      rw [← hn] at tk
      exact absurd tk (Set.disjoint_left.1 (at_st hcE' hl) (child_at hcE' h1 (dart ht)))
  · obtain ⟨cs, hcs, h3⟩ := P865.under_some hw hck
    obtain ⟨l, e', he', hde, h4, h5⟩ := P865.child_darts hcs
    have h6 := h3 tn
    have hrest := (way_down hw hck).trans (way_on hzk (Nat.zero_le _))
    cases c with
    | false =>
      obtain ⟨w, h1, h2⟩ := surv rfl
      rw [h2] at ht
      obtain ⟨y, hy, -⟩ := step_data hcE' he'
      have hle : (pc S iE rE).last ≤ l := by
        by_contra hl; exact Set.disjoint_left.1 (at_st hcE' (not_le.1 hl)) (h5 (h4 ▸ h6)) ⟨w, h1, dart ht⟩
      exact ⟨_, w, h1, h2, ((way_on hy hle).tail (.down he' hcs hde)).trans hrest, clear⟩
    | true =>
      obtain ⟨e, h1, h2⟩ := kid rfl
      rw [h2] at ht ⊢
      obtain rfl : (pc S iE rE).first = l := by
        by_contra hl; exact Set.disjoint_left.1 (at_disj hcE' hl) (child_at hcE' h1 (dart ht)) (h5 (h4 ▸ h6))
      cases h1.symm.trans he'
      exact ⟨(child rE.address s,0), _, P874.requestState_zero hcs, by rw [← hde]; rfl, hrest, fun _ _ _ _ _ _ => Nat.zero_le _⟩

/-- **Two neighbours along a way.** -/
theorem along (hF : S.Fit) {Z : Set ℂ} (hZ : S.Covers Z) (hC : Closed S Z) {k i r} (H : Num S k i r) (hs : Solid S k) (hc : ∀ t u, r ≠ .central t u) {p : Pos} (hp : Clear S p)
    {z₀ : PeelState S.map} (hz₀ : mosaicState S.real.sample p.1 p.2 = some z₀) {d : Bool} {t u : Fl S} (hn : Next d z₀.disk.boundary (label S t) (label S u)) (htk : label S t ∈ P2052.front S k)
    (n1 : (S.tile u ∩ IGBlueprint.pt '' Z).Nonempty) (n2 : (S.tile (opp S u) ∩ IGBlueprint.pt '' Z).Nonempty) {q : Pos} (h : Way S.real.sample p q) :
    Way S.real.sample q (Ks S i r) → (∃ z, mosaicState S.real.sample q.1 q.2 = some z ∧ Next d z.disk.boundary (label S t) (label S u)) ∨ ∃ F, Elder S F k ∧ Uses S F (label S u) := by
  obtain ⟨zk, hzk, hfk⟩ := front_state hF H (kind_of hF H hs hc)
  have fk := P1118.state_fit hzk
  rw [hfk] at htk
  have tk : bs S.map t ∈ St S.real.sample r.address (pc S i r).first := ⟨zk, hzk, ((bd_iff fk.exact fk.injective).1 htk).1⟩
  have f₀ := P1118.state_fit hz₀
  have hm : ∀ {l : List ℕ} {v w}, Next d l v w → v ∈ l ∧ w ∈ l := fun {l v w} h => by
    cases d
    · exact ⟨Cyc.mem' (l := l) h, Cyc.mem (l := l) h⟩
    · exact ⟨Cyc.mem (l := l) h, Cyc.mem' (l := l) h⟩
  have off : ∀ {v : Fl S}, label S v ∈ z₀.disk.boundary → .inl v ∉ St S.real.sample p.1 p.2 := fun h => by
    rintro ⟨z, hz, h1⟩
    cases hz₀.symm.trans hz
    exact ((bd_iff f₀.exact f₀.injective).1 h).2 h1
  induction h with
  | refl => exact fun _ => .inl ⟨z₀, hz₀, hn⟩
  | @tail q q' h1 g ih =>
    intro hw
    rcases ih (hw.head g) with ⟨z, hz, h2⟩ | h2
    swap
    · exact .inr h2
    -- the first label is on the rim of the next state
    have on : ∀ {z'}, mosaicState S.real.sample q'.1 q'.2 = some z' → label S t ∈ z'.disk.boundary := fun {z'} hz' => by
      have f' := P1118.state_fit hz'
      obtain ⟨z'', hz'', h3⟩ := hw.sub tk
      cases hz'.symm.trans hz''
      exact (bd_iff f'.exact f'.injective).2 ⟨h3, fun h4 => off (hm hn).1 (Way.sub (h1.tail g) ⟨z', hz', h4⟩)⟩
    cases g with
    | @on n l e he =>
      obtain ⟨c, hcm⟩ := P1118.caller_of_trace he
      obtain ⟨z', hz', hv, hx, -, hw'⟩ := step_data hcm he
      cases hz.symm.trans hz'
      obtain ⟨s1, -, s3, -⟩ := step_next hx hv h2
      have ho := on hw'
      by_cases hu : label S u ∈ e.after.disk.boundary
      · exact .inl ⟨_, hw', s1 ho hu⟩
      · exact .inr (eat hF hZ hC H hs hc hp h1 hz he (.on he) hw (off (hm hn).2) (hm h2).2 hu (s3 ho) n1 n2)
    | @down n l s e d' he hd h' =>
      obtain ⟨c, hcm⟩ := P1118.caller_of_trace he
      obtain ⟨z', hz', hv, hx, -, -⟩ := step_data hcm he
      cases hz.symm.trans hz'
      obtain ⟨-, s2, -, s4⟩ := step_next hx hv h2
      have h0 := P874.requestState_zero hd
      have e0 : (P874.start S.real.sample d').disk = e.child := h'
      have ho := on h0
      rw [e0] at ho
      by_cases hu : label S u ∈ e.child.boundary
      · exact .inl ⟨_, h0, by rw [e0]; exact s2 ho hu⟩
      · exact .inr (eat hF hZ hC H hs hc hp h1 hz he (.down he hd h') hw (off (hm hn).2) (hm h2).2 (s4 ho) hu n1 n2)

/-- **Life of a corner.** -/
theorem Gap2_of : CriticalFK.P2246.Gap2 := by
  intro _ S η Z X E k c d t u hs hD hP hR hn htk
  have hF := X.fit
  have hmem : label S t ∈ rear S E c := by
    cases d
    · exact Cyc.mem' (l := rear S E c) hn
    · exact Cyc.mem (l := rear S E c) hn
  obtain ⟨i, r, H⟩ : ∃ i r, Num S k i r := by
    rcases hs with ⟨a, v, rfl, h⟩ | ⟨a, ε, h⟩
    · obtain ⟨i, r, H, -⟩ := num_of_flag h; exact ⟨i, r, H⟩
    · obtain ⟨i, H⟩ := num_of_request h; exact ⟨i, _, H⟩
  by_cases hc : ∃ a b, r = .central a b
  · -- k is a slice of the central ring: then E is one too, and the frontier is the blue root disk
    obtain ⟨a, b, rfl⟩ := hc
    have hE : Central S E := hP.resolve_right fun h => central_first ⟨a, b, H.req⟩ E h.1
    obtain ⟨a', b', hr⟩ := hE
    obtain ⟨iE, HE⟩ := num_of_request hr
    have hf : P2052.front S k = ((mosaicState S.real.sample [] 0).map (·.disk.boundary)).getD [] := by
      unfold P2052.front; rw [H.piece, Option.bind_some, request_eq]; rfl
    cases hca : mosaicCaller S.real.sample [] with
    | none =>
      have : mosaicState S.real.sample [] 0 = none := by simp [mosaicState, hca]
      rw [hf, this] at htk; simp at htk
    | some c₀ =>
      obtain ⟨pair, hp⟩ := P865.cut_of hca
      have h1 : mosaicCaller S.real.sample [] = some (freshCaller S.real.sample.2.1 pair.1 true) := by simp [mosaicCaller, hp]
      have hf' : P2052.front S k = pair.1.boundary := by rw [hf, P874.requestState_zero h1]; rfl
      have hre : rear S E c = (if c then pair.2 else pair.1).boundary := by
        unfold rear
        rw [HE.piece, Option.bind_some, request_eq]
        simp only [hp, Option.map_some, Option.getD_some]
      cases c with
      | false =>
        left
        rw [hre] at hn
        unfold Beside P2052.Follows
        rw [hf']
        exact hn
      | true =>
        exfalso
        rw [hre] at hmem
        rw [hf'] at htk
        obtain ⟨x, -, hx⟩ := P1312.mem_boundary.1 htk
        obtain ⟨y, -, hy⟩ := P1312.mem_boundary.1 hmem
        exact Set.disjoint_left.1 (P874.central_split S.real.sample hp).1 ⟨x, rfl⟩ ⟨y, P656.sideNumber_injective (hy.trans hx.symm)⟩
  have hc' : ∀ a b, r ≠ .central a b := fun a b h => hc ⟨a, b, h⟩
  obtain ⟨p, z, hz, hre, hw, hcl⟩ := start_of hF H hs hc' hD hP hmem htk
  rw [hre] at hn
  -- both triangles at the second base meet Z
  obtain ⟨x, hx1, hx2⟩ := tile_opp S u
  have hd : dist x (corner S d t u) ≤ 2 * η := by
    have hL := state_located hF hz
    cases d with
    | true => exact near_org X.fine u hx1
    | false => exact near_end hL X.fine hn hx1
  have hxZ : x ∈ IGBlueprint.pt '' Z := hR x (by have := X.pos; linarith)
  obtain ⟨zk, hzk, hfk⟩ := front_state hF H (kind_of hF H hs hc')
  refine (along hF X.covers X.closed H hs hc' hcl hz hn htk ⟨x, hx1, hxZ⟩ ⟨x, hx2, hxZ⟩ hw .refl).imp (fun ⟨z', hz', h⟩ => ?_) id
  cases hzk.symm.trans hz'
  unfold Beside P2052.Follows
  rw [hfk]
  exact h
end CriticalFK.P2277
