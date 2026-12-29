import CriticalFK.P1649Step

/-! P1649: labels of a child on the frames of its parent, and the first frame of a caller in places of its rim. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1649
open I01 S08 S03 P799 P961 P965 P872 P873 P1514

variable {x : PalmSample} {n : S12.Address} {l s : ℕ} {σ : F14.Side} {g p v v' : ℕ}

/-- The first frame of a caller: rim of length `R`, target at `T`, source at `S`. -/
structure Start (x : PalmSample) (n : S12.Address) (R T S : ℕ) : Prop where
  hT : T < R
  hS : S < R
  tgt_eq : targetAt x n = T
  rim_eq : rimLen x n = R
  src_eq : sourceAt x n = S
  len : R = sideLen x n 0 .left + sideLen x n 0 .right + 2
  cyc : S + sideLen x n 0 .left + 1 = T ∨ S + sideLen x n 0 .left + 1 = T + R
  left : ∀ g v, On x n 0 .left g v ↔ g < sideLen x n 0 .left ∧ Rim x n ((T + R - 1 - g) % R) v
  right : ∀ g v, On x n 0 .right g v ↔ g < sideLen x n 0 .right ∧ Rim x n ((T + 1 + g) % R) v
  act : ∀ v, IsA x n 0 v ↔ Rim x n S v
  tgt : ∀ v, IsT x n 0 v ↔ Rim x n T v
  inj : ∀ {p p' v}, Rim x n p v → Rim x n p' v → p = p'
  val : ∀ {p v v'}, Rim x n p v → Rim x n p v' → v = v'
  lt : ∀ {p v}, Rim x n p v → p < R
  ex : ∀ {p}, p < R → ∃ v, Rim x n p v

theorem start_of (H : Alive x n) (hv : ∀ c, mosaicCaller x n = some c → P656.CallerValid c) : ∃ R T S, Start x n R T S := by
  obtain ⟨⟨c, hc⟩, h0⟩ := H
  have ht : (c.target x.2.1).isSome := by
    by_contra hn
    have : c.target x.2.1 = none := by simpa using hn
    rw [mosaicTrace, hc] at h0
    simp [callerTrace, this] at h0
  obtain ⟨R, T, S, hR, h1, h2, h3, h4, h5, h6, h7, h8⟩ := rim_facts hc (hv c hc) ht
  have hnd := P656.boundary_nodup c.disk (hv c hc).1
  have hrim : ∀ {p v}, Rim x n p v ↔ c.disk.boundary[p]? = some v := fun {p v} =>
    ⟨fun ⟨c', hc', h⟩ => by cases hc.symm.trans hc'; exact h, fun h => ⟨c, hc, h⟩⟩
  have hs : ∀ s, sideLen x n 0 s = ((frameAt c.disk.boundary S T).sideList s).length := fun s => by
    simp only [sideLen, h8, Option.map_some, Option.getD_some]
  have hon : ∀ s g v, On x n 0 s g v ↔ ((frameAt c.disk.boundary S T).sideList s)[g]? = some v := fun s g v =>
    ⟨fun ⟨z, hz, h⟩ => by cases h8.symm.trans hz; exact h, fun h => ⟨_, h8, h⟩⟩
  have hget : ∀ {p v}, p < R → (c.disk.boundary[p]?.getD 0 = v ↔ c.disk.boundary[p]? = some v) := fun {p v} hp => by
    rw [List.getElem?_eq_getElem (by omega)]; simp
  refine ⟨R, T, S, h4, h5, h1.symm, h2.symm, by rw [h3]; simp [sourceAt, hc], h6, h7, fun g v => ?_, fun g v => ?_, fun v => ?_, fun v => ?_,
    fun h h' => ?_, fun h h' => ?_, fun h => ?_, fun {p} hp => ?_⟩
  · rw [hon, hrim, hs]
    constructor
    · intro h
      have hg := (List.getElem?_eq_some_iff.1 h).1
      rw [first_left (by omega) hg, hR] at h; exact ⟨hg, h⟩
    · rintro ⟨hg, h⟩; rw [first_left (by omega) hg, hR]; exact h
  · rw [hon, hrim, hs]
    constructor
    · intro h
      have hg := (List.getElem?_eq_some_iff.1 h).1
      rw [first_right (by omega) hg, hR] at h; exact ⟨hg, h⟩
    · rintro ⟨hg, h⟩; rw [first_right (by omega) hg, hR]; exact h
  · rw [hrim, ← hget h5, ← P656.frameAt_active _ (t := T) (by omega)]
    exact ⟨fun ⟨z, hz, h⟩ => by cases h8.symm.trans hz; exact h, fun h => ⟨_, h8, h⟩⟩
  · rw [hrim, ← hget h4, ← P656.frameAt_target _ (s := S) (by omega)]
    exact ⟨fun ⟨z, hz, h⟩ => by cases h8.symm.trans hz; exact h, fun h => ⟨_, h8, h⟩⟩
  · obtain ⟨a1, a2⟩ := List.getElem?_eq_some_iff.1 (hrim.1 h)
    obtain ⟨b1, b2⟩ := List.getElem?_eq_some_iff.1 (hrim.1 h')
    exact (List.Nodup.getElem_inj_iff hnd).1 (a2.trans b2.symm)
  · exact Option.some.inj ((hrim.1 h).symm.trans (hrim.1 h'))
  · rw [← hR]; exact (List.getElem?_eq_some_iff.1 (hrim.1 h)).1
  · exact ⟨_, hrim.2 (List.getElem?_eq_getElem (by omega))⟩

theorem bridgeList_get (b : SlotFrame) {k : ℕ} (hk : k ≤ (b.sideList σ).length) (p : ℕ) : (bridgeList b σ k)[p]? =
    if p < k then (b.sideList σ)[if σ = .left then (b.sideList σ).length - 1 - p else (b.sideList σ).length - k + p]? else none := by
  cases σ
  · simp only [bridgeList, SlotFrame.sideList, ite_true] at hk ⊢
    split_ifs with h
    · rw [List.getElem?_reverse (by simp; omega), List.getElem?_drop, List.length_drop]
      congr 1; omega
    · rw [List.getElem?_eq_none]; simp; omega
  · simp only [bridgeList, SlotFrame.sideList, reduceCtorEq, ite_false] at hk ⊢
    split_ifs with h
    · rw [List.getElem?_drop]
    · rw [List.getElem?_eq_none]; simp; omega

/-- What a bridge does with the frame. -/
theorem bridge_frame {z : PeelState (ST1.representative x.2.1.1.1)} {e : PeelEvent (ST1.representative x.2.1.1.1)}
    (hv : IsPeelEvent x.2.1 z e) {k : ℕ} (hs : e.step = .bridge σ k) :
    k + 2 ≤ (z.frame.sideList σ).length ∧ (e.after.frame.sideList σ).length = (z.frame.sideList σ).length - k - 2 ∧
      (∀ τ, τ ≠ σ → e.after.frame.sideList τ = z.frame.sideList τ) ∧
      (z.frame.sideList σ)[(z.frame.sideList σ).length - k - 2]? = some e.after.frame.active := by
  rcases e with ⟨st, ins, C, W⟩
  dsimp only at hs; subst hs
  have h4 := hv.2.2.1
  have h5 := hv.2.2.2.2
  cases ins with
  | face => exact h5.elim
  | bridge s' j p =>
    obtain ⟨rfl, rfl, -⟩ := h5
    change bridgeSlots _ _ _ _ = _ at h4
    rw [P160.bridge_eq] at h4
    split_ifs at h4 with h0 h1
    obtain ⟨d, -, h4⟩ := Option.bind_eq_some_iff.1 h4
    obtain ⟨a, h6, h4⟩ := Option.bind_eq_some_iff.1 h4
    split_ifs at h4
    have h4 := Option.some.inj h4
    dsimp only at h4 ⊢
    rw [← h4]
    cases σ
    · refine ⟨h1, by simp [SlotFrame.replace, SlotFrame.sideList]; omega, fun τ hτ => ?_, h6⟩
      cases τ
      · exact absurd rfl hτ
      · rfl
    · refine ⟨h1, by simp [SlotFrame.replace, SlotFrame.sideList]; omega, fun τ hτ => ?_, h6⟩
      cases τ
      · rfl
      · exact absurd rfl hτ

/-- **A child and its parent.** -/
theorem child_rel (H : Alive x n) (hc : ∃ d, mosaicCaller x (child n s) = some d) :
    ∃ e, (mosaicTrace x n)[birthStep x n s]? = some e ∧
      (∀ v, Lies x (child n s) v → (∀ l ≤ birthStep x n s, Bd x n l v → Bd x n (birthStep x n s) v ∧ ∃ p, Rim x (child n s) p v) ∧
        ∀ l, birthStep x n s < l → ¬ Bd x n l v) ∧
      (∀ σ r, e.step = .face σ r → ∀ l v, Lies x (child n s) v → ¬ Bd x n l v) ∧
      ∀ σ k, e.step = .bridge σ k → k + 2 ≤ sideLen x n (birthStep x n s) σ ∧
        sideLen x n (birthStep x n s + 1) σ = sideLen x n (birthStep x n s) σ - k - 2 ∧
        (∀ d, mosaicCaller x (child n s) = some d → d.disk.boundary.length = k) ∧
        (∀ p v, Rim x (child n s) p v ↔ p < k ∧ On x n (birthStep x n s) σ (if σ = .left then sideLen x n (birthStep x n s) σ - 1 - p
          else sideLen x n (birthStep x n s) σ - k + p) v) := by
  obtain ⟨d, hd⟩ := hc
  obtain ⟨e, c, hc, he, hdisk, hN, hsub, -⟩ := birth_data hd
  obtain ⟨z, hz, hv, -, hspl, hz'⟩ := step_data hc he
  have hrim : ∀ {p v}, Rim x (child n s) p v ↔ e.child.boundary[p]? = some v := fun {p v} =>
    ⟨fun ⟨c', hc', h⟩ => by cases hd.symm.trans hc'; rw [← hdisk]; exact h, fun h => ⟨d, hd, by rw [hdisk]; exact h⟩⟩
  have hlt : birthStep x n s < (mosaicTrace x n).length := (List.getElem?_eq_some_iff.1 he).1
  have key : ∀ v, Lies x (child n s) v → (∀ l ≤ birthStep x n s, Bd x n l v → Bd x n (birthStep x n s) v ∧ ∃ p, Rim x (child n s) p v) := by
    rintro v ⟨a, ha, rfl⟩ l hl ⟨w, hw, h⟩
    rw [hN] at ha
    obtain ⟨a, rfl⟩ := ha
    obtain ⟨b, hb⟩ := hspl.child ⟨a, rfl⟩
    have ho := old_state hc hl hw hz (oldBoundary_of_subset (H.valid hw).1 fun _ h => h)
    refine ⟨⟨z, hz, P1312.mem_boundary.2 ⟨b, ho b (by rw [hb]; exact h), by rw [hb]⟩⟩, ?_⟩
    obtain ⟨f, hf, hfe⟩ := (P659.event_sub hv).1
    have h1 := oldBoundary_sub ho hf hfe a h
    obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 (P1312.mem_boundary.2 ⟨a, h1, rfl⟩)
    exact ⟨p, hrim.2 hp⟩
  refine ⟨e, he, fun v hL => ⟨key v hL, ?_⟩, fun σ r hs l v hL h => ?_, fun σ k hs => ?_⟩
  · rintro l hl ⟨w, hw, h⟩
    obtain ⟨a, ha, rfl⟩ := hL
    rw [hN] at ha
    obtain ⟨b, -, hb⟩ := P1312.mem_boundary.1 h
    have hb := sideNumber_injective' hb
    exact Set.disjoint_left.1 (at_st hc hl) (hsub ha) ⟨w, hw, ⟨b, hb⟩⟩
  · rcases Nat.lt_or_ge (birthStep x n s) l with hl | hl
    · obtain ⟨w, hw, h⟩ := h
      obtain ⟨a, ha, rfl⟩ := hL
      rw [hN] at ha
      obtain ⟨b, -, hb⟩ := P1312.mem_boundary.1 h
      exact Set.disjoint_left.1 (at_st hc hl) (hsub ha) ⟨w, hw, ⟨b, sideNumber_injective' hb⟩⟩
    · obtain ⟨⟨w, hw, h1⟩, p, hp⟩ := key v hL l hl h
      cases hz.symm.trans hw
      exact face_child_new hv (oldBoundary_of_subset hv.1.1 fun _ h => h) hs v (List.mem_of_getElem? (hrim.1 hp)) h1
  · obtain ⟨h1, h2, -⟩ := bridge_frame hv hs
    have hb := bridgeBoundaries_of _ x.2.1 z e hv σ k hs
    have e1 : sideLen x n (birthStep x n s) σ = (z.frame.sideList σ).length := sideLen_eq hz σ
    refine ⟨by rw [e1]; exact h1, by rw [e1, sideLen_eq hz']; exact h2, fun d' hd' => ?_, fun p v => ?_⟩
    · cases hd.symm.trans hd'
      rw [hdisk, hb, bridgeList_length _ _ (by omega)]
    · rw [hrim, hb, bridgeList_get _ (by omega), e1]
      split_ifs with h3 h4 <;> simp only [h3, true_and, false_and, reduceCtorEq]
      · exact ⟨fun h => ⟨z, hz, h⟩, fun ⟨w, hw, h⟩ => by cases hz.symm.trans hw; exact h⟩
      · exact ⟨fun h => ⟨z, hz, h⟩, fun ⟨w, hw, h⟩ => by cases hz.symm.trans hw; exact h⟩
where
  sideNumber_injective' {a b : TutteSide (ST1.representative x.2.1.1.1)} (h : sideNumber a = sideNumber b) : a = b :=
    P656.sideNumber_injective h

theorem Lies.up (hc : ∃ d, mosaicCaller x (child n s) = some d) (h : Lies x (child n s) v) : Lies x n v := by
  obtain ⟨d, hd⟩ := hc
  obtain ⟨e, c, hc, he, -, hN, hsub, -⟩ := birth_data hd
  obtain ⟨a, ha, h⟩ := h
  exact ⟨a, st_sub hc _ (at_sub _ (hsub (hN ▸ ha))), h⟩

theorem Rim.lies (h : Rim x n p v) : Lies x n v := by
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨d, -, hd⟩ := P1312.mem_boundary.1 (List.mem_of_getElem? h)
  exact ⟨_, by rw [P865.nameDarts_eq hc]; exact ⟨d, rfl⟩, hd⟩

end CriticalFK.P1649
