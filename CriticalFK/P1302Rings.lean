import CriticalFK.P1302Places

/-! P1302: the places of the cuts, part 2: rings are covered by their slices, so the end of a slice
and the length of a ring are sums of recorded outer counts. Then the count. -/
noncomputable section
open Set MeasureTheory
open scoped Classical BigOperators
namespace CriticalFK.P1302
open I01

theorem covered {ι : Type*} [Fintype ι] (G : ι → Prop) (l r : ι → ℕ)
    (hsep : ∀ i j, G i → G j → i ≠ j → r i ≤ l j ∨ r j ≤ l i) (T : ℕ)
    (hT : ∀ i, G i → r i ≤ T ∨ T ≤ l i) (hc : ∀ n < T, ∃ i, G i ∧ l i ≤ n ∧ n < r i) :
    ∃ J : Finset ι, T = ∑ i ∈ J, (r i - l i) := by
  let l' := fun (i : ι) => if G i then l i else 0
  let r' := fun (i : ι) => if G i then r i else 0
  have hs : ∀ i j, i ≠ j → r' i ≤ l' j ∨ r' j ≤ l' i := by
    intro i j hij
    simp only [l', r']
    by_cases h1 : G i <;> by_cases h2 : G j <;> simp only [h1, h2, ite_true, ite_false]
    · exact hsep i j h1 h2 hij
    · exact .inr (Nat.zero_le _)
    · exact .inl (Nat.zero_le _)
    · exact .inl le_rfl
  have h := cut_sum l' r' hs T fun i => by
    simp only [l', r']
    split_ifs with hi
    · exact hT i hi
    · exact .inl (Nat.zero_le _)
  have hg : gaps l' r' T = ∅ := by
    refine Finset.eq_empty_of_forall_notMem fun n hn => ?_
    simp only [gaps, Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨i, hi, h1⟩ := hc n hn.1
    exact hn.2 i (by simpa only [l', r', hi, ite_true] using h1)
  rw [hg, Finset.card_empty, add_zero] at h
  refine ⟨Finset.univ.filter fun j => r' j ≤ T ∧ G j, h.symm.trans ?_⟩
  have e : ∀ i, r' i - l' i = if G i then r i - l i else 0 := by
    intro i; simp only [l', r']; split_ifs <;> simp
  simp only [e]
  rw [← Finset.sum_filter, Finset.filter_filter]

variable {c : FiniteChartCode} {x : PalmSample} {P K : ℝ} {m : MosaicMarks}

/-- Number of outer bases of the ring which a step exposes. -/
def ringLength : F14.Step → ℕ
  | .face _ runs => runs.length
  | _ => 0

theorem jump_read {a : S12.Address} {cut : ℚ} {face : Bool} {n i : ℕ}
    {e : PeelEvent (ST1.representative x.2.1.1.1)} (h : mosaicJump x a P cut face n = some (i,e)) :
    (mosaicTrace x a)[i]? = some e ∧ (face = false → ringLength e.step = 0) := by
  simp only [mosaicJump, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at h
  obtain ⟨i', hi, e', he, rfl, rfl⟩ := h
  refine ⟨he, ?_⟩
  rintro rfl
  have h1 := (List.mem_filter.1 (List.mem_of_getElem? hi)).2
  rw [he] at h1
  simp only [Option.map_some] at h1
  cases hs : e'.step with
  | bridge => rfl
  | face => rw [hs] at h1; simp at h1

theorem jump_facts (hx : finiteMosaicAdmissible x P c.key.requests m) {p : MosaicPiece x}
    (hp : p ∈ finiteMosaicPieces x P c.key.requests m) (hs : p.request.isJump = true) :
    ∃ e, p.events = [e] ∧ p.last = p.first + 1 ∧
      (mosaicTrace x p.request.address)[p.first]? = some e ∧ p.outerStop ≤ ringLength e.step ∧
      p.outerStart ≤ p.outerStop ∧ (p.request.isChunk = false → ringLength e.step = 0) := by
  obtain ⟨i, -, he⟩ := piece_read hp
  have hv := hx.2.1 p hp
  generalize hr : p.request = q at he hs hv ⊢
  cases q with
  | fresh | sweep | central | terminal => simp [MosaicRequest.isJump] at hs
  | bridge a ε =>
    rcases hj : mosaicJump x a P ε false (m.2[i]?.getD 0) with _ | ⟨n, e⟩
    · have := hv.2.1; rw [he] at this
      simp [readMosaicPiece, MosaicRequest.address, hj] at this
    · obtain ⟨h1, h2⟩ := jump_read hj
      refine ⟨e, ?_⟩
      rw [he]
      simp only [readMosaicPiece, MosaicRequest.address, hj]
      have h3 := h2 rfl
      refine ⟨trivial, trivial, h1, ?_, Nat.zero_le _, fun _ => h3⟩
      cases hs : e.step <;> simp [ringLength]
  | face a ε =>
    rcases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with _ | ⟨n, e⟩
    · have := hv.2.1; rw [he] at this
      simp [readMosaicPiece, MosaicRequest.address, hj] at this
    · obtain ⟨h1, -⟩ := jump_read hj
      refine ⟨e, ?_⟩
      rw [he]
      simp only [readMosaicPiece, MosaicRequest.address, hj]
      refine ⟨trivial, trivial, h1, ?_, Nat.zero_le _, fun h => by simp [MosaicRequest.isChunk] at h⟩
      cases hs : e.step <;> simp [ringLength]
  | chunk a ε t u =>
    have hv' := hv.2.2.2
    rw [hr] at hv'
    obtain ⟨-, -, -, -, -, -, -, h5, -, e', he', side, runs, hs', h6⟩ := hv'
    rcases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with _ | ⟨n, e⟩
    · have := hv.2.1; rw [he] at this
      simp [readMosaicPiece, MosaicRequest.address, hj] at this
    · obtain ⟨h1, -⟩ := jump_read hj
      have hev : p.events = [e] := by rw [he]; simp [readMosaicPiece, MosaicRequest.address, hj]
      rw [hev, List.mem_singleton] at he'
      subst he'
      refine ⟨e', hev, ?_, ?_, ?_, h5.le, fun h => by simp [MosaicRequest.isChunk] at h⟩
      · rw [he]; simp only [readMosaicPiece, MosaicRequest.address, hj]
      · rw [he]; simp only [readMosaicPiece, MosaicRequest.address, hj]; exact h1
      · rw [hs']; exact h6

theorem jumps_apart {p q : MosaicPiece x} (hp : p.request.isJump = true)
    (hq : q.request.isJump = true) (h : p.Separate q) (ha : p.request.address = q.request.address)
    (hf : p.first = q.first) (h1 : p.last = p.first + 1) (h2 : q.last = q.first + 1) :
    p.outerStop ≤ q.outerStart ∨ q.outerStop ≤ p.outerStart := by
  unfold MosaicPiece.Separate at h
  cases hr : p.request <;> rw [hr] at hp h ha <;> simp [MosaicRequest.isJump] at hp <;>
  cases hr' : q.request <;> rw [hr'] at hq h ha <;> simp [MosaicRequest.isJump] at hq <;>
  · have := h ha
    simp only [MosaicRequest.isJump, true_and] at this
    omega

theorem centrals_apart {p q : MosaicPiece x} (hp : ∃ t u, p.request = .central t u)
    (hq : ∃ t u, q.request = .central t u) (h : p.Separate q) :
    p.outerStop ≤ q.outerStart ∨ q.outerStop ≤ p.outerStart := by
  obtain ⟨t, u, hp⟩ := hp
  obtain ⟨t', u', hq⟩ := hq
  unfold MosaicPiece.Separate at h
  rw [hp, hq] at h
  exact h

/-- Outer count of a slice, read from the key. -/
def keyOuter (c : FiniteChartCode) (k : RawChartKey c) (j : Fin c.key.schema.chunks) : ℕ :=
  (firstValue c k.2.2.1 (.outer j)).toNat

theorem keyOuter_eq (j : Fin c.key.schema.chunks) {p : MosaicPiece x}
    (hp : pieceWithChunk (finiteMosaicPieces x P c.key.requests m) j = some p) :
    keyOuter c (rawChartKey c x P m) j = p.outerStop - p.outerStart := by
  have hmem : S12.CoordinateKey.outer j ∈ c.key.schema.first :=
    List.mem_append_left _ (List.mem_filter.2 ⟨P532.outer_mem (mosaicRequests c.key.requests) j, rfl⟩)
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hmem
  have h : ∃ i : Fin c.firsts, c.key.schema.first[i] = S12.CoordinateKey.outer j := ⟨⟨i, hi⟩, he⟩
  unfold keyOuter firstValue
  rw [dite_eq_left h]
  have h2 : (rawChartKey c x P m).2.2.1 h.choose =
      mosaicFirstValue x P c.key.requests m (.outer j) := by
    simp only [rawChartKey, chartCoordinates]
    rw [h.choose_spec]
  rw [h2]
  simp [mosaicFirstValue, hp, MosaicPiece.outerCount]

theorem chunk_le (hx : finiteMosaicAdmissible x P c.key.requests m) {p : MosaicPiece x}
    (hp : p ∈ finiteMosaicPieces x P c.key.requests m) (hc : p.request.isChunk = true) :
    p.outerStart ≤ p.outerStop := by
  by_cases hj : p.request.isJump = true
  · obtain ⟨e, -, -, -, -, h, -⟩ := jump_facts hx hp hj; exact h
  · have hv := (hx.2.1 p hp).2.2.2
    cases hr : p.request <;> rw [hr] at hv hc hj <;>
      simp [MosaicRequest.isChunk, MosaicRequest.isJump] at hc hj
    exact hv.2.2.2.2.2.2.1.le

/-- PLACE OF A RING SLICE. -/
theorem ring_place (hx : c.Realized x P m) (hf : Filled c x P m) {p : MosaicPiece x}
    (hp : p ∈ finiteMosaicPieces x P c.key.requests m) (hc : p.request.isChunk = true) :
    ∃ J J' : Finset (Fin c.key.schema.chunks),
      p.outerStop = ∑ i ∈ J, keyOuter c (rawChartKey c x P m) i ∧
      (if p.request.isJump = true then (∀ e ∈ p.events, ringLength e.step =
          ∑ i ∈ J', keyOuter c (rawChartKey c x P m) i)
        else palmBlue x = ∑ i ∈ J', keyOuter c (rawChartKey c x P m) i) := by
  set ps := finiteMosaicPieces x P c.key.requests m with hps
  set ch := ps.filter (fun p => p.request.isChunk) with hch
  have hlen : c.key.schema.chunks = ch.length := by
    have e := congrArg (fun l => (l.filter MosaicRequest.isChunk).length)
      (P562.finiteMosaicPieces_requests x P c.key.requests m)
    symm
    simp only [List.filter_map, List.length_map, Function.comp_def] at e
    exact e
  let q : Fin c.key.schema.chunks → MosaicPiece x := fun i => ch[(i.cast hlen).val]
  have hq : ∀ i, q i ∈ ps ∧ (q i).request.isChunk = true := fun i =>
    List.mem_filter.1 (List.getElem_mem (i.cast hlen).isLt)
  have hsur : ∀ r ∈ ps, r.request.isChunk = true → ∃ i, q i = r := by
    intro r hr hr'
    obtain ⟨n, hn, hrn⟩ := List.getElem_of_mem (List.mem_filter.2 ⟨hr, hr'⟩ : r ∈ ch)
    exact ⟨⟨n, hlen ▸ hn⟩, hrn⟩
  have hk : ∀ i, keyOuter c (rawChartKey c x P m) i = (q i).outerStop - (q i).outerStart := fun i =>
    keyOuter_eq i (List.getElem?_eq_getElem (i.cast hlen).isLt)
  have hpw := List.pairwise_iff_getElem.1 (hx.1.2.2.1.sublist (List.filter_sublist
      (p := fun p : MosaicPiece x => p.request.isChunk)))
  have key : ∀ (G : Fin c.key.schema.chunks → Prop) (T : ℕ),
      (∀ i j, G i → G j → i ≠ j →
        (q i).outerStop ≤ (q j).outerStart ∨ (q j).outerStop ≤ (q i).outerStart) →
      (∀ i, G i → (q i).outerStop ≤ T) →
      (∀ n < T, ∃ i, G i ∧ (q i).outerStart ≤ n ∧ n < (q i).outerStop) → ∀ i, G i →
      ∃ J J' : Finset (Fin c.key.schema.chunks),
        (q i).outerStop = ∑ i ∈ J, keyOuter c (rawChartKey c x P m) i ∧
        T = ∑ i ∈ J', keyOuter c (rawChartKey c x P m) i := by
    intro G T h1 h2 h3 i hi
    obtain ⟨J, hJ⟩ := covered G (fun i => (q i).outerStart) (fun i => (q i).outerStop) h1
      (q i).outerStop (fun j hj => by
        by_cases hij : j = i
        · subst hij; exact .inl le_rfl
        · rcases h1 j i hj hi hij with h | h
          · exact .inl (h.trans (chunk_le hx.1 (hq i).1 (hq i).2))
          · exact .inr h)
      (fun n hn => h3 n (hn.trans_le (h2 i hi)))
    obtain ⟨J', hJ'⟩ := covered G (fun i => (q i).outerStart) (fun i => (q i).outerStop) h1 T
      (fun j hj => .inl (h2 j hj)) h3
    exact ⟨J, J', by simpa only [hk] using hJ, by simpa only [hk] using hJ'⟩
  obtain ⟨i, rfl⟩ := hsur p hp hc
  by_cases hj : (q i).request.isJump = true
  · simp only [hj, ite_true]
    obtain ⟨e, he, hl, ht, hst, -, -⟩ := jump_facts hx.1 (hq i).1 hj
    let G : Fin c.key.schema.chunks → Prop := fun j => (q j).request.isJump = true ∧
      (q j).request.address = (q i).request.address ∧ (q j).first = (q i).first
    have hG : ∀ j, G j → (q j).outerStop ≤ ringLength e.step := by
      rintro j ⟨h1, h2, h3⟩
      obtain ⟨e', -, -, ht', hst', -, -⟩ := jump_facts hx.1 (hq j).1 h1
      rw [h2, h3, ht] at ht'
      cases ht'; exact hst'
    obtain ⟨J, J', h1, h2⟩ := key G (ringLength e.step) (by
        intro a b ha hb hab
        obtain ⟨_, -, hla, -⟩ := jump_facts hx.1 (hq a).1 ha.1
        obtain ⟨_, -, hlb, -⟩ := jump_facts hx.1 (hq b).1 hb.1
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
        · exact jumps_apart ha.1 hb.1 (hpw _ _ (a.cast hlen).isLt (b.cast hlen).isLt h)
            (ha.2.1.trans hb.2.1.symm) (ha.2.2.trans hb.2.2.symm) hla hlb
        · exact (jumps_apart hb.1 ha.1 (hpw _ _ (b.cast hlen).isLt (a.cast hlen).isLt h)
            (hb.2.1.trans ha.2.1.symm) (hb.2.2.trans ha.2.2.symm) hlb hla).symm)
      hG (by
        intro n hn
        cases hs : e.step with
        | bridge => rw [hs] at hn; simp [ringLength] at hn
        | face s runs =>
          rw [hs] at hn
          obtain ⟨r, hr, h1, h2, h3, h4, h5⟩ := hf.2.2.1 _ (hq i).1 hj e (by simp [he]) s runs hs n hn
          have hrc : r.request.isChunk = true := by
            by_contra hb
            obtain ⟨e', -, -, -, h6, -, h7⟩ := jump_facts hx.1 hr h2
            have := h7 (by simpa using hb)
            omega
          obtain ⟨j, rfl⟩ := hsur r hr hrc
          exact ⟨j, ⟨h2, h1, h3⟩, h4, h5⟩) i ⟨hj, rfl, rfl⟩
    refine ⟨J, J', h1, fun e' he' => ?_⟩
    rw [he, List.mem_singleton] at he'
    rw [he']; exact h2
  · simp only [hj]
    have hcen : ∀ r : MosaicPiece x, r.request.isChunk = true → r.request.isJump ≠ true →
        ∃ t u, r.request = .central t u := by
      intro r h1 h2
      cases hr : r.request <;> rw [hr] at h1 h2 <;>
        simp [MosaicRequest.isChunk, MosaicRequest.isJump] at h1 h2
      exact ⟨_, _, rfl⟩
    refine key (fun j => ∃ t u, (q j).request = .central t u) (palmBlue x) ?_ ?_ ?_ i
      (hcen _ (hq i).2 hj)
    · intro a b ha hb hab
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · exact centrals_apart ha hb (hpw _ _ (a.cast hlen).isLt (b.cast hlen).isLt h)
      · exact (centrals_apart hb ha (hpw _ _ (b.cast hlen).isLt (a.cast hlen).isLt h)).symm
    · rintro j ⟨t, u, hr⟩
      have hv := (hx.1.2.1 _ (hq j).1).2.2.2
      rw [hr] at hv
      exact hv.2.2.2.2.2.2.2
    · intro n hn
      obtain ⟨r, hr, ⟨t, u, hr'⟩, h4, h5⟩ := hf.2.1 n hn
      obtain ⟨j, rfl⟩ := hsur r hr (by rw [hr']; rfl)
      exact ⟨j, ⟨t, u, hr'⟩, h4, h5⟩

end CriticalFK.P1302
