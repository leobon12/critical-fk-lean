import CriticalFK.P1598Prod

/-! P1598: every sweep ends at a neutral mark or at a designated jump; every slice ends at a neutral mark or it is
the last one of its ring. Numbers of sweeps, slices and bridges. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1598
open I01 P1302

variable {c : FiniteChartCode} {x y : PalmSample} {K P : ℝ} {m : MosaicMarks}

theorem designated {a : S12.Address} {i l : ℕ} (h : designatedStep x P (rq c) m a i = some l) :
    ∃ r, (rq c)[i]? = some r ∧ r.isJump = true ∧ r.address = a ∧ (pc c x P m i r).first = l := by
  have key : ∀ (r : MosaicRequest) (ε : ℚ) (f : Bool), (mosaicJumpIndices x a P ε f)[m.2[i]?.getD 0]? = some l →
      ∃ e, mosaicJump x a P ε f (m.2[i]?.getD 0) = some (l, e) := by
    intro r ε f h
    have h1 := List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? h)).1
    exact ⟨_, by unfold mosaicJump; rw [h]; simp only [Option.bind_eq_bind, Option.bind_some]; rw [List.getElem?_eq_getElem h1]; rfl⟩
  unfold designatedStep at h
  dsimp only at h
  split at h
  · rename_i b ε hq
    split_ifs at h with hb
    subst hb
    obtain ⟨e, he⟩ := key (.bridge b ε) ε false h
    refine ⟨_, hq, rfl, rfl, ?_⟩
    simp only [pc, readMosaicPiece, MosaicRequest.address, he]
  · rename_i b ε hq
    split_ifs at h with hb
    subst hb
    obtain ⟨e, he⟩ := key (.face b ε) ε true h
    refine ⟨_, hq, rfl, rfl, ?_⟩
    simp only [pc, readMosaicPiece, MosaicRequest.address, he]
  · rename_i b ε t u hq
    split_ifs at h with hb
    subst hb
    obtain ⟨e, he⟩ := key (.chunk b ε t u) ε true h
    refine ⟨_, hq, rfl, rfl, ?_⟩
    simp only [pc, readMosaicPiece, MosaicRequest.address, he]
  · cases h

theorem jump_place (G : Good c K P m x) {i r} (hi : (rq c)[i]? = some r) (hj : r.isJump = true) :
    (⟨r.address, (pc c x P m i r).first⟩ : Σ _ : S12.Address, ℕ) ∈ (Pl c x P m).filter (Jmp c x P m) := by
  obtain ⟨e, -, -, h1, h2, h3⟩ := G.jump_data hi hj
  exact Finset.mem_filter.2 ⟨mem_Pl.2 ⟨h3, by change (pc c x P m i r).first < stopStep c x P m r.address; omega⟩, i, r, hi, hj, rfl, rfl⟩

/-- A sweep which does not end at a mark ends at a jump. -/
theorem sweep_end (G : Good c K P m x) {i a t u} (hi : (rq c)[i]? = some (.sweep a t u)) (hu : ∀ lo hi' k, u ≠ .mark lo hi' k) :
    (⟨a, (pc c x P m i (.sweep a t u)).last⟩ : Σ _ : S12.Address, ℕ) ∈ (Pl c x P m).filter (Jmp c x P m) := by
  have hv := G.real.1.2.1 _ (pc_mem hi)
  unfold MosaicPiece.Valid at hv
  rw [pc_request] at hv
  obtain ⟨-, -, -, -, ⟨-, hu2, hu3⟩, hlt, -⟩ := hv
  have hlast : (pc c x P m i (.sweep a t u)).last = requestStep x P (rq c) m a u := rfl
  cases u with
  | mark lo hi' k => exact absurd rfl (hu lo hi' k)
  | stop => exact absurd rfl hu2
  | start => rw [hlast] at hlt; simp [requestStep] at hlt
  | beforeJump j =>
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (hu3 j (.inl rfl))
    obtain ⟨r, h1, h2, h3, h4⟩ := designated hl
    have : (pc c x P m i (.sweep a t (.beforeJump j))).last = (pc c x P m j r).first := by
      rw [hlast, h4]; simp only [requestStep]; rw [hl]; rfl
    rw [this, ← h3]
    exact jump_place G h1 h2
  | afterJump j =>
    exfalso
    obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 (hu3 j (.inr rfl))
    obtain ⟨r, h1, h2, h3, h4⟩ := designated hl
    have h5 : (pc c x P m i (.sweep a t (.afterJump j))).last = (pc c x P m j r).first + 1 := by
      rw [hlast, h4]; simp only [requestStep]; rw [hl]; rfl
    obtain ⟨e, -, -, h6, -⟩ := G.jump_data h1 h2
    have hij : i ≠ j := by
      rintro rfl
      rw [hi] at h1
      have := Option.some.inj h1
      rw [← this] at h2; cases h2
    have hsep : (pc c x P m i (.sweep a t (.afterJump j))).Separate (pc c x P m j r) := G.adm.separate _ _ _ _ hi h1 hij
    unfold MosaicPiece.Separate at hsep
    rw [pc_request, pc_request] at hsep
    cases r <;> simp [MosaicRequest.isJump] at h2 <;>
    · have := hsep h3.symm
      simp only [MosaicRequest.isJump, Bool.false_eq_true, false_and, or_false] at this
      omega

def markedSweep (q : MosaicRequest) : Bool := match q with | .sweep _ _ (.mark _ _ _) => true | _ => false
def markedRing (q : MosaicRequest) : Bool := match q with | .chunk _ _ _ (.mark _ _ _) | .central _ (.mark _ _ _) => true | _ => false

/-- Numbers of the requests of one kind. -/
def Idx (l : List MosaicRequest) (p : MosaicRequest → Bool) : Finset ℕ :=
  (Finset.range l.length).filter fun i => ((l[i]?).map p).getD false = true

theorem mem_Idx {l : List MosaicRequest} {p : MosaicRequest → Bool} {i : ℕ} : i ∈ Idx l p ↔ ∃ r, l[i]? = some r ∧ p r = true := by
  simp only [Idx, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2⟩
    rw [List.getElem?_eq_getElem h1] at h2 ⊢
    exact ⟨_, rfl, h2⟩
  · rintro ⟨r, h1, h2⟩
    exact ⟨(List.getElem?_eq_some_iff.1 h1).1, by rw [h1]; exact h2⟩

theorem filter_card (p : MosaicRequest → Bool) (l : List MosaicRequest) : (l.filter p).length = (Idx l p).card := by
  induction l using List.reverseRecOn with
  | nil => simp [Idx]
  | append_singleton l r ih =>
    have h1 : Idx (l ++ [r]) p = if p r = true then insert l.length (Idx l p) else Idx l p := by
      ext i
      have h2 : i ∈ Idx (l ++ [r]) p ↔ i ∈ Idx l p ∨ i = l.length ∧ p r = true := by
        rw [mem_Idx, mem_Idx]
        constructor
        · rintro ⟨r', h3, h4⟩
          rcases lt_trichotomy i l.length with h | h | h
          · rw [List.getElem?_append_left h] at h3; exact .inl ⟨r', h3, h4⟩
          · subst h; simp at h3; subst h3; exact .inr ⟨rfl, h4⟩
          · rw [List.getElem?_eq_none (by simp; omega)] at h3; cases h3
        · rintro (⟨r', h3, h4⟩ | ⟨rfl, h4⟩)
          · exact ⟨r', by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h3).1]; exact h3, h4⟩
          · exact ⟨r, by simp, h4⟩
      rw [h2]
      split_ifs with h <;> simp [h, or_comm]
    rw [List.filter_append, List.length_append, ih, h1]
    by_cases hp : p r = true
    · rw [ite_eq_left hp, Finset.card_insert_of_notMem (by simp [Idx])]; simp [hp]
    · rw [ite_eq_right hp]; simp [hp]

theorem sweeps_le (G : Good c K P m x) : c.key.schema.sweeps ≤ clockMarks c + nJ c x P m := by
  have h1 : c.key.schema.sweeps = ((rq c).filter MosaicRequest.isSweep).length := rfl
  have h2 : clockMarks c = ((rq c).filter markedSweep).length := rfl
  rw [h1, h2, filter_card, filter_card]
  set A := Idx (rq c) MosaicRequest.isSweep
  set B := Idx (rq c) markedSweep
  have h3 : (A \ B).card ≤ nJ c x P m := by
    have key : ∀ i ∈ A \ B, ∃ a t u, (rq c)[i]? = some (.sweep a t u) ∧ ∀ lo hi k, u ≠ .mark lo hi k := by
      intro i hi
      obtain ⟨hA, hB⟩ := Finset.mem_sdiff.1 hi
      obtain ⟨r, h4, h5⟩ := mem_Idx.1 hA
      cases r <;> simp [MosaicRequest.isSweep] at h5
      rename_i a t u
      refine ⟨a, t, u, h4, ?_⟩
      rintro lo hi k rfl
      exact hB (mem_Idx.2 ⟨_, h4, rfl⟩)
    refine Finset.card_le_card_of_injOn (fun i => (⟨(((rq c)[i]?).map (·.address)).getD [],
      (((rq c)[i]?).map fun r => (pc c x P m i r).last).getD 0⟩ : Σ _ : S12.Address, ℕ)) ?_ ?_
    · intro i hi
      obtain ⟨a, t, u, h4, h5⟩ := key i hi
      simp only [h4, Option.map_some, Option.getD_some]
      exact sweep_end G h4 h5
    · intro i hi j hj hij
      obtain ⟨a, t, u, h4, h5⟩ := key i hi
      obtain ⟨b, t', u', h6, h7⟩ := key j hj
      simp only [h4, h6, Option.map_some, Option.getD_some, Sigma.mk.injEq, heq_eq_eq] at hij
      by_contra hne
      have h8 := sweeps_apart (p := pc c x P m i (.sweep a t u)) (q := pc c x P m j (.sweep b t' u')) (by rw [pc_request]; rfl)
        (by rw [pc_request]; rfl) (G.adm.separate _ _ _ _ h4 h6 hne) (by rw [pc_request, pc_request]; exact hij.1)
      have h9 := (sweep_facts G.real.1 (pc_mem h4) (by rw [pc_request]; rfl)).1
      have h10 := (sweep_facts G.real.1 (pc_mem h6) (by rw [pc_request]; rfl)).1
      have h11 := hij.2
      omega
  have h4 := Finset.card_le_card_sdiff_add_card (s := A) (t := B)
  omega

/-- A slice which does not end at a mark reaches the end of its ring. -/
theorem slice_end (G : Good c K P m x) {i r} (hi : (rq c)[i]? = some r) (hr : r.isChunk = true) (hm : markedRing r = false) :
    (pc c x P m i r).outerStart < (pc c x P m i r).outerStop ∧ (pc c x P m i r).outerStop = (ringRuns (pc c x P m i r)).length := by
  have hv := G.real.1.2.1 _ (pc_mem hi)
  unfold MosaicPiece.Valid at hv
  rw [pc_request] at hv
  cases r with
  | fresh | sweep | terminal | bridge => simp [MosaicRequest.isChunk] at hr
  | central t u =>
    obtain ⟨-, -, -, -, -, -, h5, -, -, h6, -⟩ := hv
    refine ⟨h6, ?_⟩
    rw [ring_central ⟨t, u, pc_request _ _⟩, central_length]
    have h7 : (pc c x P m i (.central t u)).outerStop = ⌊(palmBlue x : ℝ) * mosaicTime m u⌋₊ := rfl
    cases u with
    | mark => simp [markedRing] at hm
    | stop => rw [h7]; simp [mosaicTime]
    | start => rw [h7] at h6; simp [mosaicTime] at h6
    | beforeJump | afterJump => simp [MosaicTime.isJumpCut] at h5
  | face a ε =>
    obtain ⟨e, sd, runs, -, h2, h3, h4, h5⟩ := chunk_face G.real.1 hi hr rfl
    obtain ⟨h6, h7⟩ := h5 ⟨a, ε, rfl⟩
    have h8 := (trace_step h3 ⟨0, S03.pointDisk⟩).1
    unfold Fit at h8
    simp only [h2] at h8
    rw [h4, h6, h7]
    exact ⟨h8.1, rfl⟩
  | chunk a ε t u =>
    obtain ⟨-, -, -, -, -, -, -, h5, -, -, h6, -⟩ := hv
    refine ⟨h6, ?_⟩
    obtain ⟨e, sd, runs, h1, h2, h3, h4, -⟩ := chunk_face G.real.1 hi hr rfl
    rw [h4]
    have h7 : (pc c x P m i (.chunk a ε t u)).outerStop = ⌊(runs.length : ℝ) * mosaicTime m u⌋₊ := by
      cases hj : mosaicJump x a P ε true (m.2[i]?.getD 0) with
      | none => simp [pc, readMosaicPiece, MosaicRequest.address, hj] at h1
      | some je =>
        obtain ⟨j, e'⟩ := je
        simp only [pc, readMosaicPiece, MosaicRequest.address, hj, List.singleton_inj] at h1 ⊢
        rw [h1, h2]
    cases u with
    | mark => simp [markedRing] at hm
    | stop => rw [h7]; simp [mosaicTime]
    | start => rw [h7] at h6; simp [mosaicTime] at h6
    | beforeJump | afterJump => simp [MosaicTime.isJumpCut] at h5

def isBr (q : MosaicRequest) : Bool := match q with | .bridge _ _ => true | _ => false

/-- Two bridges are not the same step. -/
theorem bridge_once (G : Good c K P m x) {i j a b ε δ} (hi : (rq c)[i]? = some (.bridge a ε)) (hj : (rq c)[j]? = some (.bridge b δ))
    (ha : a = b) (hf : (pc c x P m i (.bridge a ε)).first = (pc c x P m j (.bridge b δ)).first) : i = j := by
  subst ha
  by_contra hne
  obtain ⟨d, hd, -⟩ := P1597.bridge_foot G.adm hi
  have h1 := (G.adm.apart _ _ _ _ hi hj hne).1
  obtain ⟨e, h2, h3, -⟩ := G.jump_data hi rfl
  obtain ⟨e', h4, h5, -⟩ := G.jump_data hj rfl
  have he : e = e' := by
    rw [hf] at h3
    exact Option.some.inj (h3.symm.trans h5)
  have hb : (pc c x P m i (.bridge a ε)).before = (pc c x P m j (.bridge a δ)).before := by
    rw [jump_before rfl (by rw [h2]; simp), jump_before rfl (by rw [h4]; simp), hf]; rfl
  have hO : (pc c x P m i (.bridge a ε)).ownedDarts = (pc c x P m j (.bridge a δ)).ownedDarts := by
    unfold MosaicPiece.ownedDarts
    rw [pc_request, pc_request, hb, h2, h4, he]
  exact Set.disjoint_left.1 h1 hd (hO ▸ hd)

theorem slices_le (G : Good c K P m x) : c.key.schema.chunks + ((rq c).filter isBr).length ≤ 1 + nJ c x P m + ringMarks c := by
  have h1 : c.key.schema.chunks = ((rq c).filter MosaicRequest.isChunk).length := rfl
  have h2 : ringMarks c = ((rq c).filter markedRing).length := rfl
  have h3 : ((rq c).filter MosaicRequest.isChunk).length + ((rq c).filter isBr).length =
      ((rq c).filter fun r => r.isChunk || isBr r).length := by
    generalize rq c = l
    induction l with
    | nil => rfl
    | cons r l ih => cases r <;> simp [List.filter_cons, MosaicRequest.isChunk, isBr] at ih ⊢ <;> omega
  rw [h1, h3, h2, filter_card, filter_card]
  set A := Idx (rq c) fun r => r.isChunk || isBr r
  set B := Idx (rq c) markedRing
  let f : ℕ → Option (Σ _ : S12.Address, ℕ) := fun i => ((rq c)[i]?).bind fun r =>
    if r.isJump = true then some ⟨r.address, (pc c x P m i r).first⟩ else none
  have key : ∀ i ∈ A \ B, ∃ r, (rq c)[i]? = some r ∧ (r.isChunk = true ∨ isBr r = true) ∧ markedRing r = false := by
    intro i hi
    obtain ⟨hA, hB⟩ := Finset.mem_sdiff.1 hi
    obtain ⟨r, h4, h5⟩ := mem_Idx.1 hA
    refine ⟨r, h4, by simpa using h5, ?_⟩
    by_contra h
    exact hB (mem_Idx.2 ⟨r, h4, by simpa using h⟩)
  have h4 : (A \ B).card ≤ (Finset.insertNone ((Pl c x P m).filter (Jmp c x P m))).card := by
    refine Finset.card_le_card_of_injOn f ?_ ?_
    · intro i hi
      obtain ⟨r, h4, -, -⟩ := key i hi
      simp only [f, h4, Option.bind_some]
      split_ifs with h5
      · exact Finset.some_mem_insertNone.2 (jump_place G h4 h5)
      · exact Finset.none_mem_insertNone
    · intro i hi j hj hij
      obtain ⟨r, h4, h5, h6⟩ := key i hi
      obtain ⟨r', h4', h5', h6'⟩ := key j hj
      simp only [f, h4, h4', Option.bind_some] at hij
      by_contra hne
      have hsep : (pc c x P m i r).Separate (pc c x P m j r') := G.adm.separate _ _ _ _ h4 h4' hne
      have hcase : ∀ {q}, (q.isChunk = true ∨ isBr q = true) → q.isJump = false → ∃ t u, q = .central t u := by
        intro q h h'
        cases q <;> simp [MosaicRequest.isChunk, isBr, MosaicRequest.isJump] at h h' ⊢
      by_cases hJ : r.isJump = true
      · rw [ite_eq_left hJ] at hij
        by_cases hJ' : r'.isJump = true
        · rw [ite_eq_left hJ', Option.some.injEq, Sigma.mk.injEq] at hij
          obtain ⟨ha, hf⟩ := hij
          have hf := eq_of_heq hf
          rcases h5 with h5 | h5 <;> rcases h5' with h5' | h5'
          · obtain ⟨s1, s2⟩ := slice_end G h4 h5 h6
            obtain ⟨s3, s4⟩ := slice_end G h4' h5' h6'
            obtain ⟨e, sd, runs, -, g2, g3, g4, -⟩ := chunk_face G.real.1 h4 h5 hJ
            obtain ⟨e', sd', runs', -, g2', g3', g4', -⟩ := chunk_face G.real.1 h4' h5' hJ'
            rw [ha, hf, g3'] at g3
            have he := Option.some.inj g3
            rw [← he, g2'] at g2
            cases g2
            obtain ⟨-, -, -, l1, -⟩ := G.jump_data h4 hJ
            obtain ⟨-, -, -, l2, -⟩ := G.jump_data h4' hJ'
            have := jumps_apart (by rw [pc_request]; exact hJ) (by rw [pc_request]; exact hJ') hsep
              (by rw [pc_request, pc_request]; exact ha) hf l1 l2
            rw [g4] at s2; rw [g4'] at s4
            omega
          · obtain ⟨e, sd, runs, -, g2, g3, -⟩ := chunk_face G.real.1 h4 h5 hJ
            cases r' <;> simp [isBr] at h5'
            obtain ⟨e', s', j', -, g4, -, g5⟩ := P865.bridge_kind (G.adm.valid _ _ h4')
            rw [ha, hf] at g3
            have he := Option.some.inj (g3.symm.trans g5)
            rw [he, g4] at g2; cases g2
          · obtain ⟨e, sd, runs, -, g2, g3, -⟩ := chunk_face G.real.1 h4' h5' hJ'
            cases r <;> simp [isBr] at h5
            obtain ⟨e', s', j', -, g4, -, g5⟩ := P865.bridge_kind (G.adm.valid _ _ h4)
            rw [← ha, ← hf] at g3
            have he := Option.some.inj (g3.symm.trans g5)
            rw [he, g4] at g2; cases g2
          · cases r <;> simp [isBr] at h5
            cases r' <;> simp [isBr] at h5'
            exact hne (bridge_once G h4 h4' ha hf)
        · rw [ite_eq_right hJ'] at hij; cases hij
      · rw [ite_eq_right hJ] at hij
        by_cases hJ' : r'.isJump = true
        · rw [ite_eq_left hJ'] at hij; cases hij
        · obtain ⟨t, u, rfl⟩ := hcase h5 (by simpa using hJ)
          obtain ⟨t', u', rfl⟩ := hcase h5' (by simpa using hJ')
          obtain ⟨s1, s2⟩ := slice_end G h4 rfl h6
          obtain ⟨s3, s4⟩ := slice_end G h4' rfl h6'
          rw [ring_central ⟨_, _, pc_request _ _⟩] at s2 s4
          have := centrals_apart ⟨_, _, pc_request _ _⟩ ⟨_, _, pc_request _ _⟩ hsep
          omega
  rw [Finset.card_insertNone] at h4
  have h5 := Finset.card_le_card_sdiff_add_card (s := A) (t := B)
  change (A \ B).card ≤ nJ c x P m + 1 at h4
  omega

/-- Number of first coordinates. -/
theorem firsts_eq (c : FiniteChartCode) : c.firsts =
    2 * c.key.schema.sweeps + c.key.schema.chunks + ((rq c).filter isBr).length + c.key.marks.length := by
  have h1 : c.firsts = (((rq c).zipIdx.flatMap fun (a,i) => requestCoordinates (rq c) i a).filter
      (fun a => match a with | .freshMark _ _ => false | _ => true)).length + c.key.marks.length := by
    simp only [FiniteChartCode.firsts, SlotChartKey.schema, List.length_append, List.length_map]; rfl
  have h2 : ∀ (l q : List MosaicRequest) (n : ℕ), (((l.zipIdx n).flatMap fun (a,i) => requestCoordinates q i a).filter
      (fun a => match a with | .freshMark _ _ => false | _ => true)).length =
      2 * (l.filter MosaicRequest.isSweep).length + (l.filter MosaicRequest.isChunk).length + (l.filter isBr).length := by
    intro l q
    induction l with
    | nil => intro n; rfl
    | cons r l ih =>
      intro n
      have := ih (n+1)
      rw [List.zipIdx_cons, List.flatMap_cons, List.filter_append, List.length_append, this]
      cases r <;> simp [requestCoordinates, List.filter_cons, MosaicRequest.isSweep, MosaicRequest.isChunk, isBr] <;> omega
  rw [h1, h2]; rfl

end CriticalFK.P1598
