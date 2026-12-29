import CriticalFK.I01DefsRetention

/-! P873: a block of requests reads the same pieces when it is moved to other places of
a longer schedule and to other mark keys. `σ` moves request numbers, `κ` mark keys. -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P873
open I01

def renTime (σ κ : ℕ → ℕ) : MosaicTime → MosaicTime
  | .mark lo hi k => .mark lo hi (κ k)
  | .start => .start
  | .stop => .stop
  | .beforeJump i => .beforeJump (σ i)
  | .afterJump i => .afterJump (σ i)

def renReq (σ κ : ℕ → ℕ) : MosaicRequest → MosaicRequest
  | .fresh a => .fresh a
  | .sweep a t u => .sweep a (renTime σ κ t) (renTime σ κ u)
  | .bridge a ε => .bridge a ε
  | .face a ε => .face a ε
  | .chunk a ε t u => .chunk a ε (renTime σ κ t) (renTime σ κ u)
  | .central t u => .central (renTime σ κ t) (renTime σ κ u)
  | .terminal a t => .terminal a (renTime σ κ t)

/-- The keys which a block reads. -/
def pull (κ : ℕ → ℕ) (u : Seeds) : Seeds := fun s => u (s.1, s.2.1, κ s.2.2)

/-- `Q`, `L` contain the block `q`, `l` at the places `σ`; other numbers point nowhere. -/
def Sits (σ κ : ℕ → ℕ) (q : MosaicRequests) (l : List ℕ) (Q : MosaicRequests) (L : List ℕ) : Prop :=
  ∀ i, Q[σ i]? = (q[i]?).map (renReq σ κ) ∧ L[σ i]? = l[i]?

@[simp] theorem renReq_address (σ κ r) : (renReq σ κ r).address = r.address := by cases r <;> rfl
@[simp] theorem renReq_isJump (σ κ r) : (renReq σ κ r).isJump = r.isJump := by cases r <;> rfl
@[simp] theorem renTime_isJumpCut (σ κ t) : (renTime σ κ t).isJumpCut = t.isJumpCut := by
  cases t <;> rfl

section
variable {σ κ : ℕ → ℕ} {q Q : MosaicRequests} {l L : List ℕ} (u : Seeds)

@[simp] theorem mosaicTime_ren (t : MosaicTime) :
    mosaicTime (u, L) (renTime σ κ t) = mosaicTime (pull κ u, l) t := by cases t <;> rfl

@[simp] theorem interior_ren (t : MosaicTime) :
    (renTime σ κ t).Interior (u, L) ↔ t.Interior (pull κ u, l) := by cases t <;> exact Iff.rfl

variable (h : Sits σ κ q l Q L) (x : PalmSample) (P : ℝ)
include h

theorem designatedStep_ren (a : S12.Address) (i : ℕ) :
    designatedStep x P Q (u, L) a (σ i) = designatedStep x P q (pull κ u, l) a i := by
  unfold designatedStep
  simp only [(h i).1, (h i).2]
  rcases q[i]? with - | r
  · rfl
  · cases r <;> rfl

theorem requestStep_ren (a : S12.Address) (t : MosaicTime) :
    requestStep x P Q (u, L) a (renTime σ κ t) = requestStep x P q (pull κ u, l) a t := by
  cases t with
  | mark => rfl
  | start => rfl
  | stop => rfl
  | beforeJump i => simp only [renTime, requestStep, designatedStep_ren u h]
  | afterJump i => simp only [renTime, requestStep, designatedStep_ren u h]

theorem validTime_ren (a : S12.Address) (t : MosaicTime) :
    ValidTime x P Q (u, L) a (renTime σ κ t) ↔ ValidTime x P q (pull κ u, l) a t := by
  unfold ValidTime
  rw [interior_ren (l := l)]
  refine and_congr Iff.rfl (and_congr ?_ ?_)
  · cases t <;> simp [renTime]
  · cases t <;> simp [renTime, designatedStep_ren u h]

/-- The same raw piece; only the name of its request is changed. -/
theorem read_ren (i : ℕ) (r : MosaicRequest) :
    readMosaicPiece x P Q (u, L) (σ i) (renReq σ κ r) =
      { readMosaicPiece x P q (pull κ u, l) i r with request := renReq σ κ r } := by
  cases r with
  | fresh a => rfl
  | sweep a t s =>
    simp only [readMosaicPiece, renReq, MosaicRequest.address, requestStep_ren u h]
  | bridge a ε =>
    simp only [readMosaicPiece, renReq, MosaicRequest.address, (h i).2]
    split <;> rfl
  | face a ε =>
    simp only [readMosaicPiece, renReq, MosaicRequest.address, (h i).2]
    split <;> rfl
  | chunk a ε t s =>
    simp only [readMosaicPiece, renReq, MosaicRequest.address, (h i).2, mosaicTime_ren (l := l)]
    split <;> rfl
  | central t s =>
    simp only [readMosaicPiece, renReq, MosaicRequest.address, mosaicTime_ren (l := l)]
  | terminal a t =>
    simp only [readMosaicPiece, renReq, MosaicRequest.address, requestStep_ren u h]
end

theorem read_request (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (i : ℕ)
    (r : MosaicRequest) : (readMosaicPiece x P q m i r).request = r := by
  cases r <;> simp only [readMosaicPiece] <;> split <;> rfl

section
variable {x : PalmSample} {σ κ : ℕ → ℕ}

/-- Rename the request of a piece. -/
def renPiece (σ κ : ℕ → ℕ) (p : MosaicPiece x) : MosaicPiece x :=
  { p with request := renReq σ κ p.request }

theorem cell_ren (p : MosaicPiece x) : (renPiece σ κ p).cell = p.cell := by
  obtain ⟨r, a, b, c, d, e, f, g⟩ := p
  cases r <;> rfl

theorem star_ren (p : MosaicPiece x) : (renPiece σ κ p).star = p.star := by
  unfold MosaicPiece.star
  rw [cell_ren]

theorem ownedDarts_ren (p : MosaicPiece x) : (renPiece σ κ p).ownedDarts = p.ownedDarts := by
  obtain ⟨r, a, b, c, d, e, f, g⟩ := p
  cases r <;> rfl

theorem area_ren (P : ℝ) (p : MosaicPiece x) : (renPiece σ κ p).area P = p.area P := by
  unfold MosaicPiece.area
  simp only [cell_ren]

theorem separate_symm {p q : MosaicPiece x} (h : p.Separate q) : q.Separate p := by
  obtain ⟨r, a, b, c, d, e, f, g⟩ := p
  obtain ⟨r', a', b', c', d', e', f', g'⟩ := q
  cases r <;> cases r' <;>
    simp only [MosaicPiece.Separate, MosaicRequest.address, MosaicRequest.isJump] at h ⊢ <;>
    first
      | trivial
      | exact fun hh => h hh.symm
      | exact h.symm
      | (intro hh; have := h hh.symm; tauto)

theorem separate_ren {σ' κ' : ℕ → ℕ} (p q : MosaicPiece x) :
    (renPiece σ κ p).Separate (renPiece σ' κ' q) ↔ p.Separate q := by
  obtain ⟨r, a, b, c, d, e, f, g⟩ := p
  obtain ⟨r', a', b', c', d', e', f', g'⟩ := q
  cases r <;> cases r' <;> exact Iff.rfl

/-- Pieces of different callers never compete. -/
theorem separate_of_address {p q : MosaicPiece x} (h : p.request.address ≠ q.request.address) :
    p.Separate q := by
  obtain ⟨r, a, b, c, d, e, f, g⟩ := p
  obtain ⟨r', a', b', c', d', e', f', g'⟩ := q
  cases r <;> cases r' <;>
    simp only [MosaicPiece.Separate, MosaicRequest.address, MosaicRequest.isJump, ne_eq] at h ⊢ <;>
    first
      | trivial
      | exact h
      | (intro hh; exact absurd hh h)
      | (intro hh; exact absurd hh.symm h)

/-- The central ring and a caller never compete. -/
theorem separate_central {p q : MosaicPiece x} (h : ∃ t u, p.request = .central t u)
    (hq : ∀ t u, q.request ≠ .central t u) : p.Separate q := by
  obtain ⟨t, u, h⟩ := h
  obtain ⟨r', a', b', c', d', e', f', g'⟩ := q
  cases r' <;> simp_all [MosaicPiece.Separate]

theorem valid_ren {q Q : MosaicRequests} {l L : List ℕ} (u : Seeds) (h : Sits σ κ q l Q L) (P : ℝ)
    (p : MosaicPiece x) (hp : p.Valid P q (pull κ u, l)) :
    (renPiece σ κ p).Valid P Q (u, L) := by
  obtain ⟨r, a, b, c, d, e, f, g⟩ := p
  cases r
  case fresh n =>
    simp only [MosaicPiece.Valid, renPiece, renReq] at hp ⊢
    obtain ⟨h1, h2, h3, y, h4, h5, h6, h7, r, hr, h8, h9, h10, h11⟩ := hp
    refine ⟨h1, h2, h3, y, h4, h5, h6, h7, renReq σ κ r, ?_, by simpa using h8, ?_, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hr
      exact List.mem_of_getElem? (((h i).1).trans (by rw [hi]; rfl))
    · cases r <;> simp_all [renReq]
    · intro h
      cases r <;> simp only [renReq, reduceCtorEq, MosaicRequest.terminal.injEq] at h
      case terminal m t =>
        cases t <;> simp only [renTime, reduceCtorEq, and_false] at h
        exact h10 (by rw [h.1])
    · intro t u h
      cases r <;> simp only [renReq, reduceCtorEq] at h
      exact h11 _ _ rfl
  case terminal n t =>
    simp only [MosaicPiece.Valid, renPiece, renReq, validTime_ren u h] at hp ⊢
    refine ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, fun ht => hp.2.2.2.2 ?_⟩
    rintro rfl
    exact ht rfl
  all_goals
    simpa only [MosaicPiece.Valid, renPiece, renReq, validTime_ren u h, interior_ren (l := l),
      mosaicTime_ren (l := l), renTime_isJumpCut] using hp
end

end CriticalFK.P873
