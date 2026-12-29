import CriticalFK.P1752Spots

/-! P1752: a chart reads the neutral marks only through the spots. If the seeds move inside of the box of
the spots, the same map has the same pieces, the same code and the same key. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1752
open I01

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {r : List ℕ} {u u' : Seeds}

/-- The seeds u' respect the spots of the chart at (u,r). -/
def Respects (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (r : List ℕ) (u u' : Seeds) : Prop :=
  ∀ (i : ℕ) (a : MosaicRequest) (b : Bool) (lo hi : ℚ) (k : ℕ), (reqs c)[i]? = some a →
    timeAt a b = some (.mark lo hi k) →
    (MosaicTime.mark lo hi k).Interior (u',r) ∧
    (spotAt (pieceOf c x P (u,r) i a) b).1 =
      ⌊spotLen P (spotAt (pieceOf c x P (u,r) i a) b) * mosaicTime (u',r) (.mark lo hi k)⌋₊ ∧
    ∀ l, (spotAt (pieceOf c x P (u,r) i a) b).2 = some l → mosaicTime (u',r) (.mark lo hi k) ≤ 1

theorem step_same {q : MosaicRequests} {a : S12.Address} {t : MosaicTime}
    (h : ∀ lo hi k, t = .mark lo hi k → ⌊F05.peelingTime P * mosaicTime (u',r) t⌋₊ =
      ⌊F05.peelingTime P * mosaicTime (u,r) t⌋₊) :
    requestStep x P q (u',r) a t = requestStep x P q (u,r) a t := by
  cases t with
  | mark lo hi k => exact h lo hi k rfl
  | _ => rfl

theorem cut_same {L : ℕ} {t : MosaicTime}
    (h : ∀ lo hi k, t = .mark lo hi k → ⌊(L:ℝ) * mosaicTime (u',r) t⌋₊ = ⌊(L:ℝ) * mosaicTime (u,r) t⌋₊) :
    ⌊(L:ℝ) * mosaicTime (u',r) t⌋₊ = ⌊(L:ℝ) * mosaicTime (u,r) t⌋₊ := by
  cases t with
  | mark lo hi k => exact h lo hi k rfl
  | _ => rfl

/-- The two cuts of a slice, at both seeds. -/
theorem chunk_cuts (hx : c.Realized x P (u,r)) (hu : Respects c x P r u u') {i : ℕ} {a : S12.Address}
    {ε : ℚ} {t v : MosaicTime} (ha : (reqs c)[i]? = some (.chunk a ε t v)) :
    ∃ n e, ∃ runs : List ℕ, ∃ side, mosaicJump x a P ε true (r[i]?.getD 0) = some (n, e) ∧ e.step = .face side runs ∧
      ⌊(runs.length:ℝ) * mosaicTime (u',r) t⌋₊ = ⌊(runs.length:ℝ) * mosaicTime (u,r) t⌋₊ ∧
      ⌊(runs.length:ℝ) * mosaicTime (u',r) v⌋₊ = ⌊(runs.length:ℝ) * mosaicTime (u,r) v⌋₊ ∧
      ⌊(runs.length:ℝ) * mosaicTime (u,r) t⌋₊ = (pieceOf c x P (u,r) i (.chunk a ε t v)).outerStart ∧
      ⌊(runs.length:ℝ) * mosaicTime (u,r) v⌋₊ = (pieceOf c x P (u,r) i (.chunk a ε t v)).outerStop := by
  obtain ⟨n, e, side, runs, hj, hs, hl, -, hst, hsp, -⟩ := chunk_jump hx ha
  refine ⟨n, e, runs, side, hj, hs, ?_, ?_, hst.symm, hsp.symm⟩
  · refine cut_same fun lo hi k e => ?_
    subst e
    have := (hu i _ false lo hi k ha rfl).2.1
    rw [spotAt_chunk, hl] at this
    exact this.symm.trans hst
  · refine cut_same fun lo hi k e => ?_
    subst e
    have := (hu i _ true lo hi k ha rfl).2.1
    rw [spotAt_chunk, hl] at this
    exact this.symm.trans hsp

theorem piece_same (hx : c.Realized x P (u,r)) (hu : Respects c x P r u u') {i : ℕ} {a : MosaicRequest}
    (ha : (reqs c)[i]? = some a) : pieceOf c x P (u',r) i a = pieceOf c x P (u,r) i a := by
  cases a with
  | fresh | bridge | face => rfl
  | sweep a t v =>
    have h1 : requestStep x P (reqs c) (u',r) a t = requestStep x P (reqs c) (u,r) a t :=
      step_same fun lo hi k e => by
        subst e; exact (hu i _ false lo hi k ha rfl).2.1.symm
    have h2 : requestStep x P (reqs c) (u',r) a v = requestStep x P (reqs c) (u,r) a v :=
      step_same fun lo hi k e => by
        subst e; exact (hu i _ true lo hi k ha rfl).2.1.symm
    simp only [readMosaicPiece, MosaicRequest.address, h1, h2]
  | terminal a t =>
    have h1 : requestStep x P (reqs c) (u',r) a t = requestStep x P (reqs c) (u,r) a t :=
      step_same fun lo hi k e => by
        subst e; exact (hu i _ false lo hi k ha rfl).2.1.symm
    simp only [readMosaicPiece, MosaicRequest.address, h1]
  | central t v =>
    have h1 := cut_same (r := r) (u := u) (u' := u') (L := palmBlue x) (t := t) fun lo hi k e => by
        subst e; exact (hu i _ false lo hi k ha rfl).2.1.symm
    have h2 := cut_same (r := r) (u := u) (u' := u') (L := palmBlue x) (t := v) fun lo hi k e => by
        subst e; exact (hu i _ true lo hi k ha rfl).2.1.symm
    simp only [readMosaicPiece, h1, h2]
  | chunk a ε t v =>
    obtain ⟨n, e, runs, side, hj, hs, h1, h2, -⟩ := chunk_cuts hx hu ha
    simp only [pieceOf, readMosaicPiece, MosaicRequest.address] at hj ⊢
    simp only [hj, hs, h1, h2]

theorem pieces_same (hx : c.Realized x P (u,r)) (hu : Respects c x P r u u') :
    finiteMosaicPieces x P c.key.requests (u',r) = finiteMosaicPieces x P c.key.requests (u,r) := by
  refine List.map_congr_left fun z hz => ?_
  exact piece_same hx hu (List.mk_mem_zipIdx_iff_getElem?.1 hz)

/-- Interior marks stay interior. -/
theorem interior_same {t : MosaicTime} (h : ∀ lo hi k, t = .mark lo hi k → t.Interior (u',r)) :
    t.Interior (u',r) := by
  cases t with
  | mark lo hi k => exact h lo hi k rfl
  | _ => trivial

/-- Every piece stays valid and keeps an interior instruction. -/
theorem valid_same (hx : c.Realized x P (u,r)) (hu : Respects c x P r u u') {i : ℕ} {a : MosaicRequest}
    (ha : (reqs c)[i]? = some a) : (pieceOf c x P (u,r) i a).Valid P (reqs c) (u',r) ∧
      ((pieceOf c x P (u,r) i a).instruction P (u',r) i).Interior := by
  obtain ⟨hv, -⟩ := piece_valid hx ha
  have hI : ((pieceOf c x P (u,r) i a).instruction P (u,r) i).Interior := by
    refine hx.1.2.2.2.2.1 _ (List.mem_map.2 ⟨(_, i), List.mk_mem_zipIdx_iff_getElem?.2
      (P1302.piece_at (x := x) (P := P) (m := (u,r)) ha), rfl⟩)
  obtain ⟨h0, hb, haf, hv⟩ := hv
  unfold MosaicPiece.Valid
  unfold MosaicPiece.instruction at hI ⊢
  rw [P562.readMosaicPiece_request] at hv hI ⊢
  have low : ∀ t : MosaicTime, t.Interior (u',r) → 0 ≤ mosaicTime (u',r) t := by
    intro t ht
    cases t with
    | mark lo hi k => exact ht.1.trans ht.2.2.1.le
    | stop => exact zero_le_one
    | _ => exact le_rfl
  have ring : ∀ (L : ℕ) (t v : MosaicTime), t.Interior (u',r) → v.Interior (u',r) →
      (∀ lo hi k, v = .mark lo hi k → mosaicTime (u',r) v ≤ 1) → v.isJumpCut = false →
      ⌊(L:ℝ) * mosaicTime (u',r) t⌋₊ < ⌊(L:ℝ) * mosaicTime (u',r) v⌋₊ →
      0 ≤ mosaicTime (u',r) t ∧ mosaicTime (u',r) v ≤ 1 ∧ mosaicTime (u',r) t < mosaicTime (u',r) v := by
    intro L t v ht hv h1 h2 h3
    refine ⟨low t ht, ?_, ?_⟩
    · cases v with
      | mark lo hi k => exact h1 lo hi k rfl
      | stop => exact le_rfl
      | start => exact zero_le_one
      | _ => simp [MosaicTime.isJumpCut] at h2
    · by_contra h
      exact absurd (Nat.floor_le_floor (mul_le_mul_of_nonneg_left (not_lt.1 h) (Nat.cast_nonneg L)))
        (not_le.2 h3)
  refine ⟨⟨h0, hb, haf, ?_⟩, ?_⟩
  · cases a with
    | fresh | bridge | face => exact hv
    | sweep a t v =>
      exact ⟨⟨interior_same fun lo hi k e => e ▸ (hu i _ false lo hi k ha (by rw [e]; rfl)).1, hv.1.2⟩,
        ⟨interior_same fun lo hi k e => e ▸ (hu i _ true lo hi k ha (by rw [e]; rfl)).1, hv.2.1.2⟩, hv.2.2⟩
    | terminal a t =>
      exact ⟨⟨interior_same fun lo hi k e => e ▸ (hu i _ false lo hi k ha (by rw [e]; rfl)).1, hv.1.2⟩, hv.2⟩
    | central t v =>
      have g1 := interior_same (r := r) (u' := u') (t := t) fun lo hi k e =>
        e ▸ (hu i _ false lo hi k ha (by rw [e]; rfl)).1
      have g2 := interior_same (r := r) (u' := u') (t := v) fun lo hi k e =>
        e ▸ (hu i _ true lo hi k ha (by rw [e]; rfl)).1
      obtain ⟨-, -, h3, h4, -, -, h5, h6⟩ := hv
      obtain ⟨k1, k2, -⟩ := ring (palmBlue x) t v g1 g2
        (fun lo hi k e => e ▸ (hu i _ true lo hi k ha (by rw [e]; rfl)).2.2 _ rfl) h4
        (by have := piece_same hx hu ha
            rw [show ⌊(palmBlue x:ℝ) * mosaicTime (u',r) t⌋₊ = (pieceOf c x P (u',r) i (.central t v)).outerStart from rfl,
              show ⌊(palmBlue x:ℝ) * mosaicTime (u',r) v⌋₊ = (pieceOf c x P (u',r) i (.central t v)).outerStop from rfl,
              this]
            exact h5)
      exact ⟨g1, g2, h3, h4, k1, k2, h5, h6⟩
    | chunk a ε t v =>
      have g1 := interior_same (r := r) (u' := u') (t := t) fun lo hi k e =>
        e ▸ (hu i _ false lo hi k ha (by rw [e]; rfl)).1
      have g2 := interior_same (r := r) (u' := u') (t := v) fun lo hi k e =>
        e ▸ (hu i _ true lo hi k ha (by rw [e]; rfl)).1
      obtain ⟨h1, -, -, h3, h4, -, -, h5, h6, h7⟩ := hv
      obtain ⟨n, e, runs, side, -, -, e1, e2, e3, e4⟩ := chunk_cuts hx hu ha
      obtain ⟨k1, k2, -⟩ := ring runs.length t v g1 g2
        (fun lo hi k e => e ▸ (hu i _ true lo hi k ha (by rw [e]; rfl)).2.2 _ (by rw [spotAt_chunk])) h4
        (by rw [e1, e2, e3, e4]; exact h5)
      exact ⟨h1, g1, g2, h3, h4, k1, k2, h5, h6, h7⟩
  · cases a with
    | fresh | bridge | face | sweep | terminal => exact hI
    | central t v =>
      have g1 := interior_same (r := r) (u' := u') (t := t) fun lo hi k e =>
        e ▸ (hu i _ false lo hi k ha (by rw [e]; rfl)).1
      have g2 := interior_same (r := r) (u' := u') (t := v) fun lo hi k e =>
        e ▸ (hu i _ true lo hi k ha (by rw [e]; rfl)).1
      obtain ⟨-, -, h3, h4, -, -, h5, h6⟩ := hv
      obtain ⟨k1, k2, k3⟩ := ring (palmBlue x) t v g1 g2
        (fun lo hi k e => e ▸ (hu i _ true lo hi k ha (by rw [e]; rfl)).2.2 _ rfl) h4
        (by have := piece_same hx hu ha
            rw [show ⌊(palmBlue x:ℝ) * mosaicTime (u',r) t⌋₊ = (pieceOf c x P (u',r) i (.central t v)).outerStart from rfl,
              show ⌊(palmBlue x:ℝ) * mosaicTime (u',r) v⌋₊ = (pieceOf c x P (u',r) i (.central t v)).outerStop from rfl,
              this]
            exact h5)
      exact ⟨k1, k3, k2⟩
    | chunk a ε t v =>
      have g1 := interior_same (r := r) (u' := u') (t := t) fun lo hi k e =>
        e ▸ (hu i _ false lo hi k ha (by rw [e]; rfl)).1
      have g2 := interior_same (r := r) (u' := u') (t := v) fun lo hi k e =>
        e ▸ (hu i _ true lo hi k ha (by rw [e]; rfl)).1
      obtain ⟨h1, -, -, h3, h4, -, -, h5, h6, h7⟩ := hv
      obtain ⟨n, e, runs, side, -, -, e1, e2, e3, e4⟩ := chunk_cuts hx hu ha
      obtain ⟨k1, k2, k3⟩ := ring runs.length t v g1 g2
        (fun lo hi k e => e ▸ (hu i _ true lo hi k ha (by rw [e]; rfl)).2.2 _ (by rw [spotAt_chunk])) h4
        (by rw [e1, e2, e3, e4]; exact h5)
      exact ⟨k1, k3, k2⟩

/-- THE CHART MOVES WITH ITS MARKS. -/
theorem realized_same (hx : c.Realized x P (u,r)) (hu : Respects c x P r u u') : c.Realized x P (u',r) := by
  have hp := pieces_same hx hu
  have hsch : (finiteMosaic x P c.key.requests (u',r)).predecessor =
      (finiteMosaic x P c.key.requests (u,r)).predecessor := by simp only [finiteMosaic, hp]
  have hlen : (finiteMosaic x P c.key.requests (u',r)).schedule.length =
      (finiteMosaic x P c.key.requests (u,r)).schedule.length := by simp [finiteMosaic, hp]
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, hc⟩ := hx
  have hx : c.Realized x P (u,r) := ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩, hc⟩
  refine ⟨⟨h1, ?_, by rw [hp]; exact h3, by rw [hp]; exact h4, ?_, ?_, ?_, h8, ?_, h10⟩, ?_⟩
  · rw [hp]
    intro p hz
    simp only [finiteMosaicPieces, List.mem_map] at hz
    obtain ⟨⟨a,i⟩, hq, rfl⟩ := hz
    exact (valid_same hx hu (List.mk_mem_zipIdx_iff_getElem?.1 hq)).1
  · intro op hop
    simp only [finiteMosaic, hp, List.mem_map] at hop
    obtain ⟨⟨p,i⟩, hq, rfl⟩ := hop
    have hi := List.mk_mem_zipIdx_iff_getElem?.1 hq
    obtain ⟨a, ha⟩ : ∃ a, (reqs c)[i]? = some a := by
      have : i < (finiteMosaicPieces x P c.key.requests (u,r)).length := (List.getElem?_eq_some_iff.1 hi).1
      simp only [finiteMosaicPieces, List.length_map, List.length_zipIdx] at this
      exact ⟨_, List.getElem?_eq_getElem this⟩
    rw [P1302.piece_at ha, Option.some.injEq] at hi
    subst hi
    exact (valid_same hx hu ha).2
  · intro i j h
    rw [hsch] at h; rw [hlen]; exact h6 i j h
  · have key : ∀ i (hi : i < (finiteMosaic x P c.key.requests (u',r)).schedule.length),
        ((finiteMosaic x P c.key.requests (u',r)).schedule[i]).isTerminal =
          ((finiteMosaic x P c.key.requests (u,r)).schedule[i]'(hlen ▸ hi)).isTerminal ∧
        ((finiteMosaic x P c.key.requests (u',r)).schedule[i]).polygon =
          ((finiteMosaic x P c.key.requests (u,r)).schedule[i]'(hlen ▸ hi)).polygon := by
      intro i hi
      simp only [finiteMosaic, hp, List.getElem_map, List.getElem_zipIdx]
      generalize (finiteMosaicPieces x P c.key.requests (u,r))[i]'_ = p
      unfold MosaicPiece.instruction
      cases p.request <;> exact ⟨rfl, rfl⟩
    intro i j hi hj hij h
    rw [(key i hi).1] at h
    rw [(key i hi).2, (key j hj).2]
    exact h7 i j _ _ hij h
  · unfold PiecesDisjoint at h9 ⊢
    rw [hp]; exact h9
  · have : ∀ q, chartInterface x P c.key.requests (u',r) q = chartInterface x P c.key.requests (u,r) q := by
      intro q; simp only [chartInterface, hp]
    refine Eq.trans ?_ hc
    simp only [finiteChartCode, transportRows, this]

/-- The raw stage of one block as a function of its three readers. -/
def rawOf (c : FiniteChartCode) (b : Fin c.blocks) (W : ℕ → List (S08.RawMove × StepDecoration))
    (N : ℕ → List ℕ) (l : List (MosaicPiece x)) :
    ReferenceRaw (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length :=
  (⟨fun i => (W (compiledLayout c b).sweeps[i]).length, fun i k => (W (compiledLayout c b).sweeps[i])[k]⟩,
    ⟨fun i => ((pieceWithChunk l (compiledLayout c b).chunks[i].val).map (·.outerCount)).getD 0,
      fun i => N (compiledLayout c b).chunks[i].val⟩)

/-- The key, the balance and the maps move with the marks. -/
theorem key_same (hx : c.Realized x P (u,r)) (hu : Respects c x P r u u') :
    rawChartKey c x P (u',r) = rawChartKey c x P (u,r) ∧
      (P1300.Balanced c P x (u,r) → P1300.Balanced c P x (u',r)) := by
  have hp := pieces_same hx hu
  have h1 : chartCoordinates c.key x P (u',r) = chartCoordinates c.key x P (u,r) := by
    have e : ∀ a, mosaicFirstValue x P c.key.requests (u',r) a = mosaicFirstValue x P c.key.requests (u,r) a := by
      intro a; simp only [mosaicFirstValue, hp]
    simp only [chartCoordinates, mosaicCoordinates, mosaicInner, mosaicOuter, hp, e]
  have h2 : ∀ i, actualSweep x P c.key.requests (u',r) i = actualSweep x P c.key.requests (u,r) i := by
    intro i; simp only [actualSweep, hp]
  have h3 : ∀ i, actualChunkRuns x P c.key.requests (u',r) i = actualChunkRuns x P c.key.requests (u,r) i := by
    intro i; simp only [actualChunkRuns, hp]
  refine ⟨?_, fun h => ?_⟩
  · have h4 : ∀ b, actualBlockAtom c b x P (u',r) = actualBlockAtom c b x P (u,r) := by
      intro b
      have e : actualReferenceRaw c b x P (u',r) = actualReferenceRaw c b x P (u,r) := by
        have g : ∀ v : Seeds, actualReferenceRaw c b x P (v,r) = rawOf c b (actualSweep x P c.key.requests (v,r))
          (actualChunkRuns x P c.key.requests (v,r)) (finiteMosaicPieces x P c.key.requests (v,r)) := fun _ => rfl
        rw [g, g, funext h2, funext h3, hp]
      simp only [actualBlockAtom, e, h1, hp]
    simp only [rawChartKey, h1, h2, h4]
  · unfold P1300.Balanced P1300.SidesBalanced at h ⊢
    rw [hp]; exact h

end CriticalFK.P1752
