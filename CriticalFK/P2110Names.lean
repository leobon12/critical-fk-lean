import CriticalFK.P2066
import CriticalFK.P2067Tree
import CriticalFK.P2069Defs

/-! P2110, part 2: callers and jumps of a list of requests which need not be a chart. If a mosaic address has a caller for infinitely many sizes, it names an address of the tree and has a caller from some size on
(`names_often`); if a jump request with a positive cutoff finds a step for infinitely many sizes, it designates a child (`jump_often`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2110
open S08 I01 P1153 P1374
open P594 (perimOf)
open P2036 (nd)
open P1995 (Picks TreeName jumpOf)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

/-- The child of a caller, computed. -/
theorem descend_make {X : PalmSample} {a : S12.Address} {d} (hd : finiteCaller X a = some d) {s : ℕ} {f κ r} (hs : Encodable.decode (α := Bool × ℚ × ℕ) s = some (f, κ, r)) (hκ : 0 < κ) {i : ℕ} {e}
    (hi : (jumpIndices X a (palmBlue X) κ f)[r]? = some i) (he : (requestTrace X a)[i]? = some e) : descendMosaicCaller X d [s] = some (detachedCaller X.2.1 d e) := by
  have ht : requestTrace X a = callerTrace X.2.1 d := by simp [requestTrace, hd]
  unfold jumpIndices at hi
  rw [ht] at hi he
  simp only [descendMosaicCaller, Bind.bind]
  rw [hs]
  simp only [Option.bind_some, not_le.2 hκ, ite_false]
  refine Option.bind_eq_some_iff.2 ⟨i, hi, ?_⟩
  exact Option.bind_eq_some_iff.2 ⟨e, he, rfl⟩

/-- One step down, `P2066.name_step` for infinitely many sizes. -/
theorem name_step (S : P1860.Fit x ω) {n : S12.Address} {s : ℕ} {a : S12.Address} (hf : P873.Follows x.primary ω n a) (hn : TreeName (surfaceInput x ω) n a)
    (h : ∃ᶠ j in atTop, ∃ c, mosaicCaller (x.primary.finite j ω) (P873.child n s) = some c) :
    ∃ a', P873.Follows x.primary ω (P873.child n s) a' ∧ TreeName (surfaceInput x ω) (P873.child n s) a' := by
  have F := P2066.facts_of S
  have g := S.sam.fine.base
  have hv : (x.primary.limit ω).tree a = .inr (nd (surfaceInput x ω) a) := F.tree.node a
  have h' : ∃ᶠ j in atTop, ∃ d c, finiteCaller (x.primary.finite j ω) a = some d ∧ descendMosaicCaller (x.primary.finite j ω) d [s] = some c := by
    refine (h.and_eventually hf).mono ?_
    rintro j ⟨⟨c, hc⟩, hj⟩
    rw [P873.mosaicCaller_child, hj] at hc
    obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨d, c, h1, h2⟩
  obtain ⟨j₀, d₀, c₀, -, h1⟩ := h'.exists
  obtain ⟨f, κ, r, hdec, hκ, -⟩ := descend_letter h1
  obtain ⟨κ₂, hκ₂, hcut, hsame⟩ := P2066.blue_cut g hv hκ
  obtain ⟨I, τ, m, hI, hsel, hm, -, hp⟩ := P2066.select S a hκ₂ (mul_pos (by exact_mod_cast hκ) g.len).le hcut (f := f) (r := r)
    ((h'.and_eventually hsame).mono fun j ⟨⟨d, c, q1, q2⟩, hj⟩ => by
      obtain ⟨f', κ', r', q4, -, q5⟩ := descend_letter q2
      cases hdec.symm.trans q4
      obtain ⟨i, e, q6, q7, rfl⟩ := q5 a q1
      rw [← hj f, q6]; rfl)
  refine ⟨P873.child a m, ?_, P2066.name_child hn hdec hκ (by rwa [P2066.unit_eq F])⟩
  filter_upwards [hf, hsel, hm, hsame] with j q0 r1 ⟨e', c', r2, r3, r4⟩ r5
  rw [P873.mosaicCaller_child, q0, r3, r4]
  exact descend_make r3 hdec hκ (by rw [r5 f]; exact r1) r2

/-- **Names of callers which are there infinitely often.** -/
theorem names_often (S : P1860.Fit x ω) (n : S12.Address) (h : ∃ᶠ j in atTop, ∃ c, mosaicCaller (x.primary.finite j ω) n = some c) :
    ∃ a, P873.Follows x.primary ω n a ∧ TreeName (surfaceInput x ω) n a := by
  have up : ∀ {n s}, (∃ᶠ j in atTop, ∃ c, mosaicCaller (x.primary.finite j ω) (P873.child n s) = some c) →
      ∃ᶠ j in atTop, ∃ c, mosaicCaller (x.primary.finite j ω) n = some c := fun h => h.mono fun j ⟨c, hc⟩ => by
    rw [P873.mosaicCaller_child] at hc
    obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨d, hd⟩
  induction n using P964.name_induction with
  | h0 => exact ⟨[], (P873.follows_root _ _).1, rfl⟩
  | h1 => exact ⟨[0], (P873.follows_root _ _).2, rfl⟩
  | h2 n s ih =>
    obtain ⟨a, h1, h2⟩ := ih (up h)
    exact name_step S h1 h2 h

/-- The caller at a followed address is there from some size on. -/
theorem follows_some (S : P1860.Fit x ω) {n a : S12.Address} (hf : P873.Follows x.primary ω n a) : ∀ᶠ j in atTop, (mosaicCaller (x.primary.finite j ω) n).isSome = true := by
  filter_upwards [hf, call_ev S.sam.fine.base ((P2066.facts_of S).tree.node a)] with j h1 ⟨c, h2⟩
  rw [h1, h2]; rfl

/-- The step I j is the step of the child n of the caller b, born at τ. -/
structure Lands (x : RawSurfaceData Ω) (ω : Ω) (b : S12.Address) (n : ℕ) (I : ℕ → ℕ) (τ : ℝ≥0) : Prop where
  at_ : At x.primary ω b (nd (surfaceInput x ω) b) I τ
  born : ∃ l, P598.BornAt (surfaceInput x ω) b n l τ

/-- **The child behind a selector.** The cutoff counts in units of the scale; `cut` separates the jumps in the same way. -/
theorem lands_of (S : P1860.Fit x ω) (b : S12.Address) {κ : ℚ} (hκ : 0 < κ) {cut : ℝ} (h00 : 0 ≤ cut)
    (hcut : ∀ τ ≤ top (nd (surfaceInput x ω) b), (κ : ℝ) < |G (path (nd (surfaceInput x ω) b)) τ| ↔ cut < |G (path (nd (surfaceInput x ω) b)) τ|)
    {f : Bool} {r : ℕ} (h : ∃ᶠ j in atTop, ((jumpIndices (x.primary.finite j ω) b (x.primary.scale j) κ f)[r]?).isSome) :
    ∃ I τ n, Lands x ω b n I τ ∧ (∀ᶠ j in atTop, (jumpIndices (x.primary.finite j ω) b (x.primary.scale j) κ f)[r]? = some (I j) ∧ ∃ e, (requestTrace (x.primary.finite j ω) b)[I j]? = some e) ∧
      Picks (surfaceInput x ω) b f cut r n := by
  obtain ⟨I, τ, n, h1, h2, h3, h4, h5⟩ := P2066.select S b hκ h00 hcut h
  have F := P2066.facts_of S
  obtain ⟨σ, ⟨l, c, hb, -⟩, -⟩ := id h5
  obtain ⟨g1, g2⟩ := F.jump_of hb
  obtain rfl : σ = τ := F.tree.ties b σ τ g1 (g2.symm.trans h4)
  refine ⟨I, σ, n, ⟨h1, l, hb⟩, ?_, h5⟩
  filter_upwards [h2, h3] with j q1 q3
  obtain ⟨e, c, q2, -⟩ := q3
  exact ⟨q1, e, q2⟩

/-- **Jump requests** with a positive cutoff, which find a step infinitely often. -/
theorem jump_often (S : P1860.Fit x ω) {A b : S12.Address} (hf : P873.Follows x.primary ω A b) {ε : ℚ} (hε : 0 < ε) {f : Bool} {r : ℕ}
    (h : ∃ᶠ j in atTop, (mosaicJump (x.primary.finite j ω) A (x.primary.scale j) ε f r).isSome = true) :
    ∃ I τ n, Lands x ω b n I τ ∧ (∀ᶠ j in atTop, ∃ e, mosaicJump (x.primary.finite j ω) A (x.primary.scale j) ε f r = some (I j, e)) ∧ Picks (surfaceInput x ω) b f ε r n := by
  obtain ⟨I, τ, n, h1, h2, h3⟩ := lands_of S b hε (cut := (ε : ℝ)) (by exact_mod_cast hε.le) (fun _ _ => Iff.rfl) (f := f) (r := r) ((h.and_eventually hf).mono fun j ⟨h1, h2⟩ => by
    unfold mosaicJump at h1
    rw [jumps_same h2] at h1
    by_contra h3
    rw [Option.not_isSome_iff_eq_none.1 h3] at h1
    simp at h1)
  refine ⟨I, τ, n, h1, ?_, h3⟩
  filter_upwards [hf, h2] with j q1 ⟨q2, e, q3⟩
  refine ⟨e, ?_⟩
  unfold mosaicJump
  rw [jumps_same q1, trace_same q1, q2]
  simp [q3]

/-- **Births of named children.** -/
theorem birth_often (S : P1860.Fit x ω) {A b : S12.Address} (hf : P873.Follows x.primary ω A b) {s : ℕ} {d : S12.Address} (hfd : P873.Follows x.primary ω (P873.child A s) d) :
    ∃ I τ n, Lands x ω b n I τ ∧ d = P598.kid b n ∧ ∀ᶠ j in atTop, ∃ f κ r, Encodable.decode (α := Bool × ℚ × ℕ) s = some (f, κ, r) ∧ 0 < κ ∧
      (mosaicJumpIndices (x.primary.finite j ω) A (palmBlue (x.primary.finite j ω)) κ f)[r]? = some (I j) := by
  have F := P2066.facts_of S
  have g := S.sam.fine.base
  have hv : (x.primary.limit ω).tree b = .inr (nd (surfaceInput x ω) b) := F.tree.node b
  have h' : ∀ᶠ j in atTop, ∃ d c, finiteCaller (x.primary.finite j ω) b = some d ∧ descendMosaicCaller (x.primary.finite j ω) d [s] = some c := by
    filter_upwards [follows_some S hfd, hf] with j hc hj
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hc
    rw [P873.mosaicCaller_child, hj] at hc
    obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨d, c, h1, h2⟩
  obtain ⟨j₀, d₀, c₀, -, h1⟩ := h'.exists
  obtain ⟨f, κ, r, hdec, hκ, -⟩ := descend_letter h1
  obtain ⟨κ₂, hκ₂, hcut, hsame⟩ := P2066.blue_cut g hv hκ
  have hs : ∃ᶠ j in atTop, ((jumpIndices (x.primary.finite j ω) b (x.primary.scale j) κ₂ f)[r]?).isSome :=
    ((h'.and hsame).mono fun j ⟨⟨d, c, q1, q2⟩, hj⟩ => by
      obtain ⟨f', κ', r', q4, -, q5⟩ := descend_letter q2
      cases hdec.symm.trans q4
      obtain ⟨i, e, q6, q7, rfl⟩ := q5 b q1
      rw [← hj f, q6]; rfl).frequently
  obtain ⟨I, τ, m, hI, hsel, hm, hper, hp⟩ := P2066.select S b hκ₂ (mul_pos (by exact_mod_cast hκ) g.len).le hcut (f := f) (r := r) hs
  obtain ⟨σ, ⟨l, c, hb, -⟩, -⟩ := id hp
  obtain ⟨g1, g2⟩ := F.jump_of hb
  obtain rfl : σ = τ := F.tree.ties b σ τ g1 (g2.symm.trans hper)
  have hch : P873.Follows x.primary ω (P873.child A s) (P873.child b m) := by
    filter_upwards [hf, hsel, hm, hsame] with j q0 r1 ⟨e', c', r2, r3, r4⟩ r5
    rw [P873.mosaicCaller_child, q0, r3, r4]
    exact descend_make r3 hdec hκ (by rw [r5 f]; exact r1) r2
  refine ⟨I, σ, m, ⟨hI, l, hb⟩, ?_, ?_⟩
  · obtain ⟨j, h1, h2⟩ := ((P1866.code_ev S.sam.fine.full hfd).and (P1866.code_ev S.sam.fine.full hch)).exists
    rw [P2066.kid_child]
    exact Encodable.encode_injective (h1.symm.trans h2)
  · filter_upwards [hf, hsel, hsame] with j q0 r1 r5
    exact ⟨f, κ, r, hdec, hκ, by rw [jumps_same q0, r5 f]; exact r1⟩

end CriticalFK.P2110
