import CriticalFK.P910Data

/-! P910: raw couplings pass to subsequences. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P910
open S48 P658

/-- `NodeData` at one index. -/
structure At (x : FanInput) (w : Window) (a : List ℕ) (E : FDisk) (b : S08.SideLengths) (v : List F14.Step)
    (ps : List (Piece E.1)) where
  cap : I01.JoinedDisk x.1.1 x.1.2
  chosen : I01.joinedDisk x.1.2 = some cap
  exact : cap.Exact
  caller : I01.FanCaller (ST1.representative cap.sample.1)
  reads : fanFrom cap x.2 w a = some caller
  reroot : S03.DiskDart E.1.2 ≃ S03.DiskDart caller.disk.filling.2
  isReroot : IsReroot E.1 caller.disk.filling caller.sourceIndex reroot
  split : b = callerSplit (seeded cap x.2) caller
  word : v = callerSteps (seeded cap x.2) caller
  trace : ∀ (i : ℕ) (ev : I01.PeelEvent (ST1.representative cap.sample.1)),
    (I01.callerTrace (seeded cap x.2) caller)[i]? = some ev →
    ∃ P : Piece E.1, ps[i]? = some P ∧ P.filling = ev.child.filling ∧
      ∃ σ : S03.DiskDart P.filling.2 ≃ S03.DiskDart ev.child.filling.2,
        ∀ b, ev.child.dart (σ b) = caller.disk.dart (reroot (P.dart b))

/-- `Ranked` at one index. -/
def At.Rank {x w a E b v ps} (A : At x w a E b v ps) (i st : ℕ) : Prop :=
  ∃ c, fanFrom A.cap x.2 w (a ++ [i]) = some c ∧ ∃ P : Piece E.1, ps[st]? = some P ∧ P.filling = c.disk.filling ∧
    ∃ σ : S03.DiskDart P.filling.2 ≃ S03.DiskDart c.disk.filling.2,
      ∀ b, c.disk.dart (σ b) = A.caller.disk.dart (A.reroot (P.dart b))

theorem At.move {x x' w w' a E b v ps} (A : At x w a E b v ps) (h : x = x') (h' : w = w') :
    ∃ A' : At x' w' a E b v ps, ∀ i st, A.Rank i st → A'.Rank i st := by
  subst h h'; exact ⟨A, fun _ _ h => h⟩

def toAt {X : ℕ → FanInput} {w : ℕ → Window} {a : List ℕ} (A : NodeData X w a) (n : ℕ) :
    At (X (n + A.offset)) (w (n + A.offset)) a (A.level.x n) (A.level.split n) (A.level.word n) (A.level.pieces n) :=
  ⟨A.cap n, A.chosen n, A.exact n, A.caller n, A.reads n, A.reroot n, A.isReroot n, A.split n, A.word n, A.trace n⟩

def ofAt {X : ℕ → FanInput} {w : ℕ → Window} {a : List ℕ} (o : ℕ) (L : LevelData)
    (A : ∀ n, At (X (n + o)) (w (n + o)) a (L.x n) (L.split n) (L.word n) (L.pieces n)) : NodeData X w a :=
  ⟨o, L, fun n => (A n).cap, fun n => (A n).chosen, fun n => (A n).exact, fun n => (A n).caller, fun n => (A n).reads,
    fun n => (A n).reroot, fun n => (A n).isReroot, fun n => (A n).split, fun n => (A n).word, fun n => (A n).trace⟩

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω}

theorem ranked_iff (Φ : FanSpace T Z) (z : Z) {X : ℕ → FanInput} {w : ℕ → Window} {a : List ℕ} (A : NodeData X w a) :
    Ranked Φ z A ↔ ∀ i, ∀ᶠ n in atTop, (toAt A n).Rank i (A.level.step (bySize (Φ.path z a) i) n) := Iff.rfl

theorem jumpMatch_sub {P : ℕ → ℝ} {b : ℕ → S08.SideLengths} {w : ℕ → S08.PeelingSequence} {v : S07.CornerPath} {t : ℝ≥0}
    {side : F14.Side} (h : S08.JumpMatch P b w v t side) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    S08.JumpMatch (P ∘ r) (b ∘ r) (w ∘ r) v t side := by
  obtain ⟨i, a, c, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨i ∘ r, a ∘ r, c ∘ r, hr.eventually h1, h2.comp hr, h3.comp hr, h4.comp hr, h5.comp hr, fun ε hε => hr.eventually (h6 ε hε)⟩

theorem level_sub {ω : Ω} {L : LevelData} (h : Level T ω L) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    Level T ω (L.sub r) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨h1.comp hr, fun n => h2 (r n), ⟨fun t ht ε hε => hr.eventually (h3.1 t ht ε hε), fun t side ht => jumpMatch_sub (h3.2 t side ht) hr⟩,
    h4, h5, fun j c hc ε hε => hr.eventually (h6 j c hc ε hε), fun ε hε => hr.eventually (h7 ε hε)⟩

theorem lateSmall_sub {ω : Ω} {L : LevelData} (h : LateSmall T ω L) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop) :
    LateSmall T ω (L.sub r) := fun ε hε => hr.eventually (h ε hε)

/-- The index map of a subsequence behind an offset. -/
def back (s : ℕ → ℕ) (o n : ℕ) : ℕ := s (n + o) - o

theorem back_eq {s : ℕ → ℕ} (hs : StrictMono s) (o n : ℕ) : back s o n + o = s (n + o) :=
  Nat.sub_add_cancel ((Nat.le_add_left o n).trans (hs.id_le _))

theorem back_strictMono {s : ℕ → ℕ} (hs : StrictMono s) (o : ℕ) : StrictMono (back s o) := fun n m h => by
  have h1 := back_eq hs o n
  have h2 := back_eq hs o m
  have h3 := hs (Nat.add_lt_add_right h o)
  omega

/-- The node data along a subsequence: the level is the subsequence `back s A.offset` of the old one. -/
theorem nodeData_sub (Φ : FanSpace T Z) (z : Z) {X : ℕ → FanInput} {w : ℕ → Window} {a : List ℕ} (A : NodeData X w a)
    (hA : Ranked Φ z A) {s : ℕ → ℕ} (hs : StrictMono s) :
    ∃ B : NodeData (X ∘ s) (w ∘ s) a, B.level = A.level.sub (back s A.offset) ∧ Ranked Φ z B := by
  have h (n : ℕ) := (toAt A (back s A.offset n)).move (x' := (X ∘ s) (n + A.offset)) (w' := (w ∘ s) (n + A.offset))
    (congrArg X (back_eq hs _ n)) (congrArg w (back_eq hs _ n))
  choose B hB using h
  refine ⟨ofAt A.offset (A.level.sub (back s A.offset)) B, rfl, fun i => ?_⟩
  filter_upwards [(back_strictMono hs A.offset).tendsto_atTop.eventually ((ranked_iff Φ z A).1 hA i)] with n hn
  exact hB n _ _ hn

theorem numberConvergence_sub {Φ : FanSpace T Z} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z} {d : ℕ}
    (h : NumberConvergence Φ X w z d) {s : ℕ → ℕ} (hs : StrictMono s) : NumberConvergence Φ (X ∘ s) (w ∘ s) z d :=
  fun a ha ε hε => hs.tendsto_atTop.eventually (h a ha ε hε)

theorem areaConvergence_sub {Φ : FanSpace T Z} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z} {a : List ℕ}
    (h : AreaConvergence Φ X w z a) {s : ℕ → ℕ} (hs : StrictMono s) : AreaConvergence Φ (X ∘ s) (w ∘ s) z a :=
  fun ε hε => hs.tendsto_atTop.eventually (h ε hε)

theorem raw_sub {Φ : FanSpace T Z} {X : ℕ → FanInput} {w : ℕ → Window} {z : Z} {d : ℕ} (h : Raw Φ X w z d)
    {s : ℕ → ℕ} (hs : StrictMono s) : Raw Φ (X ∘ s) (w ∘ s) z d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1.comp hs.tendsto_atTop, numberConvergence_sub h2 hs, fun a ha => ⟨areaConvergence_sub (h3 a ha).1 hs,
    fun ε hε => hs.tendsto_atTop.eventually ((h3 a ha).2 ε hε)⟩, fun a ha => ?_⟩
  obtain ⟨A, a1, a2, a3⟩ := h4 a ha
  obtain ⟨B, e, b⟩ := nodeData_sub Φ z A a3 hs
  have hb := (back_strictMono hs A.offset).tendsto_atTop
  exact ⟨B, e ▸ level_sub a1 hb, e ▸ lateSmall_sub a2 hb, b⟩

theorem joint_of {Φ : FanSpace T Z} {k : ℕ → ℕ} {Q : Measure ((ℕ → FanInput) × Z)} (h : SequenceLaw Φ k Q) :
    Joint Φ k Q (fun n z => z.1 n) Prod.snd :=
  ⟨h.1, fun n => (measurable_pi_apply n).comp measurable_fst, h.2.1, measurable_snd, h.2.2⟩

theorem joint_sub {W : Type} [MeasurableSpace W] {Φ : FanSpace T Z} {k : ℕ → ℕ} {Q : Measure W} {X : ℕ → W → FanInput} {g : W → Z}
    (h : Joint Φ k Q X g) (s : ℕ → ℕ) : Joint Φ (k ∘ s) Q (fun n => X (s n)) g :=
  ⟨h.1, fun n => h.2.1 (s n), fun n => h.2.2.1 (s n), h.2.2.2⟩

theorem approaches_sub {Φ : FanSpace T Z} {k : ℕ → ℕ} {w : ℕ → Window} (h : Approaches Φ k w) {s : ℕ → ℕ} (hs : StrictMono s) :
    Approaches Φ (k ∘ s) (w ∘ s) := by
  refine ⟨h.1.comp hs.tendsto_atTop, fun n => ?_⟩
  have h1 := h.2 (s n)
  have h2 : 1 / ((s n : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
    have : (n : ℝ) ≤ s n := by exact_mod_cast hs.id_le n
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  change Fits Φ _ (k (s n)) (w (s n))
  revert h1
  cases w (s n) with
  | none => exact id
  | some p => exact fun ⟨a, b, q, c, e, f⟩ => ⟨a, b, q, c, e.trans_le h2, f.trans_le h2⟩

end CriticalFK.P910
