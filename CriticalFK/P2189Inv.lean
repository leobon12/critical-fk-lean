import CriticalFK.P2189Low
import CriticalFK.P2147Apart
import CriticalFK.P1553Trans

/-! P2189, part 2: what a limit reading says about its spot (`Inv`), and uniqueness: a cut of a clock, a designated child and the side of its birth depend on the names only. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2189
open I01 P2069 P1995 P598 P2067 P1645 P2114
open P1153 (path)

variable {v : SurfaceInput} {q : MosaicRequests} {u : MosaicMarks}

/-- The reading, sorted by its spot. -/
def Inv (v : SurfaceInput) (q : MosaicRequests) (u : MosaicMarks) (C : ℕ → Bool → ℝ) (f : Spot) (b : S12.Address) (l : Loc) (V : ℝ) : Prop := match f with
  | .root => l = .rim ∧ V = 0
  | .full => l = .rim ∧ ∃ p, nodeAt v b = some p ∧ V = perimOf p
  | .source => l = .rim ∧ ∃ p, nodeAt v b = some p ∧ V = srcOf p
  | .target => l = .rim ∧ ∃ p, nodeAt v b = some p ∧ V = aimOf p
  | .loose => l = .rim ∧ ∃ p, nodeAt v b = some p ∧ V = aimOf p
  | .low s t₁ t₂ t₃ => l = .side s t₃ ∧ ∃ p c₁ c₂, nodeAt v b = some p ∧ TickIs v q u C b t₁ c₁ ∧ TickIs v q u C b t₂ c₂ ∧ Le c₁ c₂ ∧ V = lowLim (path p) s c₁ c₂
  | .slice i e => ∃ r p n s τ L c, l = .side s (.last i) ∧ nodeAt v b = some p ∧ Picked v q u i r b n s τ ∧ Kid v b n s τ true L ∧ FracOf (C i e) (endOf r e) c ∧ V = sideVal (path p) s τ - c * L
  | .blue i e => l = .rim ∧ b = [] ∧ ∃ t t' c p, q[i]? = some (.central t t') ∧ nodeAt v b = some p ∧ FracOf (C i e) (if e then t' else t) c ∧ V = c * perimOf p
  | .red i e => l = .rim ∧ b = [0] ∧ ∃ t t' c p, q[i]? = some (.central t t') ∧ nodeAt v b = some p ∧ FracOf (C i e) (if e then t' else t) c ∧ V = (1 - c) * perimOf p
  | .inside i e => l = .rim ∧ ∃ r b' n s τ L c, b = kid b' n ∧ Picked v q u i r b' n s τ ∧ Kid v b' n s τ true L ∧ FracOf (C i e) (endOf r e) c ∧ V = onRing s L c
  | .fall s f => l = .side s .start ∧ ∃ p, nodeAt v b = some p ∧ ((∃ y, LReads v q u C f b .rim y ∧ y ≠ aimOf p ∧ V = fall s (perimOf p) (aimOf p) y) ∨ f = .target ∧ V = perimOf p)
  | .stay t' f => ∃ s t, l = .side s t' ∧ LReads v q u C f b (.side s t) V
  | .born i f => l = .rim ∧ ∃ r b' p n s τ L y, b = kid b' n ∧ nodeAt v b' = some p ∧ Picked v q u i r b' n s τ ∧ Kid v b' n s τ false L ∧ LReads v q u C f b' (.side s (.first i)) y ∧
      V = onKid s (valAt (path p) s (τ,false)) (sideVal (path p) s τ) y

theorem inv {C : ℕ → Bool → ℝ} {f : Spot} {b : S12.Address} {l : Loc} {V : ℝ} (h : LReads v q u C f b l V) : Inv v q u C f b l V := by
  cases h with
  | root h => exact ⟨rfl,rfl⟩
  | full h => exact ⟨rfl,_,h,rfl⟩
  | source h => exact ⟨rfl,_,h,rfl⟩
  | target h => exact ⟨rfl,_,h,rfl⟩
  | loose h => exact ⟨rfl,_,h,rfl⟩
  | low h h1 h2 h3 h4 h5 => exact ⟨rfl,_,_,_,h,h1,h2,le_tr h4 h5,rfl⟩
  | slice _ h h1 h2 h3 => exact ⟨_,_,_,_,_,_,_,rfl,h,h1,h2,h3,rfl⟩
  | blue h1 h h3 => exact ⟨rfl,rfl,_,_,_,_,h1,h,h3,rfl⟩
  | red h1 h h3 => exact ⟨rfl,rfl,_,_,_,_,h1,h,h3,rfl⟩
  | inside _ h1 h2 h3 => exact ⟨rfl,_,_,_,_,_,_,_,rfl,h1,h2,h3,rfl⟩
  | fall h h1 h2 => exact ⟨rfl,_,h,.inl ⟨_,h1,h2,rfl⟩⟩
  | aim h => exact ⟨rfl,_,h,.inr ⟨rfl,rfl⟩⟩
  | stay h h1 h2 h3 h4 => exact ⟨_,_,rfl,h3⟩
  | born h h1 h2 h3 h4 h5 => exact ⟨rfl,_,_,_,_,_,_,_,_,rfl,h,h1,h2,h3,rfl⟩

/-- **What is used of a surface with marks.** -/
structure Typ (v : SurfaceInput) (q : MosaicRequests) (u : MosaicMarks) : Prop where
  fine : TreeFine v
  side : ∀ b n k k' τ, BornAt v b n k τ → BornAt v b n k' τ → k = k'
  /-- the sides are continuous at the times of the marks -/
  still : ∀ (i : ℕ) (r : MosaicRequest) (e : Bool) (lo hi : ℚ) (k : ℕ), q[i]? = some r → endOf r e = .mark lo hi k → ∀ (b : S12.Address) (p : S12.PrimaryNode) (t : ℝ≥0), nodeAt v b = some p → (t : ℝ) = mosaicTime u (.mark lo hi k) → (t : ℝ≥0∞) < lifeOf p → ∀ s, ContinuousAt (sideVal (path p) s) t

variable (T : Typ v q u)
include T

theorem jump_one {i : ℕ} {A b : S12.Address} {n n' : ℕ} {k k' : Fin 2} {τ τ' : ℝ≥0} (h : JumpIs v q u i A b n k τ) (h' : JumpIs v q u i A b n' k' τ') : n = n' ∧ k = k' ∧ τ = τ' := by
  obtain ⟨r,f,ε,h1,h2,h3,h4,h5,h6⟩ := h
  obtain ⟨r',f',ε',h1',h2',h3',h4',h5',h6'⟩ := h'
  cases h1.symm.trans h1'
  cases h3.symm.trans h3'
  obtain rfl := picks_unique T.fine (by exact_mod_cast h4) h5 h5'
  obtain rfl := T.fine.once _ _ _ _ _ _ h6 h6'
  exact ⟨rfl,T.side _ _ _ _ _ h6 h6',rfl⟩

theorem picked_one {i : ℕ} {r r' : MosaicRequest} {b b' : S12.Address} {n n' : ℕ} {s s' : F14.Side} {τ τ' : ℝ≥0} (h : Picked v q u i r b n s τ) (h' : Picked v q u i r' b' n' s' τ') :
    r = r' ∧ b = b' ∧ n = n' ∧ s = s' ∧ τ = τ' := by
  obtain ⟨h1,h2,h3⟩ := h
  obtain ⟨h1',h2',h3'⟩ := h'
  cases h1.symm.trans h1'
  obtain rfl := name_unique T.fine _ h2 h2'
  obtain ⟨e1,e2,e3⟩ := jump_one T h3 h3'
  exact ⟨rfl,rfl,e1,ix_inj e2,e3⟩

omit T in
theorem kid_len {b : S12.Address} {n : ℕ} {s s' : F14.Side} {τ τ' : ℝ≥0} {f f' : Bool} {L L' : ℝ} (h : Kid v b n s τ f L) (h' : Kid v b n s' τ' f' L') : L = L' := by
  obtain ⟨-,c,h1,-,h2⟩ := h
  obtain ⟨-,c',h1',-,h2'⟩ := h'
  cases h1.symm.trans h1'
  exact h2.symm.trans h2'

omit T in
theorem node_one {b : S12.Address} {p p' : S12.PrimaryNode} (h : nodeAt v b = some p) (h' : nodeAt v b = some p') : p = p' := Option.some.inj (h.symm.trans h')

omit T in
/-- An edge which is a mark is the mark whose number `cutsOf` gives. -/
theorem edge_end {i : ℕ} {r : MosaicRequest} {e : Bool} {lo hi : ℚ} {k : ℕ} (h : edgeOf i r e = .mark lo hi k) : endOf r e = .mark lo hi k := by
  cases r <;> cases e <;> first | exact h | cases h

/-- The cuts of one edge at the marks and near them. -/
theorem edge_rel {C : ℕ → Bool → ℝ} {b : S12.Address} {i : ℕ} {e : Bool} {c c' : Cut} (a : Alive v b c.1) (h : ∃ r, q[i]? = some r ∧ TreeName v r.address b ∧ TimeOf v q u (cutsOf q u i e) r.address b (edgeOf i r e) c)
    (h' : ∃ r, q[i]? = some r ∧ TreeName v r.address b ∧ TimeOf v q u (C i e) r.address b (edgeOf i r e) c') :
    c = c' ∨ c.2 = true ∧ c'.2 = true ∧ |(c.1 : ℝ) - c'.1| = |C i e - cutsOf q u i e| ∧ ∀ p, nodeAt v b = some p → ∀ s, ContinuousAt (sideVal (path p) s) c.1 := by
  obtain ⟨r,h1,h2,h3⟩ := h
  obtain ⟨r',h1',h2',h3'⟩ := h'
  cases h1.symm.trans h1'
  cases hE : edgeOf i r e with
  | start => rw [hE] at h3 h3'; exact .inl (Eq.trans h3 (Eq.symm h3'))
  | stop => rw [hE] at h3; exact h3.elim
  | mark lo hi k =>
    rw [hE] at h3 h3'
    refine .inr ⟨h3.2,h3'.2,by rw [h3.1, h3'.1, abs_sub_comm],fun p hp s => ?_⟩
    have h4 := edge_end hE
    refine T.still i r e lo hi k h1 h4 b p c.1 hp ?_ ?_ s
    · rw [h3.1]; unfold cutsOf; rw [h1, ← h4]; rfl
    · obtain ⟨p',e1,e2⟩ := a
      cases node_one hp e1
      exact e2
  | beforeJump i' =>
    rw [hE] at h3 h3'
    obtain ⟨g1,n,k,g2⟩ := h3
    obtain ⟨g1',n',k',g2'⟩ := h3'
    exact .inl (Prod.ext (jump_one T g2 g2').2.2 (g1.trans g1'.symm))
  | afterJump i' =>
    rw [hE] at h3 h3'
    obtain ⟨g1,n,k,g2⟩ := h3
    obtain ⟨g1',n',k',g2'⟩ := h3'
    exact .inl (Prod.ext (jump_one T g2 g2').2.2 (g1.trans g1'.symm))

/-- The request and the end which name a tick. -/
def Tick.Named (b : S12.Address) (v : SurfaceInput) (q : MosaicRequests) : Tick → Prop
  | .start => True
  | .first i | .last i => ∃ r, q[i]? = some r ∧ TreeName v r.address b

omit T in
theorem tick_named {C : ℕ → Bool → ℝ} {b : S12.Address} {t : Tick} {c : Cut} (h : TickIs v q u C b t c) : Tick.Named b v q t := by
  cases t with
  | start => trivial
  | first i => obtain ⟨-,r,h1,h2,-⟩ := h; exact ⟨r,h1,h2⟩
  | last i => obtain ⟨-,r,h1,h2,-⟩ := h; exact ⟨r,h1,h2⟩

omit T in
theorem named_finite (b : S12.Address) : {t | Tick.Named b v q t}.Finite := by
  refine (((finite_singleton Tick.start).union ((finite_Iio q.length).image Tick.first)).union ((finite_Iio q.length).image Tick.last)).subset ?_
  rintro (_ | i | i) h
  · exact .inl (.inl rfl)
  · obtain ⟨r,h1,-⟩ := h; exact .inl (.inr ⟨i,(List.getElem?_eq_some_iff.1 h1).1,rfl⟩)
  · obtain ⟨r,h1,-⟩ := h; exact .inr ⟨i,(List.getElem?_eq_some_iff.1 h1).1,rfl⟩

theorem tick_rel {C : ℕ → Bool → ℝ} {δ : ℝ} (hC : ∀ i e, |C i e - cutsOf q u i e| ≤ δ) {b : S12.Address} {t : Tick} {c c' : Cut} (h : TickIs v q u (cutsOf q u) b t c) (h' : TickIs v q u C b t c') :
    c = c' ∨ c.2 = true ∧ c'.2 = true ∧ |(c.1 : ℝ) - c'.1| ≤ δ ∧ ∀ p, nodeAt v b = some p → ∀ s, ContinuousAt (sideVal (path p) s) c.1 := by
  obtain ⟨a,h⟩ := h
  obtain ⟨-,h'⟩ := h'
  cases t with
  | start => exact .inl (Eq.trans h (Eq.symm h'))
  | first i => exact (edge_rel T a h h').imp_right fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3.le.trans (hC _ _),h4⟩
  | last i => exact (edge_rel T a h h').imp_right fun ⟨h1,h2,h3,h4⟩ => ⟨h1,h2,h3.le.trans (hC _ _),h4⟩

theorem tick_one {b : S12.Address} {t : Tick} {c c' : Cut} (h : TickIs v q u (cutsOf q u) b t c) (h' : TickIs v q u (cutsOf q u) b t c') : c = c' := by
  rcases tick_rel T (C := cutsOf q u) (δ := 0) (fun i e => by simp) h h' with h | ⟨h1,h2,h3,-⟩
  · exact h
  · exact Prod.ext (NNReal.coe_injective (sub_eq_zero.1 (abs_nonpos_iff.1 h3))) (h1.trans h2.symm)

/-- **All cuts of one clock move little.** -/
theorem ticks_near {b : S12.Address} {p : S12.PrimaryNode} (hp : nodeAt v b = some p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ C in nb (cutsOf q u), ∀ t c c' s, TickIs v q u (cutsOf q u) b t c → TickIs v q u C b t c' → Adj (path p) s ε c c' := by
  have h1 : ∀ t : Tick, ∀ᶠ C in nb (cutsOf q u), ∀ c c' s, TickIs v q u (cutsOf q u) b t c → TickIs v q u C b t c' → Adj (path p) s ε c c' := fun t => by
    by_cases h : ∃ c, TickIs v q u (cutsOf q u) b t c ∧ c.2 = true ∧ ∀ s, ContinuousAt (sideVal (path p) s) c.1
    · obtain ⟨c₀,h1,h2,h3⟩ := h
      obtain ⟨δ,d1,d2⟩ := adj_near (h3 .left) hε
      obtain ⟨δ',d1',d2'⟩ := adj_near (h3 .right) hε
      filter_upwards [nb_near _ (lt_min d1 d1')] with C hC c c' s a1 a2
      obtain rfl := tick_one T h1 a1
      rcases tick_rel T hC a1 a2 with h | ⟨g1,g2,g3,-⟩
      · exact .inl h
      · have e : ∀ {c : Cut}, c.2 = true → c = (c.1,true) := fun h => Prod.ext rfl h
        rw [e g1, e g2]
        cases s
        · exact d2 _ (g3.trans (min_le_left _ _))
        · exact d2' _ (g3.trans (min_le_right _ _))
    · filter_upwards [nb_near _ one_pos] with C hC c c' s a1 a2
      rcases tick_rel T hC a1 a2 with h' | ⟨g1,g2,g3,g4⟩
      · exact .inl h'
      · exact absurd ⟨c,a1,g1,g4 p hp⟩ h
  filter_upwards [(eventually_all_finite (named_finite (v := v) (q := q) b)).2 fun t _ => h1 t] with C hC t c c' s a1 a2
  exact hC t (tick_named a1) c c' s a1 a2

end CriticalFK.P2189
