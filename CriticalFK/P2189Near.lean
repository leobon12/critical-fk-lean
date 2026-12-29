import CriticalFK.P2189Vals

/-! P2189, part 4: small moves of the cuts move the limits little, at one caller (`near_at`); outside of finitely many callers the cuts do not enter (`off`); together: small moves keep strict orders (`strict_order`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2189
open I01 P2069 P1995 P598 P2067 P1645 P2114
open P1153 (path)

variable {v : SurfaceInput} {q : MosaicRequests} {u : MosaicMarks}

/-- The limits on the rim of b at the cuts C are within ε of those at the marks. -/
def NR (v : SurfaceInput) (q : MosaicRequests) (u : MosaicMarks) (b : S12.Address) (ε : ℝ) (C : ℕ → Bool → ℝ) : Prop :=
  ∀ f V W, LReads v q u (cutsOf q u) f b .rim V → LReads v q u C f b .rim W → |V - W| ≤ ε
/-- The same on the sides. -/
def NS (v : SurfaceInput) (q : MosaicRequests) (u : MosaicMarks) (b : S12.Address) (ε : ℝ) (C : ℕ → Bool → ℝ) : Prop :=
  ∀ f s s' t t' V W, LReads v q u (cutsOf q u) f b (.side s t) V → LReads v q u C f b (.side s' t') W → |V - W| ≤ ε

/-- `fall` is continuous away from the target. -/
theorem fall_near (s : F14.Side) (L : ℝ) {A y y' : ℝ} (h : |y - y'| < |y - A|) : |fall s L A y - fall s L A y'| = |y - y'| := by
  have e : ∀ {a b : ℝ}, a = b ∨ a = -b → |a| = |b| := fun h => abs_eq_abs.2 h
  cases s
  · show |fallLeft L A y - fallLeft L A y'| = _
    unfold fallLeft
    split_ifs with h1 h2 h2
    · exact e (.inr (by ring))
    · rw [abs_of_neg (by linarith : y - A < 0)] at h; have := (abs_lt.1 h).1; exfalso; linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ y - A)] at h; have := (abs_lt.1 h).2; exfalso; linarith
    · exact e (.inr (by ring))
  · show |fallRight L A y - fallRight L A y'| = _
    unfold fallRight
    split_ifs with h1 h2 h2
    · exact e (.inl (by ring))
    · rw [abs_of_pos (by linarith : 0 < y - A)] at h; have := (abs_lt.1 h).2; exfalso; linarith
    · rw [abs_of_nonpos (by linarith : y - A ≤ 0)] at h; have := (abs_lt.1 h).1; exfalso; linarith
    · exact e (.inl (by ring))

variable (T : Typ v q u)
include T

theorem side_near {b : S12.Address} (h : ∀ ε > 0, ∀ᶠ C in nb (cutsOf q u), NR v q u b ε C) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ C in nb (cutsOf q u), NS v q u b ε C := by
  obtain ⟨p,hp,-⟩ := T.fine.live b
  obtain ⟨g,hg,H⟩ := gap ((vals_finite T b).insert (aimOf p))
  filter_upwards [slices_near T b hε,ticks_near T hp hε,h _ (lt_min hε hg)] with C h1 h2 h3 f
  induction f with
  | low s₀ t₁ t₂ t₃ =>
    intro s s' t t' V W a a'
    obtain ⟨-,p',c₁,c₂,a1,a2,a3,a4,rfl⟩ := inv a
    obtain ⟨-,p'',c₁',c₂',b1,b2,b3,b4,rfl⟩ := inv a'
    obtain rfl := node_one hp a1
    obtain rfl := node_one hp b1
    exact low_close hε.le (h2 _ _ _ _ a2 b2) (h2 _ _ _ _ a3 b3) a4 b4
  | slice i e =>
    intro s s' t t' V W a a'
    obtain ⟨_,_,_,_,_,_,_,-,-,a2,-⟩ := inv a
    exact h1 (.slice i e) (lt_len a2.1) _ _ _ _ a a'
  | fall s₀ f _ =>
    intro s s' t t' V W a a'
    obtain ⟨-,p',a1,a2⟩ := inv a
    obtain ⟨-,p'',b1,b2⟩ := inv a'
    obtain rfl := node_one hp a1
    obtain rfl := node_one hp b1
    rcases a2 with ⟨y,a2,a3,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases b2 with ⟨y',b2,b3,rfl⟩ | ⟨e,rfl⟩
    · have k := h3 _ _ _ a2 b2
      have k1 : g < |y - aimOf p| := by
        rcases lt_or_gt_of_ne a3 with h | h
        · have := H y (.inr ⟨_,a2⟩) _ (.inl rfl) h
          rw [abs_of_neg (by linarith)]; linarith
        · have := H _ (.inl rfl) y (.inr ⟨_,a2⟩) h
          rw [abs_of_pos (by linarith)]; linarith
      rw [fall_near _ _ ((k.trans (min_le_right _ _)).trans_lt k1)]
      exact k.trans (min_le_left _ _)
    · subst e
      obtain ⟨-,p',e1,rfl⟩ := inv a2
      exact absurd (by rw [node_one hp e1]) a3
    · obtain ⟨-,p',e1,rfl⟩ := inv b2
      exact absurd (by rw [node_one hp e1]) b3
    · rw [sub_self, abs_zero]; exact hε.le
  | stay t₀ f ih =>
    intro s s' t t' V W a a'
    obtain ⟨s₁,t₁,-,a1⟩ := inv a
    obtain ⟨s₂,t₂,-,b1⟩ := inv a'
    exact ih _ _ _ _ _ _ a1 b1
  | _ => intro s s' t t' V W a; cases (inv a).1

theorem rim_near {b : S12.Address} (h : ∀ d n, b = kid d n → ∀ ε > 0, ∀ᶠ C in nb (cutsOf q u), NS v q u d ε C) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ C in nb (cutsOf q u), NR v q u b ε C := by
  have h1 : ∀ᶠ C in nb (cutsOf q u), ∀ d n, b = kid d n → NS v q u d ε C := by
    by_cases hb : ∃ d n, b = kid d n
    · obtain ⟨d,n,rfl⟩ := hb
      filter_upwards [h d n rfl ε hε] with C hC d' n' e
      obtain ⟨rfl,rfl⟩ := P2147.kid_inj e
      exact hC
    · exact .of_forall fun C d n e => absurd ⟨d,n,e⟩ hb
  filter_upwards [slices_near T b hε,h1] with C h1 h2 f V W a a'
  have same : V = W → |V - W| ≤ ε := fun h => by rw [h, sub_self, abs_zero]; exact hε.le
  cases f with
  | root => exact same ((inv a).2.trans (inv a').2.symm)
  | full => obtain ⟨-,p,a1,rfl⟩ := inv a; obtain ⟨-,p',b1,rfl⟩ := inv a'; exact same (by rw [node_one a1 b1])
  | source => obtain ⟨-,p,a1,rfl⟩ := inv a; obtain ⟨-,p',b1,rfl⟩ := inv a'; exact same (by rw [node_one a1 b1])
  | target => obtain ⟨-,p,a1,rfl⟩ := inv a; obtain ⟨-,p',b1,rfl⟩ := inv a'; exact same (by rw [node_one a1 b1])
  | loose => obtain ⟨-,p,a1,rfl⟩ := inv a; obtain ⟨-,p',b1,rfl⟩ := inv a'; exact same (by rw [node_one a1 b1])
  | low => cases (inv a).1
  | slice => obtain ⟨_,_,_,_,_,_,_,h,-⟩ := inv a; cases h
  | fall => cases (inv a).1
  | stay => obtain ⟨_,_,h,-⟩ := inv a; cases h
  | blue i e => obtain ⟨-,-,_,_,_,_,k,-⟩ := inv a; exact h1 (.blue i e) (lt_len k) _ _ _ _ a a'
  | red i e => obtain ⟨-,-,_,_,_,_,k,-⟩ := inv a; exact h1 (.red i e) (lt_len k) _ _ _ _ a a'
  | inside i e => obtain ⟨-,_,_,_,_,_,_,_,-,k,-⟩ := inv a; exact h1 (.inside i e) (lt_len k.1) _ _ _ _ a a'
  | born i f =>
    obtain ⟨-,r₁,d₁,p₁,n₁,s₁,τ₁,L₁,y,a0,a1,a2,a3,a4,rfl⟩ := inv a
    obtain ⟨-,r₂,d₂,p₂,n₂,s₂,τ₂,L₂,y',b0,b1,b2,b3,b4,rfl⟩ := inv a'
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := picked_one T a2 b2
    obtain rfl := node_one a1 b1
    have k := h2 _ _ a0 _ _ _ _ _ _ _ a4 b4
    refine le_trans (le_of_eq ?_) k
    cases s₁
    · show |_ - y - (_ - y')| = _
      rw [abs_eq_abs]; exact .inr (by ring)
    · show |y - _ - (y' - _)| = _
      congr 1; ring

/-- **Small moves of the cuts move the limits at b little.** -/
theorem near_at (b : S12.Address) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ C in nb (cutsOf q u), NR v q u b ε C := by
  induction hk : b.length using Nat.strong_induction_on generalizing b ε with
  | _ k ih => exact rim_near T (fun d n e ε hε => side_near T (fun ε' hε' => ih _ (by rw [← hk, e]; exact kid_short d n) d hε' rfl) hε) hε

omit T in
/-- The callers at which a cut can enter. -/
def Touched (v : SurfaceInput) (q : MosaicRequests) (u : MosaicMarks) : Set S12.Address :=
  {[],[0]} ∪ {b | ∃ (i : ℕ) (r : MosaicRequest), q[i]? = some r ∧ TreeName v r.address b} ∪ {d | ∃ i r b n s τ, d = kid b n ∧ Picked v q u i r b n s τ}

theorem touched_finite : (Touched v q u).Finite := by
  refine ((show ({[],[0]} : Set S12.Address).Finite by simp).union ?_).union ?_
  · refine ((finite_Iio q.length).biUnion (t := fun i => {b | ∃ r : MosaicRequest, q[i]? = some r ∧ TreeName v r.address b}) fun i _ => Set.Subsingleton.finite ?_).subset ?_
    · rintro b ⟨r,h1,h2⟩ b' ⟨r',h1',h2'⟩
      cases h1.symm.trans h1'
      exact name_unique T.fine _ h2 h2'
    · rintro b ⟨i,r,h1,h2⟩; exact mem_biUnion (x := i) (lt_len h1) ⟨r,h1,h2⟩
  · refine ((finite_Iio q.length).biUnion (t := fun i => {d | ∃ r b n s τ, d = kid b n ∧ Picked v q u i r b n s τ}) fun i _ => Set.Subsingleton.finite ?_).subset ?_
    · rintro b ⟨r,b₁,n,s,τ,rfl,h⟩ b' ⟨r',b₁',n',s',τ',rfl,h'⟩
      obtain ⟨-,rfl,rfl,-⟩ := picked_one T h h'
      rfl
    · rintro b ⟨i,r,b₁,n,s,τ,h1,h2⟩; exact mem_biUnion (x := i) (lt_len h2.1) ⟨r,b₁,n,s,τ,h1,h2⟩

omit T in
/-- **At the other callers the cuts do not enter.** -/
theorem off {b : S12.Address} (hb : b ∉ Touched v q u) {A C : ℕ → Bool → ℝ} : ∀ {f : Spot} {l l' : Loc} {V W : ℝ}, LReads v q u A f b l V → LReads v q u C f b l' W → V = W := by
  have hn : ∀ (i : ℕ) (r : MosaicRequest), q[i]? = some r → ¬ TreeName v r.address b := fun i r h1 h2 => hb (.inl (.inr ⟨i,r,h1,h2⟩))
  have ht : ∀ {A : ℕ → Bool → ℝ} {t c}, TickIs v q u A b t c → c = origin := fun {A t c} h => by
    cases t with
    | start => exact h.2
    | first i => obtain ⟨-,r,h1,h2,-⟩ := h; exact absurd h2 (hn i r h1)
    | last i => obtain ⟨-,r,h1,h2,-⟩ := h; exact absurd h2 (hn i r h1)
  intro f
  induction f with
  | root => intro l l' V W a a'; exact (inv a).2.trans (inv a').2.symm
  | full => intro l l' V W a a'; obtain ⟨-,p,a1,rfl⟩ := inv a; obtain ⟨-,p',b1,rfl⟩ := inv a'; rw [node_one a1 b1]
  | source => intro l l' V W a a'; obtain ⟨-,p,a1,rfl⟩ := inv a; obtain ⟨-,p',b1,rfl⟩ := inv a'; rw [node_one a1 b1]
  | target => intro l l' V W a a'; obtain ⟨-,p,a1,rfl⟩ := inv a; obtain ⟨-,p',b1,rfl⟩ := inv a'; rw [node_one a1 b1]
  | loose => intro l l' V W a a'; obtain ⟨-,p,a1,rfl⟩ := inv a; obtain ⟨-,p',b1,rfl⟩ := inv a'; rw [node_one a1 b1]
  | low s t₁ t₂ t₃ =>
    intro l l' V W a a'
    obtain ⟨-,p',c₁,c₂,a1,a2,a3,-,rfl⟩ := inv a
    obtain ⟨-,p'',c₁',c₂',b1,b2,b3,-,rfl⟩ := inv a'
    rw [node_one a1 b1, ht a2, ht a3, ht b2, ht b3]
  | slice i e => intro l l' V W a; obtain ⟨_,_,_,_,_,_,_,-,-,a2,-⟩ := inv a; exact absurd a2.2.1 (hn _ _ a2.1)
  | blue i e => intro l l' V W a; exact absurd (.inl (.inl (.inl (inv a).2.1))) hb
  | red i e => intro l l' V W a; exact absurd (.inl (.inl (.inr (inv a).2.1))) hb
  | inside i e => intro l l' V W a; obtain ⟨-,_,_,_,_,_,_,_,e,k,-⟩ := inv a; exact absurd (.inr ⟨_,_,_,_,_,_,e,k⟩) hb
  | fall s f ih =>
    intro l l' V W a a'
    obtain ⟨-,p,a1,a2⟩ := inv a
    obtain ⟨-,p',b1,b2⟩ := inv a'
    obtain rfl := node_one a1 b1
    rcases a2 with ⟨y,a2,a3,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases b2 with ⟨y',b2,b3,rfl⟩ | ⟨e,rfl⟩
    · rw [ih a2 b2]
    · subst e
      obtain ⟨-,p',e1,rfl⟩ := inv a2
      exact absurd (by rw [node_one a1 e1]) a3
    · obtain ⟨-,p',e1,rfl⟩ := inv b2
      exact absurd (by rw [node_one a1 e1]) b3
    · rfl
  | stay t₀ f ih =>
    intro l l' V W a a'
    obtain ⟨s₁,t₁,-,a1⟩ := inv a
    obtain ⟨s₂,t₂,-,b1⟩ := inv a'
    exact ih a1 b1
  | born i f => intro l l' V W a; obtain ⟨-,_,_,_,_,_,_,_,_,e,-,k,-⟩ := inv a; exact absurd (.inr ⟨_,_,_,_,_,_,e,k⟩) hb

/-- **Small moves of the cuts keep strict orders**, deterministic. -/
theorem strict_order : ∃ δ > 0, ∀ C : ℕ → Bool → ℝ, (∀ i e, |C i e - cutsOf q u i e| ≤ δ) → ∀ (f f' : Spot) (b : S12.Address) (l : Loc) (V V' W W' : ℝ),
    LReads v q u (cutsOf q u) f b l V → LReads v q u (cutsOf q u) f' b l V' → LReads v q u C f b l W → LReads v q u C f' b l W' → V < V' → W < W' := by
  refine nb_iff.1 ?_
  have key : ∀ b ∈ Touched v q u, ∀ᶠ C in nb (cutsOf q u), ∀ (f f' : Spot) (l : Loc) (V V' W W' : ℝ),
      LReads v q u (cutsOf q u) f b l V → LReads v q u (cutsOf q u) f' b l V' → LReads v q u C f b l W → LReads v q u C f' b l W' → V < V' → W < W' := fun b _ => by
    obtain ⟨g,hg,H⟩ := gap ((vals_finite T b).union (side_finite T (vals_finite T b)))
    filter_upwards [near_at T b hg,side_near T (fun ε hε => near_at T b hε) hg] with C h1 h2 f f' l V V' W W' a a' c c' hlt
    have fin : V ∈ RV v q u b ∪ SV v q u b → V' ∈ RV v q u b ∪ SV v q u b → |V - W| ≤ g → |V' - W'| ≤ g → W < W' := fun m m' k k' => by
      have := H V m V' m' hlt
      have := (abs_le.1 k).1
      have := (abs_le.1 k').2
      linarith
    cases l with
    | rim => exact fin (.inl ⟨_,a⟩) (.inl ⟨_,a'⟩) (h1 _ _ _ a c) (h1 _ _ _ a' c')
    | side s t => exact fin (.inr ⟨_,_,_,a⟩) (.inr ⟨_,_,_,a'⟩) (h2 _ _ _ _ _ _ _ a c) (h2 _ _ _ _ _ _ _ a' c')
  filter_upwards [(eventually_all_finite (touched_finite T)).2 key] with C hC f f' b l V V' W W' a a' c c' hlt
  by_cases hb : b ∈ Touched v q u
  · exact hC b hb f f' l V V' W W' a a' c c' hlt
  · rwa [← off hb a c, ← off hb a' c']

end CriticalFK.P2189
