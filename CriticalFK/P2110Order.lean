import CriticalFK.P2069Defs
import CriticalFK.P2066
import CriticalFK.P2067Tree

/-! P2110, part 1: **two cuts of one clock have the same order in x and in y.** A cut of the clock of the caller b of x is the start, a neutral mark, or one of the two steps at the birth of a child; `Twin` puts it beside the cut of
the partner b' of y. The times are related by an increasing map θ at the seeds w₀. Different times stay different for seeds near w₀ and for large maps; equal times belong to one mark or to one birth. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2110
open I01 P1995 P598
open P2036 (nd)
open P1374 (At)
open P1153 (T)

/-- Kinds of cuts: the start, the mark number k, the step of the child n (c = 0) or the one after it (c = 1). -/
inductive Kind where
  | start
  | mark (k : ℕ)
  | kid (n c : ℕ)

def Kind.off : Kind → ℕ
  | .kid _ c => c
  | _ => 0

def Kind.Same : Kind → Kind → Prop
  | .start, .start => True
  | .mark k, .mark k' => k = k'
  | .kid n _, .kid n' _ => n = n'
  | _, _ => False

/-- The list q uses the mark number k with the band from lo to hi. -/
def Band (q : MosaicRequests) (k : ℕ) (lo hi : ℚ) : Prop := ∃ (i : ℕ) (r : MosaicRequest), q[i]? = some r ∧ MosaicTime.mark lo hi k ∈ r.times

theorem band_one {q : MosaicRequests} {m : MosaicMarks} (h : marksHaveShape q m) {k : ℕ} {lo hi lo' hi' : ℚ} (h1 : Band q k lo hi) (h2 : Band q k lo' hi') : lo = lo' ∧ hi = hi' := by
  obtain ⟨i,r,a1,a2⟩ := h1
  obtain ⟨i',r',b1,b2⟩ := h2
  have := h.2.2 i i' r r' a1 b1 lo hi lo' hi' k a2 b2
  exact ⟨this.1,this.2.1⟩

section
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The data of a pair of callers. -/
structure Pair (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (ω : Ω) (u : MosaicMarks) (q : MosaicRequests) (ω' : Ω') (l' : List ℕ) (w₀ : Seeds) (q' : MosaicRequests)
    (φ : S12.Address → S12.Address) (b : S12.Address) (θ : ℝ≥0 ≃o ℝ≥0) : Prop where
  fit : P1860.Fit x ω
  fit' : P1860.Fit y ω'
  fine : P2067.TreeFine (surfaceInput x ω)
  fine' : P2067.TreeFine (surfaceInput y ω')
  shape : marksHaveShape q u
  shape' : marksHaveShape q' (w₀,l')
  /-- different marks of the chart have different places -/
  apart : ∀ k k' lo hi lo' hi', Band q k lo hi → Band q k' lo' hi' → mosaicTime u (.mark lo hi k) = mosaicTime u (.mark lo' hi' k') → k = k'

/-- The steps f of x and g of y (for all seeds) belong to one cut of the pair, at the time s of x. -/
def Twin (x : RawSurfaceData Ω) (y : RawSurfaceData Ω') (ω : Ω) (u : MosaicMarks) (q : MosaicRequests) (ω' : Ω') (l' : List ℕ) (w₀ : Seeds) (q' : MosaicRequests)
    (φ : S12.Address → S12.Address) (b : S12.Address) (θ : ℝ≥0 ≃o ℝ≥0) (K : Set ℕ) (s : ℝ≥0) (f : ℕ → ℕ) (g : Seeds → ℕ → ℕ) : Kind → Prop
  | .start => s = 0 ∧ (∀ᶠ j in atTop, f j = 0) ∧ ∀ w, ∀ᶠ j in atTop, g w j = 0
  | .mark k => ∃ lo hi lo' hi', Band q k lo hi ∧ Band q' k lo' hi' ∧ (s : ℝ) = mosaicTime u (.mark lo hi k) ∧ 0 < s ∧ (∀ n l, ¬BornAt (surfaceInput x ω) b n l s) ∧
      mosaicTime (w₀,l') (.mark lo' hi' k) = θ s ∧ (∀ᶠ j in atTop, f j = ⌊T x.primary j * mosaicTime u (.mark lo hi k)⌋₊) ∧
      ∀ w, ∀ᶠ j in atTop, g w j = ⌊T y.primary j * mosaicTime (mix K w₀ w,l') (.mark lo' hi' k)⌋₊
  | .kid n c => ∃ n' l I I', BornAt (surfaceInput x ω) b n l s ∧ φ (kid b n) = kid (φ b) n' ∧
      At x.primary ω b (nd (surfaceInput x ω) b) I s ∧ At y.primary ω' (φ b) (nd (surfaceInput y ω') (φ b)) I' (θ s) ∧ (∀ᶠ j in atTop, f j = I j + c) ∧ ∀ w, ∀ᶠ j in atTop, g w j = I' j + c

variable {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'} {ω : Ω} {u : MosaicMarks} {q : MosaicRequests} {ω' : Ω'} {l' : List ℕ} {w₀ : Seeds} {q' : MosaicRequests}
  {φ : S12.Address → S12.Address} {b : S12.Address} {θ : ℝ≥0 ≃o ℝ≥0} {K : Set ℕ}

theorem floor_limit {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) {s : ℝ} (hs : 0 ≤ s) : Tendsto (fun j => (⌊T j * s⌋₊ : ℝ) / T j) atTop (𝓝 s) := by
  have := (tendsto_nat_floor_mul_div_atTop (R := ℝ) hs).comp hT
  exact this.congr fun j => by simp [mul_comm]

theorem shift_limit {T : ℕ → ℝ} (hT : Tendsto T atTop atTop) {I : ℕ → ℕ} {s : ℝ} (h : Tendsto (fun j => (I j : ℝ) / T j) atTop (𝓝 s)) (c : ℕ) : Tendsto (fun j => ((I j + c : ℕ) : ℝ) / T j) atTop (𝓝 s) := by
  have := h.add ((tendsto_const_nhds (x := (c:ℝ))).div_atTop hT)
  rw [add_zero] at this
  exact this.congr fun j => by push_cast; ring

theorem node_eq (S : P1860.Fit x ω) (b : S12.Address) : (x.primary.limit ω).tree b = .inr (nd (surfaceInput x ω) b) := (P2066.facts_of S).tree.node b

theorem Twin.limit (P : Pair x y ω u q ω' l' w₀ q' φ b θ) {κ : Kind} {s f g} (h : Twin x y ω u q ω' l' w₀ q' φ b θ K s f g κ) : Tendsto (fun j => (f j : ℝ) / T x.primary j) atTop (𝓝 (s : ℝ)) := by
  have hb := P.fit.sam.fine.base
  have hT := P1153.T_atTop hb.scale
  cases κ with
  | start =>
    obtain ⟨rfl,h1,-⟩ := h
    exact tendsto_const_nhds.congr' (h1.mono fun j hj => by simp [hj])
  | mark k =>
    obtain ⟨lo,hi,lo',hi',-,-,h1,h2,-,-,h3,-⟩ := h
    rw [← h1] at h3
    exact (floor_limit hT s.2).congr' (h3.mono fun j hj => by simp only [hj]; rfl)
  | kid n c =>
    obtain ⟨n',l,I,I',-,-,h1,-,h2,-⟩ := h
    exact (shift_limit hT (P1374.at_tendsto hb (node_eq P.fit b) h1) c).congr' (h2.mono fun j hj => by simp only [hj])

theorem mix_continuous (K : Set ℕ) (w₀ : Seeds) : Continuous (mix K w₀) := by
  refine continuous_pi fun key => ?_
  unfold mix
  split_ifs
  · exact continuous_const
  · exact continuous_apply key

theorem mix_self (K : Set ℕ) (w₀ : Seeds) : mix K w₀ w₀ = w₀ := by
  funext key; unfold mix; split_ifs <;> rfl

theorem time_continuous (K : Set ℕ) (w₀ : Seeds) (l' : List ℕ) (t : MosaicTime) : Continuous fun w => mosaicTime (mix K w₀ w,l') t := by
  cases t with
  | mark lo hi k => exact continuous_const.add (continuous_const.mul ((continuous_apply _).comp (mix_continuous K w₀)))
  | _ => exact continuous_const

theorem Twin.limit' (P : Pair x y ω u q ω' l' w₀ q' φ b θ) {κ : Kind} {s f g} (h : Twin x y ω u q ω' l' w₀ q' φ b θ K s f g κ) :
    ∃ t : Seeds → ℝ, ContinuousAt t w₀ ∧ t w₀ = θ s ∧ ∀ᶠ w in 𝓝 w₀, Tendsto (fun j => (g w j : ℝ) / T y.primary j) atTop (𝓝 (t w)) := by
  have hb := P.fit'.sam.fine.base
  have hT := P1153.T_atTop hb.scale
  cases κ with
  | start =>
    obtain ⟨rfl,-,h1⟩ := h
    refine ⟨fun _ => 0,continuousAt_const,?_,.of_forall fun w => tendsto_const_nhds.congr' ((h1 w).mono fun j hj => by simp [hj])⟩
    rw [show θ 0 = 0 from map_bot θ]; rfl
  | mark k =>
    obtain ⟨lo,hi,lo',hi',-,-,-,h2,-,h1,-,h3⟩ := h
    have hc := time_continuous K w₀ l' (.mark lo' hi' k)
    have h0 : mosaicTime (mix K w₀ w₀,l') (.mark lo' hi' k) = θ s := by rw [mix_self]; exact h1
    have hp : (0:ℝ) < θ s := by
      have : θ 0 < θ s := θ.strictMono h2
      rw [show θ 0 = 0 from map_bot θ] at this
      exact_mod_cast this
    refine ⟨_,hc.continuousAt,h0,?_⟩
    filter_upwards [hc.continuousAt.eventually_const_lt (show (0:ℝ) < mosaicTime (mix K w₀ w₀,l') (.mark lo' hi' k) by rw [h0]; exact hp)] with w hw
    exact (floor_limit hT hw.le).congr' ((h3 w).mono fun j hj => by simp only [hj])
  | kid n c =>
    obtain ⟨n',l,I,I',-,-,-,h1,-,h2⟩ := h
    exact ⟨fun _ => θ s,continuousAt_const,rfl,.of_forall fun w => (shift_limit hT (P1374.at_tendsto hb (node_eq P.fit' (φ b)) h1) c).congr' ((h2 w).mono fun j hj => by simp only [hj])⟩

/-- Equal times belong to one mark or to one birth. -/
theorem Twin.same (P : Pair x y ω u q ω' l' w₀ q' φ b θ) {κ₁ κ₂ : Kind} {s f₁ g₁ f₂ g₂} (h₁ : Twin x y ω u q ω' l' w₀ q' φ b θ K s f₁ g₁ κ₁) (h₂ : Twin x y ω u q ω' l' w₀ q' φ b θ K s f₂ g₂ κ₂) : κ₁.Same κ₂ := by
  have born : ∀ {n l}, BornAt (surfaceInput x ω) b n l s → 0 < s := fun ⟨_,_,_,_,_,h,_⟩ => h
  cases κ₁ with
  | start =>
    obtain ⟨rfl,-⟩ := h₁
    cases κ₂ with
    | start => trivial
    | mark k => obtain ⟨_,_,_,_,_,_,_,h,_⟩ := h₂; exact absurd h (lt_irrefl _)
    | kid n c => obtain ⟨_,_,_,_,h,_⟩ := h₂; exact absurd (born h) (lt_irrefl _)
  | mark k =>
    obtain ⟨lo,hi,_,_,a1,_,a2,a3,a4,_⟩ := h₁
    cases κ₂ with
    | start => obtain ⟨rfl,-⟩ := h₂; exact absurd a3 (lt_irrefl _)
    | mark k' =>
      obtain ⟨lo',hi',_,_,b1,_,b2,_⟩ := h₂
      exact P.apart _ _ _ _ _ _ a1 b1 (a2.symm.trans b2)
    | kid n c => obtain ⟨_,_,_,_,h,_⟩ := h₂; exact absurd h (a4 _ _)
  | kid n c =>
    obtain ⟨_,l,_,_,a1,_⟩ := h₁
    cases κ₂ with
    | start => obtain ⟨rfl,-⟩ := h₂; exact absurd (born a1) (lt_irrefl _)
    | mark k => obtain ⟨_,_,_,_,_,_,_,_,h,_⟩ := h₂; exact absurd a1 (h _ _)
    | kid n' c' => obtain ⟨_,l',_,_,b1,_⟩ := h₂; exact P.fine.apart _ _ _ _ _ _ a1 b1

/-- Cuts at equal times differ by the kinds only, in x and in y. -/
theorem Twin.tied (P : Pair x y ω u q ω' l' w₀ q' φ b θ) {κ₁ κ₂ : Kind} {s f₁ g₁ f₂ g₂} (h₁ : Twin x y ω u q ω' l' w₀ q' φ b θ K s f₁ g₁ κ₁) (h₂ : Twin x y ω u q ω' l' w₀ q' φ b θ K s f₂ g₂ κ₂) :
    (∀ᶠ j in atTop, (f₁ j ≤ f₂ j ↔ κ₁.off ≤ κ₂.off)) ∧ ∀ w, ∀ᶠ j in atTop, (g₁ w j ≤ g₂ w j ↔ κ₁.off ≤ κ₂.off) := by
  have hs := Twin.same P h₁ h₂
  cases κ₁ <;> cases κ₂ <;> try exact hs.elim
  · obtain ⟨-,a1,a2⟩ := h₁
    obtain ⟨-,b1,b2⟩ := h₂
    refine ⟨?_,fun w => ?_⟩
    · filter_upwards [a1,b1] with j h h'; rw [h,h']; rfl
    · filter_upwards [a2 w,b2 w] with j h h'; rw [h,h']; rfl
  · obtain rfl : _ = _ := hs
    obtain ⟨lo,hi,lo',hi',a1,a2,-,-,-,-,a3,a4⟩ := h₁
    obtain ⟨_,_,_,_,b1,b2,-,-,-,-,b3,b4⟩ := h₂
    obtain ⟨rfl,rfl⟩ := band_one P.shape a1 b1
    obtain ⟨rfl,rfl⟩ := band_one P.shape' a2 b2
    refine ⟨?_,fun w => ?_⟩
    · filter_upwards [a3,b3] with j h h'; rw [h,h']; simp [Kind.off]
    · filter_upwards [a4 w,b4 w] with j h h'; rw [h,h']; simp [Kind.off]
  · obtain rfl : _ = _ := hs
    obtain ⟨n',_,I,I',-,-,a1,a2,a3,a4⟩ := h₁
    obtain ⟨n'',_,J,J',-,-,b1,b2,b3,b4⟩ := h₂
    have e := a1.same P.fit.sam.fine.base (node_eq P.fit b) b1
    have e' := a2.same P.fit'.sam.fine.base (node_eq P.fit' _) b2
    refine ⟨?_,fun w => ?_⟩
    · filter_upwards [a3,b3,e] with j h h' h''; rw [h,h',h'']; simp [Kind.off]
    · filter_upwards [a4 w,b4 w,e'] with j h h' h''; rw [h,h',h'']; simp [Kind.off]

/-- **The order of two cuts.** -/
theorem Twin.order (P : Pair x y ω u q ω' l' w₀ q' φ b θ) {κ₁ κ₂ : Kind} {s₁ s₂ f₁ g₁ f₂ g₂} (h₁ : Twin x y ω u q ω' l' w₀ q' φ b θ K s₁ f₁ g₁ κ₁)
    (h₂ : Twin x y ω u q ω' l' w₀ q' φ b θ K s₂ f₂ g₂ κ₂) : ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop, (f₁ j ≤ f₂ j ↔ g₁ w j ≤ g₂ w j) := by
  have hb := P.fit.sam.fine.base
  have hb' := P.fit'.sam.fine.base
  obtain ⟨t₁,c₁,e₁,l₁⟩ := Twin.limit' P h₁
  obtain ⟨t₂,c₂,e₂,l₂⟩ := Twin.limit' P h₂
  rcases lt_trichotomy s₁ s₂ with h | rfl | h
  · have h' : t₁ w₀ < t₂ w₀ := by rw [e₁,e₂]; exact_mod_cast θ.strictMono h
    filter_upwards [l₁,l₂,c₁.eventually_lt c₂ h'] with w a1 a2 a3
    filter_upwards [P1374.lt_ev hb tendsto_id (Twin.limit P h₁) (Twin.limit P h₂) (by exact_mod_cast h),P1374.lt_ev hb' tendsto_id a1 a2 a3] with j b1 b2
    exact iff_of_true b1.le b2.le
  · obtain ⟨a1,a2⟩ := Twin.tied P h₁ h₂
    refine .of_forall fun w => ?_
    filter_upwards [a1,a2 w] with j b1 b2 using b1.trans b2.symm
  · have h' : t₂ w₀ < t₁ w₀ := by rw [e₁,e₂]; exact_mod_cast θ.strictMono h
    filter_upwards [l₁,l₂,c₂.eventually_lt c₁ h'] with w a1 a2 a3
    filter_upwards [P1374.lt_ev hb tendsto_id (Twin.limit P h₂) (Twin.limit P h₁) (by exact_mod_cast h),P1374.lt_ev hb' tendsto_id a2 a1 a3] with j b1 b2
    exact iff_of_false (not_le.2 b1) (not_le.2 b2)
end
end CriticalFK.P2110
