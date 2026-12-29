import CriticalFK.P2110Order
import CriticalFK.P2110Cells
import CriticalFK.P2110Arcs

/-! P2110, part 12: ends of slices (`Slot`): the places in x and in y at the exact cut, and their order near it (`Slot.order`); the places in y are read from the arcs (`arc_place`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2110
open I01 P1995 P598 P2067

/-- The end b of the slice of a request. -/
def cutOf : MosaicRequest → Bool → MosaicTime
  | .chunk _ _ t t', b | .central t t', b => if b then t' else t
  | _, b => if b then .stop else .start

/-- The cut t of x at the fraction c of a ring, and its partner t' in y at the fraction g c. -/
def Slot (q : MosaicRequests) (u : MosaicMarks) (q' : MosaicRequests) (u' : MosaicMarks) (g : ℝ → ℝ) (c : ℝ) (t t' : MosaicTime) : Prop :=
  (t = .start ∧ t' = .start ∧ c = 0) ∨ (t = .stop ∧ t' = .stop ∧ c = 1) ∨
  ∃ lo hi lo' hi' k, t = .mark lo hi k ∧ t' = .mark lo' hi' k ∧ Band q k lo hi ∧ Band q' k lo' hi' ∧ c = mosaicTime u t ∧ mosaicTime u' t' = g c ∧ 0 < c ∧ c < 1

/-- A change of the fractions of a ring. -/
structure Change (g : ℝ → ℝ) : Prop where
  zero : g 0 = 0
  one : g 1 = 1
  mono : StrictMonoOn g (Icc 0 1)

theorem floor_lt {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) {α β : ℝ} (hβ : 0 < β) (h : α < β) : ∀ᶠ j in atTop, ⌊(N j : ℝ) * α⌋₊ < ⌊(N j : ℝ) * β⌋₊ := by
  have h1 : max α 0 < β := max_lt h hβ
  have h2 : Tendsto (fun j => (N j : ℝ) * (β - max α 0)) atTop atTop := (tendsto_natCast_atTop_atTop.comp hN).atTop_mul_const (sub_pos.2 h1)
  filter_upwards [h2.eventually_ge_atTop 1] with j hj
  have h3 : ⌊(N j : ℝ) * α⌋₊ ≤ ⌊(N j : ℝ) * max α 0⌋₊ := Nat.floor_le_floor (mul_le_mul_of_nonneg_left (le_max_left _ _) (Nat.cast_nonneg _))
  refine h3.trans_lt (Nat.lt_of_succ_le (Nat.le_floor ?_))
  have := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (α := ℝ) (N j)) (le_max_right α 0))
  push_cast
  nlinarith

variable {q q' : MosaicRequests} {u : MosaicMarks} {l' : List ℕ} {w₀ : Seeds} {g : ℝ → ℝ} {K : Set ℕ}

theorem Slot.mem {u' c t t'} (h : Slot q u q' u' g c t t') : c ∈ Icc (0:ℝ) 1 := by
  rcases h with ⟨-,-,rfl⟩ | ⟨-,-,rfl⟩ | ⟨_,_,_,_,_,-,-,-,-,-,-,h1,h2⟩
  · simp
  · simp
  · exact ⟨h1.le,h2.le⟩

theorem Slot.time {u' c t t'} (h : Slot q u q' u' g c t t') : mosaicTime u t = c := by
  rcases h with ⟨rfl,-,rfl⟩ | ⟨rfl,-,rfl⟩ | ⟨_,_,_,_,_,-,-,-,-,h1,-⟩
  · rfl
  · rfl
  · exact h1.symm

theorem Slot.time' {u' c t t'} (G : Change g) (h : Slot q u q' u' g c t t') : mosaicTime u' t' = g c := by
  rcases h with ⟨-,rfl,rfl⟩ | ⟨-,rfl,rfl⟩ | ⟨_,_,_,_,_,-,-,-,-,-,h1,-⟩
  · exact G.zero.symm
  · exact G.one.symm
  · exact h1

/-- Equal places are one cut. -/
theorem Slot.same (hs : marksHaveShape q u) (hs' : marksHaveShape q' (w₀,l')) (ap : ∀ k k' lo hi lo' hi', Band q k lo hi → Band q k' lo' hi' → mosaicTime u (.mark lo hi k) = mosaicTime u (.mark lo' hi' k') → k = k')
    {c t₁ t₁' t₂ t₂'} (h₁ : Slot q u q' (w₀,l') g c t₁ t₁') (h₂ : Slot q u q' (w₀,l') g c t₂ t₂') : t₁ = t₂ ∧ t₁' = t₂' := by
  rcases h₁ with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨lo,hi,lo',hi',k,rfl,rfl,b1,b2,e1,-,p1,p2⟩ <;> rcases h₂ with ⟨rfl,rfl,e⟩ | ⟨rfl,rfl,e⟩ | ⟨lo₂,hi₂,lo₂',hi₂',k₂,rfl,rfl,d1,d2,e2,-,r1,r2⟩
  · exact ⟨rfl,rfl⟩
  · norm_num at e
  · exact absurd r1 (lt_irrefl _)
  · norm_num at e
  · exact ⟨rfl,rfl⟩
  · exact absurd r2 (lt_irrefl _)
  · exact absurd p1 (by rw [e]; exact lt_irrefl _)
  · exact absurd p2 (by rw [e]; exact lt_irrefl _)
  · obtain rfl := ap _ _ _ _ _ _ b1 d1 (e1.symm.trans e2)
    obtain ⟨rfl,rfl⟩ := band_one hs b1 d1
    obtain ⟨rfl,rfl⟩ := band_one hs' b2 d2
    exact ⟨rfl,rfl⟩

/-- **The order of two ends of slices of one ring.** -/
theorem Slot.order (hs : marksHaveShape q u) (hs' : marksHaveShape q' (w₀,l')) (ap : ∀ k k' lo hi lo' hi', Band q k lo hi → Band q k' lo' hi' → mosaicTime u (.mark lo hi k) = mosaicTime u (.mark lo' hi' k') → k = k')
    (G : Change g) {c₁ c₂ t₁ t₁' t₂ t₂'} (h₁ : Slot q u q' (w₀,l') g c₁ t₁ t₁') (h₂ : Slot q u q' (w₀,l') g c₂ t₂ t₂') {N : ℕ → ℕ} {N' : Seeds → ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (hN' : ∀ w, Tendsto (N' w) atTop atTop) : ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop,
      (⌊(N j : ℝ) * mosaicTime u t₁⌋₊ ≤ ⌊(N j : ℝ) * mosaicTime u t₂⌋₊ ↔ ⌊(N' w j : ℝ) * mosaicTime (mix K w₀ w,l') t₁'⌋₊ ≤ ⌊(N' w j : ℝ) * mosaicTime (mix K w₀ w,l') t₂'⌋₊) := by
  have strict : ∀ {c₁ c₂ t₁ t₁' t₂ t₂'}, Slot q u q' (w₀,l') g c₁ t₁ t₁' → Slot q u q' (w₀,l') g c₂ t₂ t₂' → c₁ < c₂ → ∀ᶠ w in 𝓝 w₀, ∀ᶠ j in atTop,
      ⌊(N j : ℝ) * mosaicTime u t₁⌋₊ < ⌊(N j : ℝ) * mosaicTime u t₂⌋₊ ∧ ⌊(N' w j : ℝ) * mosaicTime (mix K w₀ w,l') t₁'⌋₊ < ⌊(N' w j : ℝ) * mosaicTime (mix K w₀ w,l') t₂'⌋₊ := by
    intro c₁ c₂ t₁ t₁' t₂ t₂' h₁ h₂ hc
    have p1 := h₁.mem
    have p2 := h₂.mem
    have a1 := (time_continuous K w₀ l' t₁').continuousAt (x := w₀)
    have a2 := (time_continuous K w₀ l' t₂').continuousAt (x := w₀)
    have e1 : mosaicTime (mix K w₀ w₀,l') t₁' = g c₁ := by rw [mix_self]; exact h₁.time' G
    have e2 : mosaicTime (mix K w₀ w₀,l') t₂' = g c₂ := by rw [mix_self]; exact h₂.time' G
    have g0 : 0 ≤ g c₁ := by rw [← G.zero]; exact G.mono.monotoneOn ⟨le_rfl,zero_le_one⟩ p1 p1.1
    have g1 : g c₁ < g c₂ := G.mono p1 p2 hc
    have b1 : ∀ᶠ w in 𝓝 w₀, 0 < mosaicTime (mix K w₀ w,l') t₂' := a2.eventually_const_lt ((g0.trans_lt g1).trans_eq e2.symm)
    have b2 := a1.eventually_lt a2 (e1.trans_lt (g1.trans_eq e2.symm))
    filter_upwards [b1,b2] with w d1 d2
    refine (floor_lt hN ?_ ?_).and (floor_lt (hN' w) d1 d2)
    · rw [h₂.time]; exact p1.1.trans_lt hc
    · rw [h₁.time,h₂.time]; exact hc
  rcases lt_trichotomy c₁ c₂ with h | rfl | h
  · exact (strict h₁ h₂ h).mono fun w hw => hw.mono fun j hj => iff_of_true hj.1.le hj.2.le
  · obtain ⟨rfl,rfl⟩ := Slot.same hs hs' ap h₁ h₂
    exact .of_forall fun w => .of_forall fun j => iff_of_true le_rfl le_rfl
  · exact (strict h₂ h₁ h).mono fun w hw => hw.mono fun j hj => iff_of_false (not_le.2 hj.1) (not_le.2 hj.2)

section
variable {Ω : Type} [MeasurableSpace Ω] {y : RawSurfaceData Ω} {ω : Ω} {m : MosaicMarks}

/-- **The places of y are read from the arc.** -/
theorem arc_place {mk} (hmk : Ringy mk) (hb : ∀ᶠ j in atTop, 0 < palmBlue (y.primary.finite j ω)) {h i : ℕ} {t t' : MosaicTime} (hr : (mosaicRequests h)[i]? = some (mk t t')) {ρ : ℝ → ST1.Sphere} (hO : Once ρ)
    (hread : ∀ h₁ t', (mosaicRequests h₁)[i]? = some (mk t t') → ∀ c c', RingCut m t c → RingCut m t' c' → c < c' → pieceAt y h₁ (ω,m) i = ρ '' Icc c c')
    {A B : ℝ} (hA : 0 ≤ A) (hAB : A < B) (hB : B ≤ 1) (ht : t = .start ∧ A = 0 ∨ ∃ lo hi k, t = .mark lo hi k) (ht' : t' = .stop ∧ B = 1 ∨ (∃ lo hi k, t' = .mark lo hi k) ∧ B < 1)
    (it : t.Interior m) (it' : t'.Interior m) (hp : pieceAt y h (ω,m) i = ρ '' Icc A B) : mosaicTime m t = A ∧ mosaicTime m t' = B := by
  have ne : pieceAt y h (ω,m) i ≠ ∅ := by rw [hp]; exact ((nonempty_Icc.2 hAB.le).image ρ).ne_empty
  have T1 : mosaicTime m t < 1 := by by_contra hn; exact ne (piece_empty hmk hb hr (.inr (not_lt.1 hn)))
  have T2 : mosaicTime m t < mosaicTime m t' := by by_contra hn; exact ne (piece_empty hmk hb hr (.inl (not_lt.1 hn)))
  have pos : ∀ {lo hi k}, (MosaicTime.mark lo hi k).Interior m → 0 < mosaicTime m (.mark lo hi k) := fun h => h.1.trans_lt h.2.2.1
  have C : RingCut m t (mosaicTime m t) := by
    rcases ht with ⟨rfl,-⟩ | ⟨lo,hi,k,rfl⟩
    · rfl
    · exact ⟨rfl,pos it,T1⟩
  have T0 : 0 ≤ mosaicTime m t := by
    rcases ht with ⟨rfl,-⟩ | ⟨lo,hi,k,rfl⟩
    · exact le_rfl
    · exact (pos it).le
  rcases ht' with ⟨rfl,rfl⟩ | ⟨⟨lo,hi,k,rfl⟩,hB1⟩
  · have := hread h _ hr _ 1 C rfl T1
    exact hO.arc T0 T1 le_rfl hA hAB le_rfl (this.symm.trans hp)
  · by_cases h1 : mosaicTime m (.mark lo hi k) < 1
    · have := hread h _ hr _ _ C ⟨rfl,pos it',h1⟩ T2
      exact hO.arc T0 T2 h1.le hA hAB hB (this.symm.trans hp)
    · exfalso
      have hlt : i < (mosaicRequests h).length := (List.getElem?_eq_some_iff.1 hr).1
      set q₁ := (mosaicRequests h).set i (mk t .stop) with hq
      have e1 : mosaicRequests (Encodable.encode q₁) = q₁ := by simp [mosaicRequests]
      have hr₁ : (mosaicRequests (Encodable.encode q₁))[i]? = some (mk t .stop) := by rw [e1, hq]; simp [hlt]
      have := hread _ _ hr₁ _ 1 C rfl T1
      rw [← piece_stop hmk hb hr hr₁ (not_lt.1 h1)] at this
      exact hB1.ne (hO.arc T0 T1 le_rfl hA hAB hB (this.symm.trans hp)).2.symm
end
end CriticalFK.P2110
