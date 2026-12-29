import CriticalFK.P1738Pieces
import CriticalFK.P1682Final

/-! P1738: **the slices of one ring**, at one admissible sample: if every mark has the coefficient 0 and no slice with a coefficient ≠ 0 stops at the end of the
ring, then there is no slice with a coefficient ≠ 0. Take the slice which stops last: its mark is used by no other slice. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1738
open I01 S08 P965 P1645 P1681 P1682

variable {x : PalmSample} {P : ℝ} {h : ℕ} {m : MosaicMarks}

/-- What an item contributes to the coefficient of a mark. -/
def markOf (h k : ℕ) (q : ℤ × Item) : ℤ := match q.2 with
  | .ring i => match (mosaicRequests h)[i]? with
    | some (.chunk _ _ t u) | some (.central t u) => q.1 * sliceCoeff k t u
    | _ => 0
  | _ => 0

theorem markCoeff_eq (l : List (ℤ × Item)) (k : ℕ) : markCoeff h l k = (l.map (markOf h k)).sum := rfl

theorem markOf_slice {k i : ℕ} {r t u} (hr : (mosaicRequests h)[i]? = some r) (hs : SliceOf r t u) (e : ℤ) : markOf h k (e, .ring i) = e * sliceCoeff k t u := by
  rcases hs with ⟨n, ε, rfl⟩ | rfl <;> simp only [markOf, hr]

theorem markOf_other {k : ℕ} {q : ℤ × Item} (hq : ¬ ∃ i r t u, q.2 = .ring i ∧ (mosaicRequests h)[i]? = some r ∧ SliceOf r t u) : markOf h k q = 0 := by
  obtain ⟨e, y⟩ := q
  cases y with
  | ring i =>
    simp only [markOf]
    split
    · rename_i n ε t u hr; exact absurd ⟨i, _, t, u, rfl, hr, .inl ⟨n, ε, rfl⟩⟩ hq
    · rename_i t u hr; exact absurd ⟨i, _, t, u, rfl, hr, .inr rfl⟩ hq
    · rfl
  | _ => rfl

theorem slice_unique {r t u t' u'} (h1 : SliceOf r t u) (h2 : SliceOf r t' u') : t = t' ∧ u = u' := by
  rcases h1 with ⟨n, ε, rfl⟩ | rfl <;> rcases h2 with ⟨n', ε', h2⟩ | h2 <;> cases h2 <;> exact ⟨rfl, rfl⟩

theorem slice_times {r t u} (h1 : SliceOf r t u) : r.times = [t, u] := by rcases h1 with ⟨n, ε, rfl⟩ | rfl <;> rfl

theorem slice_cuts {r t u} (h1 : SliceOf r t u) : Cuts r := by
  rcases h1 with ⟨n, ε, rfl⟩ | rfl
  exacts [.inr ⟨n, ε, t, u, rfl⟩, .inl ⟨t, u, rfl⟩]

/-- Two names of one mark on one axis are one cut. -/
theorem same_mark (H : MarksSeparate (mosaicRequests h) m) {i i' : ℕ} {r r' t u t' u'} (hr : (mosaicRequests h)[i]? = some r) (hs : SliceOf r t u)
    (hr' : (mosaicRequests h)[i']? = some r') (hs' : SliceOf r' t' u') {lo hi lo' hi' k} (h1 : .mark lo hi k ∈ [t, u]) (h2 : .mark lo' hi' k ∈ [t', u']) :
    markAxis (m.2[i]?.getD 0) r = markAxis (m.2[i']?.getD 0) r' ∧ (.mark lo hi k : MosaicTime) = .mark lo' hi' k ∧
      ∀ s, cut x P h m i s = cut x P h m i' s := by
  obtain ⟨rfl, rfl, hax⟩ := H _ _ r r' hr hr' lo hi lo' hi' k (by rw [slice_times hs]; exact h1) (by rw [slice_times hs']; exact h2)
  refine ⟨hax, rfl, fun s => ?_⟩
  unfold cut
  rw [(ringNum_axis hr hr' (slice_cuts hs) hax false .start).1]

/-- **The slices of one ring.** -/
theorem marks_zero (hadm : finiteMosaicAdmissible x P h m) {l : List (ℤ × Item)} (hl : (l.map Prod.snd).Nodup) (hk : ∀ k, markCoeff h l k = 0)
    (α : ℕ × S12.Address × ℚ × ℕ)
    (hstop : ∀ (e : ℤ) (i : ℕ) r t u, (e, Item.ring i) ∈ l → (mosaicRequests h)[i]? = some r → SliceOf r t u → markAxis (m.2[i]?.getD 0) r = α → e ≠ 0 → u ≠ .stop) :
    ∀ (e : ℤ) (i : ℕ) r t u, (e, Item.ring i) ∈ l → (mosaicRequests h)[i]? = some r → SliceOf r t u → markAxis (m.2[i]?.getD 0) r = α → e = 0 := by
  have A := P865.fine_of hadm
  intro e₁ i₁ r₁ t₁ u₁ hm₁ hr₁ hs₁ hα₁
  by_contra he₁
  let stopOf : ℤ × Item → ℕ := fun q => match q.2 with
    | .ring i => match (mosaicRequests h)[i]? with
      | some r => (readMosaicPiece x P (mosaicRequests h) m i r).outerStop
      | none => 0
    | _ => 0
  let I : Finset (ℤ × Item) := l.toFinset.filter fun q => q.1 ≠ 0 ∧ ∃ i r t u, q.2 = .ring i ∧ (mosaicRequests h)[i]? = some r ∧ SliceOf r t u ∧
    markAxis (m.2[i]?.getD 0) r = α
  obtain ⟨q₀, hq₀, hmax⟩ := I.exists_max_image stopOf ⟨(e₁, .ring i₁), by simp only [I, Finset.mem_filter, List.mem_toFinset]; exact ⟨hm₁, he₁, i₁, r₁, t₁, u₁, rfl, hr₁, hs₁, hα₁⟩⟩
  obtain ⟨hm₀, he₀, i, r, t, u, e0, hr, hs, hα⟩ := Finset.mem_filter.1 hq₀
  obtain ⟨e, y⟩ := q₀
  obtain rfl : y = .ring i := e0
  have hm₀ : (e, Item.ring i) ∈ l := List.mem_toFinset.1 hm₀
  have stop_eq : ∀ (e : ℤ) {i r t u}, (mosaicRequests h)[i]? = some r → SliceOf r t u → stopOf (e, .ring i) = cut x P h m i u := fun e i r t u hr hs => by
    simp only [stopOf, hr]; exact (slice_cut A hr hs).2.1
  obtain ⟨-, -, hlt, -⟩ := slice_cut A hr hs
  obtain ⟨-, hu | ⟨lo, hi, k, rfl⟩⟩ := slice_ends A hr hs
  · exact hstop e i r t u hm₀ hr hs hα he₀ hu
  have self : sliceCoeff k t (.mark lo hi k) = 1 := by
    unfold sliceCoeff
    rw [ite_eq_left ⟨lo, hi, rfl⟩, ite_eq_right, sub_zero]
    rintro ⟨lo', hi', rfl⟩
    have := (same_mark (x := x) (P := P) hadm.1.2.2 hr hs hr hs (lo := lo') (hi := hi') (k := k) (by simp) (lo' := lo) (hi' := hi) (by simp)).2.1
    rw [this] at hlt; exact lt_irrefl _ hlt
  have key : ∀ q ∈ l, markOf h k q = if q.2 = .ring i then q.1 else 0 := by
    rintro ⟨e', y'⟩ hq
    by_cases hy : y' = .ring i
    · subst hy
      rw [markOf_slice hr hs, self, ite_eq_left rfl, mul_one]
    rw [ite_eq_right hy]
    by_cases hsl : ∃ i r t u, y' = .ring i ∧ (mosaicRequests h)[i]? = some r ∧ SliceOf r t u
    swap
    · exact markOf_other hsl
    obtain ⟨i', r', t', u', rfl, hr', hs'⟩ := hsl
    have hne : i ≠ i' := fun e => hy (by rw [e])
    rw [markOf_slice hr' hs']
    by_cases he' : e' = 0
    · rw [he', zero_mul]
    have hlt' := (slice_cut A hr' hs').2.2.1
    suffices h0 : sliceCoeff k t' u' = 0 by rw [h0, mul_zero]
    have both : ∀ lo' hi', (.mark lo' hi' k : MosaicTime) ∈ [t', u'] → (.mark lo hi k : MosaicTime) = .mark lo' hi' k ∧
        cut x P h m i' u' ≤ cut x P h m i (.mark lo hi k) ∧ (cut x P h m i' u' ≤ cut x P h m i t ∨ cut x P h m i (.mark lo hi k) ≤ cut x P h m i' t') ∧
          ∀ s, cut x P h m i s = cut x P h m i' s := fun lo' hi' ht' => by
      obtain ⟨hax, e1, e2⟩ := same_mark (x := x) (P := P) hadm.1.2.2 hr hs hr' hs' (lo := lo) (hi := hi) (k := k) (by simp) ht'
      refine ⟨e1, ?_, (slice_apart A hr hr' hs hs' hne hax).symm, e2⟩
      have := hmax (e', .ring i') (by simp only [I, Finset.mem_filter, List.mem_toFinset]; exact ⟨hq, he', i', r', t', u', rfl, hr', hs', hax ▸ hα⟩)
      rwa [stop_eq e' hr' hs', stop_eq e hr hs] at this
    unfold sliceCoeff
    rw [ite_eq_right, ite_eq_right, sub_zero]
    · rintro ⟨lo', hi', rfl⟩
      obtain ⟨e1, h1, h2, h3⟩ := both lo' hi' (by simp)
      cases e1
      have a2 := h3 u'; have a3 := h3 (.mark lo hi k); omega
    · rintro ⟨lo', hi', rfl⟩
      obtain ⟨e1, h1, h2, h3⟩ := both lo' hi' (by simp)
      cases e1
      have a2 := h3 t'; have a3 := h3 (.mark lo hi k); omega
  have h1 := hk k
  rw [markCoeff_eq, List.map_congr_left key] at h1
  exact he₀ ((sum_one hl hm₀ fun z => z).symm.trans h1)

/-- **The central ring.** -/
theorem central_zero (hadm : finiteMosaicAdmissible x P h m) {l : List (ℤ × Item)} (hl : (l.map Prod.snd).Nodup) (hk : ∀ k, markCoeff h l k = 0)
    (h0 : loopCoeff h l = 0) : ∀ q ∈ l, q.2.Central h → q.1 = 0 := by
  have A := P865.fine_of hadm
  rintro ⟨e, y⟩ hq hc
  cases y with
  | ring i =>
    obtain ⟨t, u, hr⟩ := hc
    refine marks_zero hadm hl hk (2, [], 0, 0) (fun e i r t u hm hr hs hα he hu => he ?_) e i _ t u hq hr (.inr rfl) rfl
    subst hu
    have hr : (mosaicRequests h)[i]? = some (.central t .stop) := by
      rcases hs with ⟨n, ε, rfl⟩ | rfl
      · simp [markAxis] at hα
      · exact hr
    have key : ∀ q ∈ l, (match q.2 with
        | .ring i => match (mosaicRequests h)[i]? with
          | some (.central t u) => q.1 * stopCoeff t u
          | _ => 0
        | _ => 0) = if q.2 = .ring i then q.1 else 0 := by
      rintro ⟨e', y'⟩ hq'
      cases y' with
      | ring i' =>
        by_cases hi : i' = i
        · subst hi
          simp only [hr, ite_true, stopCoeff, ite_eq_right (slice_ends A hr (.inr rfl)).1, sub_zero, mul_one]
        · rw [ite_eq_right fun e => hi (by injection e)]
          simp only
          split
          · rename_i t' u' hr'
            have h1 := slice_apart A hr hr' (.inr rfl) (.inr rfl) (Ne.symm hi) rfl
            have h2 := (slice_cut A hr' (.inr rfl)).2.2.1
            have h3 := (slice_cut A hr (.inr rfl)).2.2.1
            have h4 := cut_top A hr' (.inr rfl)
            have h5 : ringLen x P h m i' = ringLen x P h m i := by rw [ringLen_central hr, ringLen_central hr']
            have h6 : u' ≠ .stop := by
              rintro rfl
              rw [cut_stop] at h1 h2 h3; rw [cut_stop] at h1; omega
            simp only [stopCoeff, ite_eq_right h6, ite_eq_right (slice_ends A hr' (.inr rfl)).1, sub_self, mul_zero]
          · rfl
      | _ => simp
    have h1 : loopCoeff h l = _ := congrArg List.sum (List.map_congr_left key)
    exact (sum_one hl hm fun z => z).symm.trans (h1.symm.trans h0)
  | _ => exact hc.elim

end CriticalFK.P1738
#print axioms CriticalFK.P1738.central_zero
