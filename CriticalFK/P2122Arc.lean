import CriticalFK.P2122Read

/-! P2122: the arc of the old slots behind a window, and the places of the labels in front of it. No limits. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P2122
open I01 S08 P965 P656 P1192 F14

variable {c : FiniteChartCode} {x : PalmSample} {P : ℝ} {m : MosaicMarks} {d : FanCaller (ST1.representative x.2.1.1.1)}

/-- The discrete part of `PointNear`: pool, and one arc of eligible slots. -/
structure ArcAt (x : PalmSample) (o : S12.Address) (d : FanCaller (ST1.representative x.2.1.1.1)) (B : List ℕ) (lo n st : ℕ) : Prop where
  pool : ∃ D, mosaicCaller x o = some D ∧ D.fresh = true ∧ D.poolKey = d.poolKey ∧ D.originalRim = d.originalRim
  rim : lo + n ≤ d.originalRim.length
  len : st + n ≤ B.length
  elig : ∀ i a, 0 < i → B[i]? = some a → (a ∈ d.eligible ↔ st ≤ i ∧ i < st + n)
  idx : ∀ i a, i < n → B[st + i]? = some a → d.originalRim.idxOf a = lo + i

/-- **The arc behind the window.** -/
theorem arc_after {o B B' lo n st a b u w T} (W : Window x d B B' a b u w T) (hd : P656.CallerValid d) (A : ArcAt x o d B lo n st)
    (hlt : max st (a+1) < min (st+n) (B.length-b)) :
    ArcAt x o d B' (lo + (max st (a+1) - st)) (min (st+n) (B.length-b) - max st (a+1)) (max st (a+1) - a + u) := by
  obtain ⟨hT1,hT2⟩ := W.before
  have hl := W.len
  have h1 := A.len; have h2 := A.rim
  have m1 := le_max_left st (a+1); have m2 := le_max_right st (a+1)
  have m3 := min_le_left (st+n) (B.length-b); have m4 := min_le_right (st+n) (B.length-b)
  have mx := max_choice st (a+1); have mn := min_choice (st+n) (B.length-b)
  set L := max st (a+1); set H := min (st+n) (B.length-b)
  have back : ∀ i', u < i' → i' + w < B'.length → B'[i']? = B[i' + a - u]? := fun i' q1 q2 => by
    have := W.old (i' + a - u) (by omega) (by omega)
    rwa [show i' + a - u - a + u = i' by omega] at this
  refine ⟨A.pool,by omega,by omega,fun i e hi he => ?_,fun i e hi he => ?_⟩
  · by_cases hm : u < i ∧ i + w < B'.length
    · rw [back i hm.1 hm.2] at he
      rw [A.elig _ e (by omega) he]
      omega
    · have := W.new i e hi (by omega) he
      refine iff_of_false (fun q => this (hd.2.1 e q)) (by omega)
  · rw [back _ (by omega) (by omega)] at he
    have := A.idx (L - st + i) e (by omega) (by rw [← he]; congr 1; omega)
    rw [this]; omega

/-- The number of a label on the old rim. -/
theorem label_value {o D} (h : mosaicCaller x o = some D) (k : ℕ) :
    birthMarkValue x (o,k+1) = (((D.targetAt x.2.1 k).map fun t => D.originalRim.idxOf t).getD 0 : ℕ) := by
  simp only [birthMarkValue, h]

theorem poolLabel_eq {o D} (h : mosaicCaller x o = some D) (k : ℕ) :
    poolLabel x o k = (birthMarkValue x (o,k+1) : ℝ) / D.originalRim.length := by
  rw [label_value h, poolLabel, h]
  simp only [labelIn, Option.map_some, Option.getD_some, rimPlace]
  cases D.targetAt x.2.1 k <;> simp

theorem targetAt_same {D : FanCaller (ST1.representative x.2.1.1.1)} (h1 : D.poolKey = d.poolKey)
    (h2 : D.originalRim = d.originalRim) (k : ℕ) : D.targetAt x.2.1 k = d.targetAt x.2.1 k := by
  obtain ⟨_,_,_,_,_,_,_⟩ := D
  obtain ⟨_,_,_,_,_,_,_⟩ := d
  subst h1 h2
  rfl

/-- **The place of a label inside of the arc.** -/
theorem spot_of_label {t o B B' T lo n st} (W : PieceWindow c t x P m d B B' T) (A : ArcAt x o d B lo n st) {k r : ℕ}
    (hr : birthMarkValue x (o,k+1) = r) (h1 : lo < r) (h2 : r < lo + n) : spotAt c t k x P m = some (st + (r - lo)) := by
  obtain ⟨D,hD,-,p1,p2⟩ := A.pool
  rw [label_value hD, targetAt_same p1 p2, p2] at hr
  cases hs : d.targetAt x.2.1 k with
  | none => rw [hs] at hr; simp at hr; omega
  | some s =>
    rw [hs] at hr
    have hr' : d.originalRim.idxOf s = r := by simpa using hr
    have hlen := A.len
    obtain ⟨e,he⟩ : ∃ e, B[st + (r-lo)]? = some e := ⟨_,List.getElem?_eq_getElem (by omega)⟩
    have h3 := A.idx (r-lo) e (by omega) he
    have h4 := A.rim
    have he' : e = s := by
      have q1 : d.originalRim.idxOf e < d.originalRim.length := by omega
      have q2 : d.originalRim.idxOf s < d.originalRim.length := by omega
      have := List.getElem_idxOf q1
      rw [← this, ← List.getElem_idxOf q2]
      congr 1; omega
    subst he'
    exact W.spot hs ((A.elig _ e (by omega) he).2 (by omega)) he

theorem gap_of_spot {t k i : ℕ} {σ : Side} (h : spotAt c t k x P m = some i) :
    gapAt c t k σ x P m = |(i:ℝ) - edgeAt c t σ x P m| / P := by simp [gapAt, h]

theorem PieceWindow.length {t B B' T} (W : PieceWindow c t x P m d B B' T) : lengthAt c t x P m = B.length := by
  simp [lengthAt, W.before]

end CriticalFK.P2122
