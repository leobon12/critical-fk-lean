import CriticalFK.P1338Main

/-! P1886, the part with probability. Along a line of callers, each cut off from the one before it by a designated bridge, the perimeters satisfy no
integer relation with small coefficients (`line_free`), and the perimeter at a later cut of the last caller satisfies none either, except if both
sides have their first length again (`cut_free`). Both hold at a good sample from some size on. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1886
open I01 S08 P799 P965 P1153 P1374 P1645 P1647 P872 P1680 P1338

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n a b : S12.Address} {h : ℕ}

/-- A combination of perimeters. -/
def rsum (x : PalmSample) (L : List S12.Address) (g : S12.Address → ℤ) : ℤ := (L.map fun a => g a * rimLen x a).sum

/-- `b` is cut off from `a` by a designated bridge, always on the same side. -/
structure Link (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (a b : S12.Address) : Prop where
  par : Parent p ω h m a b
  len : ∃ (i : ℕ) (r : MosaicRequest) (σ : F14.Side), (mosaicRequests h)[i]? = some r ∧ r.address = a ∧ r.isJump = true ∧
    ∀ᶠ j in atTop, rimLen (p.finite j ω) b = lowAt (fun j => p.finite j ω) p.scale h m a (.beforeJump i) (.beforeJump i) σ j -
      lowAt (fun j => p.finite j ω) p.scale h m a (.afterJump i) (.afterJump i) σ j - 2

/-- The last caller stands first. -/
inductive Line (P : S12.Address → S12.Address → Prop) : List S12.Address → Prop
  | one (a : S12.Address) : Line P [a]
  | cons {a b l} : Line P (a :: l) → P a b → Line P (b :: a :: l)

/-- Readings at `n` which are a multiple of its perimeter and a reading from above. -/
def Cls (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (y : Sq) : Prop :=
  KK p ω h m n y ∧ ∃ (e : ℤ) (u : Sq), Above p ω h m n u ∧ ∀ᶠ j in atTop, y j = e * rimLen (p.finite j ω) n + u j

theorem alg_link {A B x : ℝ} {k e d : ℤ} (hk : k ≠ 0) (hAB : A ≠ B) (h0 : e = d) (h1 : (if A = x then k else 0) + (if B = x then -k else 0) + e = d)
    (h2 : A ≠ 0 → k + (if x = A then e else 0) = if A = x then d else 0) (h3 : B ≠ 0 → -k + (if x = B then e else 0) = if B = x then d else 0) : False := by
  by_cases hA : A = x
  · subst hA
    simp only [ite_true, hAB.symm, ite_false] at h1; omega
  · by_cases hB : B = x
    · subst hB
      simp only [ite_true, hAB, ite_false] at h1; omega
    · by_cases h4 : A = 0
      · have := h3 fun h => hAB (h4.trans h.symm)
        simp only [hB, Ne.symm hB, ite_false] at this; omega
      · have := h2 h4; simp only [hA, Ne.symm hA, ite_false] at this; omega

theorem alg_cut {A x : ℝ} {e d : ℤ} (h1 : (if A = x then 1 else 0) + e = d) (h2 : A ≠ 0 → 1 + (if x = A then e else 0) = if A = x then d else 0) :
    (A = x ∧ 1 + e = d) ∨ (A = 0 ∧ e = d) := by
  by_cases hA : A = x
  · subst hA; simp only [ite_true] at h1; exact .inl ⟨rfl, h1⟩
  · by_cases h0 : A = 0
    · simp only [hA, ite_false] at h1; exact .inr ⟨h0, by omega⟩
    · have := h2 h0; simp only [hA, Ne.symm hA, ite_false] at this; omega

variable (G : Good p ω h m)
include G

theorem above_add {y y' : Sq} (H : Above p ω h m n y) (H' : Above p ω h m n y') : Above p ω h m n fun j => y j + y' j :=
  (H.sub G.line.ready G.env.adm ((Above.const 0).sub G.line.ready G.env.adm H')).congr (.of_forall fun j => by ring)

theorem above_nsmul {y : Sq} (H : Above p ω h m n y) (k : ℕ) : Above p ω h m n fun j => (k : ℤ) * y j := by
  induction k with
  | zero => exact (Above.const 0).congr (.of_forall fun j => by simp)
  | succ k ih => exact (above_add G ih H).congr (.of_forall fun j => by push_cast; ring)

theorem above_zsmul {y : Sq} (H : Above p ω h m n y) (k : ℤ) : Above p ω h m n fun j => k * y j := by
  obtain ⟨k, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact above_nsmul G H k
  · exact ((Above.const 0).sub G.line.ready G.env.adm (above_nsmul G H k)).congr (.of_forall fun j => by ring)

omit G in
theorem cls_zero (n : S12.Address) : Cls p ω h m n fun _ => 0 := ⟨.const n 0, 0, _, .const 0, .of_forall fun j => by simp⟩

theorem cls_add {y : Sq} (H : Cls p ω h m n y) {k : ℤ} {u : Sq} (hu : KK p ω h m n u) (h' : (∀ j, u j = rimLen (p.finite j ω) n) ∨ Above p ω h m n u) :
    Cls p ω h m n fun j => y j + k * u j := by
  obtain ⟨h1, e, w, h2, h3⟩ := H
  refine ⟨h1.add (hu.zsmul k), ?_⟩
  rcases h' with h' | h'
  · exact ⟨e + k, w, h2, h3.mono fun j hj => by dsimp only; rw [hj, h']; ring⟩
  · exact ⟨e, _, above_add G h2 (above_zsmul G h' k), h3.mono fun j hj => by dsimp only; rw [hj]; ring⟩

/-- The perimeters above are readings from above. -/
theorem line_above {l : List S12.Address} (hL : Line (Link p ω h m) (n :: l)) (hn : Here p ω n) :
    ∀ a ∈ l, KK p ω h m n (fun j => rimLen (p.finite j ω) a) ∧ Above p ω h m n fun j => rimLen (p.finite j ω) a := by
  induction l generalizing n with
  | nil => simp
  | cons b l ih =>
    cases hL with
    | cons h1 h2 =>
    have hb := h2.par.here.1
    have up : ∀ y, KK p ω h m b y → KK p ω h m n y ∧ Above p ω h m n y := fun y hy => by
      refine ⟨?_, .up G.line.ready h2.par hy⟩
      obtain ⟨i, r, hr, ha, hj, hB⟩ := h2.par
      exact .up hr ha hj hy hB
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact up _ (seen_rim G.env.set hb)
    · exact up _ (ih h1 hb a ha).1

/-- Finitely many combinations at once. -/
theorem unif {l : List S12.Address} (hl : ∀ a ∈ l, KK p ω h m n (fun j => rimLen (p.finite j ω) a) ∧ (a = n ∨ Above p ω h m n fun j => rimLen (p.finite j ω) a))
    {Q : ℕ → ℤ → Prop} (hQ : ∀ y, Cls p ω h m n y → ∀ᶠ j in atTop, Q j (y j)) :
    ∀ᶠ j in atTop, ∀ g : S12.Address → ℤ, (∀ a, -4 ≤ g a ∧ g a ≤ 4) → Q j (rsum (p.finite j ω) l g) := by
  suffices H : ∀ y, Cls p ω h m n y → ∀ᶠ j in atTop, ∀ g : S12.Address → ℤ, (∀ a, -4 ≤ g a ∧ g a ≤ 4) → Q j (y j + rsum (p.finite j ω) l g) by
    exact (H _ (cls_zero n)).mono fun j hj g hg => by simpa using hj g hg
  induction l with
  | nil => exact fun y hy => (hQ y hy).mono fun j hj g _ => by simpa [rsum] using hj
  | cons a l ih =>
    intro y hy
    have h1 := ih fun a ha => hl a (List.mem_cons_of_mem _ ha)
    obtain ⟨k1, k2⟩ := hl a List.mem_cons_self
    have h2 : ∀ᶠ j in atTop, ∀ k ∈ Finset.Icc (-4 : ℤ) 4, ∀ g : S12.Address → ℤ, (∀ a, -4 ≤ g a ∧ g a ≤ 4) →
        Q j (y j + k * rimLen (p.finite j ω) a + rsum (p.finite j ω) l g) :=
      (Finset.eventually_all _).2 fun k _ => h1 _ (cls_add G hy k1 (k2.imp_left fun h => by subst h; exact fun _ => rfl))
    filter_upwards [h2] with j hj g hg
    have := hj (g a) (Finset.mem_Icc.2 (hg a)) g hg
    simpa [rsum, add_assoc] using this

omit G [MeasurableSpace Ω] in
theorem fixed_of {y : Sq} (hy : Sharp y) (hf : ∃ᶠ j in atTop, y j = 0 ∨ y j = -2) : Fixed y := by
  rcases hy with h | h | h
  · exact h
  · obtain ⟨j, h1, h2⟩ := (hf.and_eventually (h.eventually_ge_atTop 1)).exists; omega
  · obtain ⟨j, h1, h2⟩ := (hf.and_eventually (h.eventually_le_atBot (-3))).exists; omega

end CriticalFK.P1886
