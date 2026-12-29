import CriticalFK.P1504Path

/-! What the trace of the main sample looks like around a large bridge after the windows:
all values up to the bridge, the bridge, and the resulting positions of the label. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1504
open CriticalFK.I01 CriticalFK.P578 CriticalFK.P1502

/-- The path of `T` with base `t` and a bridge of the coordinate `a₀` at the step `s`. -/
structure Facts (e : PassageCase) (r P : ℝ) (R : PassageRecord) (T : SegmentTrace)
    (t s j : ℕ) (J : S08.Filling) (z₀ : ℤ) : Prop where
  order : t + outerCut e r true ≤ s
  length : s + 1 ≤ T.steps.length
  perimeter : 100 * ((jump e : ℝ) * P) ≤ T.perimeter
  loss : (jump e : ℝ) * P ≤ j
  small : ∀ u ≤ s, ∀ a, |(T.path (u : ℤ) a : ℝ)| ≤ (jump e : ℝ) * P / 8
  central : ∀ u, t ≤ u + innerCut e r → u ≤ t + innerCut e r → ∀ a,
    |(T.path (u : ℤ) a - T.path (t : ℤ) a : ℝ)| ≤
      (e.regime.v : ℝ) * P / 20 + (e.regime.v : ℝ) * P / 1000
  high : ∀ u, t + outerCut e r true ≤ u → u ≤ s →
    (e.regime.exterior : ℝ) * P + 3 / 2 * ((e.regime.inset : ℝ) * P) <
      T.path (u : ℤ) e.half.coordinate - T.path (t : ℤ) e.half.coordinate
  last : T.path (s : ℤ) e.half.coordinate - T.path (t : ℤ) e.half.coordinate =
    protectedCut e r R + z₀
  slotted : (protectedCut e r R + z₀ : ℝ) < (e.bound : ℝ) * P + (e.regime.inset : ℝ) * P
  step : T.steps[s]? = some (F14.Step.bridge (sideOf e.half.coordinate) j, J)
  after : ∀ a, T.path ((s + 1 : ℕ) : ℤ) a =
    T.path (s : ℤ) a + if a = e.half.coordinate then -((j : ℤ) + 2) else 0

section Word
variable {e : PassageCase} {d : ℕ} {r P : ℝ} {R : PassageRecord} {A Gm Gp Z₀ Z₁ : List Move}
  {j : ℕ} {J : S08.Filling}

theorem lengths (he : e.Valid d) (hr : 1 ≤ r) (hR : RegularRecord e r P R)
    (hA : A.length = leadLength e r) (hg : GapsFit e r P R Gm Gp) :
    A.length + R.before.moves.length + innerCut e r = centre e r ∧
    innerCut e r + R.after.moves.length = outerCut e r true ∧
    (mainWord R A Gm Gp Z₀).length = centre e r + outerCut e r true + Z₀.length := by
  obtain ⟨p1,p2,p3,-,-⟩ := places he hr
  have lA : A.length = centre e r - outerCut e r false := hA
  have r2 : R.before.moves.length = outerCut e r false - innerCut e r := hR.2.1
  have r4 : R.after.moves.length = outerCut e r true - innerCut e r := hR.2.2.2.1
  have h1 := hg.1.1
  have h2 := hg.2.1
  refine ⟨by omega, by omega, ?_⟩
  simp only [mainWord, List.length_append, block_length, h1, h2]; omega

theorem facts (he : e.Valid d) (hk : e.kind = .negative) (hr : 1 ≤ r) (hP : 1 ≤ P)
    (hR : RegularRecord e r P R) (hA : A.length = leadLength e r) (hg : GapsFit e r P R Gm Gp)
    (sA : Stays A ((slack e : ℝ) * P)) (s0 : Stays Z₀ ((slack e : ℝ) * P))
    (hj : (jump e : ℝ) * P ≤ j) {T : SegmentTrace} (hp : 100 * ((jump e : ℝ) * P) ≤ T.perimeter)
    (hT : mainWord R A Gm Gp Z₀ ++
      (F14.Step.bridge (sideOf e.half.coordinate) j, J) :: Z₁ <+: T.steps) :
    Facts e r P R T (centre e r) (centre e r + outerCut e r true + Z₀.length) j J
      (wsum Z₀ e.half.coordinate) := by
  have C := cuts hg sA s0
  obtain ⟨l1,l2,l3⟩ := lengths (Z₀ := Z₀) he hr hR hA hg
  obtain ⟨p1,p2,-⟩ := places he hr
  have hf : e.half.forward = true := he.2.2.2.2.2 hk
  have hh : (⟨e.half.coordinate,true⟩ : S21.Bit) = e.half := by rw [← hf]
  obtain ⟨s1,s2,s3,s4,s5,s6,s7,s8⟩ := scales he hP
  have hcut := hR.2.2.2.2.2.2.2.2.2.1 (by simp [hk])
  have hbox := hR.2.2.2.2.2.2.2.1 e.half (cutLength e r e.half.forward) le_rfl
  rw [hf] at hcut hbox
  have hpc : protectedCut e r R = cutValue R e.half (cutLength e r true) := by
    rw [protectedCut, hf]
  have hc' : R.after.moves.length = cutLength e r true := hR.2.2.2.1
  set W := mainWord R A Gm Gp Z₀ with hW
  set b : Move := (F14.Step.bridge (sideOf e.half.coordinate) j, J) with hb
  have hWT : W <+: T.steps := (List.prefix_append _ _).trans hT
  have hx : ∀ u ≤ W.length, ∀ a, T.path (u : ℤ) a = wsum (W.take u) a :=
    fun u hu a => trace_path hWT hu a
  have hlen := hT.length_le
  simp only [List.length_append, List.length_cons] at hlen
  have low : ∀ k ≤ Z₀.length, (T.path ((centre e r + outerCut e r true + k : ℕ) : ℤ)
      e.half.coordinate - T.path (centre e r : ℤ) e.half.coordinate : ℤ) =
      protectedCut e r R + wsum (Z₀.take k) e.half.coordinate := by
    intro k hk
    have h2 := C.after _ le_rfl e.half.coordinate
    rw [hh, hc', ← hpc, ← hc'] at h2
    rw [l1] at h2
    rw [show centre e r + innerCut e r + R.after.moves.length = centre e r + outerCut e r true
      by omega] at h2
    rw [hx _ (by omega), hx _ (by omega), ← h2]
    have h3 : W = (A ++ blockWord R.before ++ Gm ++ Gp ++ blockWord R.after) ++ (Z₀ ++ []) := by
      simp [hW, mainWord]
    have h4 : (A ++ blockWord R.before ++ Gm ++ Gp ++ blockWord R.after).length =
        centre e r + outerCut e r true := by
      simp only [List.length_append, block_length, hg.1.1, hg.2.1]; omega
    have h5 := seg h3 hk e.half.coordinate
    have h6 := seg h3 (Nat.zero_le _) e.half.coordinate
    rw [h4] at h5 h6
    simp only [add_zero, List.take_zero, wsum_nil] at h6
    rw [h5, h6]; ring
  have low' : ∀ k ≤ Z₀.length, (T.path ((centre e r + outerCut e r true + k : ℕ) : ℤ)
      e.half.coordinate - T.path (centre e r : ℤ) e.half.coordinate : ℝ) =
      protectedCut e r R + wsum (Z₀.take k) e.half.coordinate := fun k hk => by
    exact_mod_cast low k hk
  have hcut' : (e.regime.exterior + 2 * e.regime.inset : ℝ) * P < protectedCut e r R := by
    rw [hpc]; exact hcut
  have hbox' := (abs_lt.1 hbox).2
  rw [← hpc] at hbox'
  refine ⟨by omega, by omega, hp, hj, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu a
    rw [hx u (by omega)]
    exact all_small he hP hR hR.2.1 hc' C (by omega) a
  · intro u h1 h2 a
    rw [hx u (by omega), hx _ (by omega)]
    have := central_small (k := u) hR C (by omega) (by omega) a
    rw [l1] at this; exact this
  · intro u h1 h2
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h1
    have := (abs_le.1 (s0 k (by omega) e.half.coordinate)).1
    rw [low' k (by omega)]; linarith
  · have := low _ le_rfl
    rwa [List.take_length] at this
  · have := (abs_le.1 (s0 _ le_rfl e.half.coordinate)).2
    rw [List.take_length] at this
    linarith
  · obtain ⟨Q,hQ⟩ := hT
    rw [← hQ, List.append_assoc, List.getElem?_append_right l3.le, l3]; simp [hb]
  · intro a
    rw [trace_path (W := W ++ [b]) (by
        refine List.IsPrefix.trans ?_ hT
        exact ⟨Z₁, by simp⟩) (by simp; omega), hx _ (by omega), ← l3]
    rw [List.take_length, List.take_of_length_le (by simp), wsum_append, hb, wsum_bridge]

theorem wide (he : e.Valid d) (hr : 1 ≤ r) (hP : 1 ≤ P)
    (hR : RegularRecord e r P R) (hA : A.length = leadLength e r) (hg : GapsFit e r P R Gm Gp)
    (sA : Stays A ((slack e : ℝ) * P)) (s0 : Stays Z₀ ((slack e : ℝ) * P))
    (s1 : Stays Z₁ ((slack e : ℝ) * P)) (hj : (j : ℝ) ≤ 2 * jump e * P) :
    Wide e P (mainWord R A Gm Gp Z₀ ++
      (F14.Step.bridge (sideOf e.half.coordinate) j, J) :: Z₁) := by
  have C := cuts hg sA s0
  obtain ⟨l1,l2,l3⟩ := lengths (Z₀ := Z₀) he hr hR hA hg
  obtain ⟨q1,q2,q3,q4,q5,q6,q7,q8⟩ := scales he hP
  set W := mainWord R A Gm Gp Z₀ with hW
  have hs : ∀ u ≤ W.length, ∀ a, |(wsum (W.take u) a : ℝ)| ≤ (jump e : ℝ) * P / 8 :=
    fun u hu a => all_small he hP hR hR.2.1 hR.2.2.2.1 C (by omega) a
  intro u hu a
  simp only [List.length_append, List.length_cons] at hu
  rcases le_total u W.length with h | h
  · rw [List.take_append_of_le_length h]
    exact (hs u h a).trans (by linarith)
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    have h0 := abs_le.1 (hs _ le_rfl a)
    rw [List.take_length] at h0
    rw [List.take_length_add_append, wsum_append]
    rcases k with _ | k
    · simp only [List.take_zero, wsum_nil, add_zero]
      rw [abs_le]; constructor <;> linarith [h0.1, h0.2]
    · rw [List.take_succ_cons, wsum_cons, wsum_bridge]
      have h1 := abs_le.1 (s1 k (by omega) a)
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      push_cast
      rw [abs_le]; split_ifs <;> constructor <;> linarith [h0.1, h0.2, h1.1, h1.2]

end Word
end CriticalFK.P1504
