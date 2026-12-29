import CriticalFK.P187Moves

/-! Two occurrences at one state whose boundary has no macroscopic pinch. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P187
open S08 S09 P165

lemma cyc_int {p x y : ℕ} (hp : 0 < p) (hx : x ≤ p) (hy : y ≤ p) :
    ((x : ℤ) - y).natAbs ≤ cyclicSeparation p (x % p) (y % p) ∨
      p ≤ ((x : ℤ) - y).natAbs + cyclicSeparation p (x % p) (y % p) := by
  have e : ∀ z ≤ p, z % p = if z = p then 0 else z := by
    intro z hz
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  have key : ∀ u v, u < p → v < p → cyclicSeparation p u v =
      if u ≤ v then min (v - u) (p - (v - u)) else min (v + p - u) (u - v) := by
    intro u v hu hv
    have h1 : (v + p - u % p) % p = if u ≤ v then v - u else v + p - u := by
      rw [Nat.mod_eq_of_lt hu]
      split_ifs with h
      · rw [show v + p - u = v - u + p by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      · exact Nat.mod_eq_of_lt (by omega)
    simp only [cyclicSeparation, h1]
    split_ifs with h
    · rfl
    · congr 1; omega
  rw [key _ _ (Nat.mod_lt _ hp) (Nat.mod_lt _ hp), e x hx, e y hy]
  split_ifs <;> omega

lemma sep_le {p : ℕ} (D : S03.Disk p) {x y : ℕ} (hx : x < p) (hy : y < p)
    (h : boundaryEqual D x y) : cyclicSeparation p x y ≤ maximalPinch D := by
  have := Finset.le_sup (s := (Finset.range p).product (Finset.range p))
    (f := fun ij : ℕ × ℕ => if boundaryEqual D ij.1 ij.2 then cyclicSeparation p ij.1 ij.2 else 0)
    (b := (x, y)) (Finset.mem_product.2 ⟨Finset.mem_range.2 hx, Finset.mem_range.2 hy⟩)
  simpa [maximalPinch, h] using this

variable {U : Ultrafilter ℕ} {P : ℕ → ℝ} {b : ℕ → SideLengths}
  {H : ℝ≥0} {l : ℕ → ℝ≥0 ≃o ℝ≥0} {D : Type} {β : S07.Branch D} {r : ℕ → OccurrenceReadout}

/-- Limits of two equal boundary labels of disks without macroscopic pinches. -/
lemma cyc_limit {p x y : ℕ → ℕ} {X Y Λ : ℝ} (hP : ∀ n, 0 < P n)
    (dp : Tendsto (fun n => (p n : ℝ) / P n) U (𝓝 Λ))
    (dx : Tendsto (fun n => (x n : ℝ) / P n) U (𝓝 X))
    (dy : Tendsto (fun n => (y n : ℝ) / P n) U (𝓝 Y))
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, 0 < p n ∧ x n ≤ p n ∧ y n ≤ p n ∧
      ∃ E : S03.Disk (p n), boundaryEqual E (x n % p n) (y n % p n) ∧ E ∉ pinchEvent (p n) ε) :
    X = Y ∨ Λ ≤ |X - Y| := by
  have dd : Tendsto (fun n => |(x n : ℝ) / P n - (y n : ℝ) / P n|) U (𝓝 |X - Y|) :=
    (dx.sub dy).abs
  have key : ∀ ε : ℝ, 0 < ε → |X - Y| ≤ ε * Λ ∨ Λ ≤ |X - Y| + ε * Λ := by
    intro ε hε
    have h1 : ∀ᶠ n in U, |(x n : ℝ) / P n - (y n : ℝ) / P n| ≤ ε * ((p n : ℝ) / P n) ∨
        (p n : ℝ) / P n ≤ |(x n : ℝ) / P n - (y n : ℝ) / P n| + ε * ((p n : ℝ) / P n) := by
      filter_upwards [h ε hε] with n ⟨h0, hx, hy, E, hE, hp⟩
      have h2 : (cyclicSeparation (p n) (x n % p n) (y n % p n) : ℝ) ≤ ε * p n := by
        have h3 := sep_le E (Nat.mod_lt _ h0) (Nat.mod_lt _ h0) hE
        have h4 : ¬ ε * (p n : ℝ) ≤ (maximalPinch E : ℝ) := hp
        exact le_trans (by exact_mod_cast h3) (not_le.1 h4).le
      have h5 : |(x n : ℝ) / P n - (y n : ℝ) / P n| = (((x n : ℤ) - y n).natAbs : ℝ) / P n := by
        rw [← sub_div, abs_div, abs_of_pos (hP n), Nat.cast_natAbs]; push_cast; rfl
      rw [h5, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right (hP n),
        div_le_div_iff_of_pos_right (hP n)]
      rcases cyc_int h0 hx hy with h6 | h6
      · left; exact le_trans (by exact_mod_cast h6) h2
      · right
        have : (p n : ℝ) ≤ (((x n : ℤ) - y n).natAbs : ℝ) +
          cyclicSeparation (p n) (x n % p n) (y n % p n) := by exact_mod_cast h6
        linarith
    rcases Ultrafilter.eventually_or.1 h1 with h2 | h2
    · exact Or.inl (le_of_tendsto_of_tendsto dd (dp.const_mul ε) h2)
    · exact Or.inr (le_of_tendsto_of_tendsto dp (dd.add (dp.const_mul ε)) h2)
  have hΛ : 0 ≤ Λ := ge_of_tendsto' dp fun n => div_nonneg (Nat.cast_nonneg _) (hP n).le
  by_contra hc
  obtain ⟨h1, h2⟩ := not_or.1 hc
  have h3 : 0 < |X - Y| := abs_pos.2 (sub_ne_zero.2 h1)
  have h2 := not_le.1 h2
  have hΛ' : 0 < Λ := h3.trans h2
  set δ := min |X - Y| (Λ - |X - Y|)
  have hδ : 0 < δ := lt_min h3 (by linarith)
  have e : δ / (2 * Λ) * Λ = δ / 2 := by field_simp
  have h4 := key (δ / (2 * Λ)) (by positivity)
  rw [e] at h4
  have h5 : δ ≤ |X - Y| := min_le_left _ _
  have h6 : δ ≤ Λ - |X - Y| := min_le_right _ _
  rcases h4 with h4 | h4 <;> linarith

lemma cs_ne {a a' : F14.Side} (h : a' ≠ a) : a' = a.other := by
  cases a <;> cases a' <;> first | rfl | exact absurd rfl h

lemma state_pos (F : FR U P b r β H l) {t : ℝ≥0} {p : Bool} {i : ℕ → ℕ}
    (hi : At U P H l i t p) (a : F14.Side) :
    0 < stateHeight (S07.branchPath β) (cs a) t p := by
  have ht : (t : ℝ≥0∞) < (S07.branchPath β).1 := lt_trans (by exact_mod_cast hi.1) F.life
  cases hp : p with
  | true => simpa [stateHeight] using P183.sidePath_pos F.reg (cs a) ht
  | false => simpa [stateHeight] using F.reg.2.2.2.2.1 (cs a) t (hi.pos hp) ht

/-- Equal vertices at a state without macroscopic pinches have one position. -/
theorem same_of_no_pinch (F : FR U P b r β H l) (hb : LabelInput β)
    (hr : ∀ n, IncidenceReadout (b n) (r n)) {i : ℕ → ℕ} {o o' : ℕ → F14.Occurrence}
    {t : ℝ≥0} {p : Bool} {a a' : F14.Side} {h h' : ℝ} (L : Loc U P b r H l i o t p a h)
    (L' : Loc U P b r H l i o' t p a' h')
    (hv : ∀ᶠ n in U, (r n).vertex (i n) (o n) = (r n).vertex (i n) (o' n))
    (hp : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, ((r n).frontier (i n)).2 ∉ pinchEvent _ ε) :
    Bstate β (cs a) t p h = Bstate β (cs a') t p h' := by
  have hP : ∀ n, 0 < P n := fun n => zero_lt_one.trans (F.one n)
  have hR := L.range F
  have hR' := L'.range F
  have hpos := state_pos F L.1
  have htT : (t : ℝ≥0∞) < (S07.branchPath β).1 := lt_trans (by exact_mod_cast L.1.1) F.life
  have h1P := inv_zero F
  -- offsets
  let q : ℕ → ℕ := fun n => ((r n).frontier (i n)).1
  let off : ℕ → F14.Occurrence → ℕ := fun n o =>
    match o.side with | .left => o.height | .right => q n - 1 - o.height
  have hq : ∀ᶠ n in U, (q n : ℝ) / P n =
      sd (P n) (b n) (r n).word .left (i n) + sd (P n) (b n) (r n).word .right (i n) +
        2 * (1 / P n) ∧ ∀ o, ValidOccurrence (b n) (r n) (i n) o → o.height + 1 ≤ q n ∧
        ∀ o₂, ValidOccurrence (b n) (r n) (i n) o₂ →
          (r n).vertex (i n) o = (r n).vertex (i n) o₂ →
          boundaryEqual ((r n).frontier (i n)).2 (off n o) (off n o₂) := by
    filter_upwards [L.2.1] with n hn
    obtain ⟨c, hc, -⟩ := hn.1
    have e1 := ((hr n).1 (i n) c hc).1
    refine ⟨?_, fun o ho => ?_⟩
    · simp only [q, e1, sd, ← ht_eq hc, SideLengths.perimeter, SideLengths.get]
      push_cast; ring
    · have ho2 := (valid_iff.1 ho).2
      rw [← ht_eq hc] at ho2
      have ho3 : o.height ≤ c.get o.side := by exact_mod_cast ho2
      refine ⟨?_, fun o₂ h2 h3 => ?_⟩
      · simp only [q, e1, SideLengths.perimeter]
        obtain ⟨s, k⟩ := o
        cases s <;> simp [SideLengths.get] at ho3 ⊢ <;> omega
      · have h4 := (valid_iff.1 h2).2
        rw [← ht_eq hc] at h4
        have := (((hr n).1 (i n) c hc).2 o o₂ (valid_get.2 ho3)
          (valid_get.2 (by exact_mod_cast h4))).1 h3
        have e3 : ∀ o, off n o = occurrenceOffset c o := by
          rintro ⟨s, k⟩; cases s <;> simp [off, q, e1, occurrenceOffset]
        rwa [e3, e3]
  set lL := stateHeight (S07.branchPath β) (cs .left) t p
  set lR := stateHeight (S07.branchPath β) (cs .right) t p
  have dq : Tendsto (fun n => (q n : ℝ) / P n) U (𝓝 (lL + lR)) := by
    have := ((F.at_limit L.1 .left).add (F.at_limit L.1 .right)).add (h1P.const_mul 2)
    simp only [mul_zero, add_zero] at this
    exact this.congr' (hq.mono fun n hn => hn.1.symm)
  have dO : ∀ {o : ℕ → F14.Occurrence} {a h}, Loc U P b r H l i o t p a h →
      Tendsto (fun n => (off n (o n) : ℝ) / P n) U
        (𝓝 (match a with | .left => h | .right => lL + lR - h)) := by
    intro o a h L
    cases a with
    | left =>
      refine L.2.2.congr' ?_
      filter_upwards [L.2.1] with n hn
      simp [off, hn.2]
    | right =>
      have := (dq.sub h1P).sub L.2.2
      simp only [sub_zero] at this
      refine this.congr' ?_
      filter_upwards [L.2.1, hq] with n hn h2
      have h3 := (h2.2 _ hn.1).1
      simp only [off, hn.2]
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast; ring
  have hc := cyc_limit hP dq (dO L) (dO L') (fun ε hε => by
    filter_upwards [hq, L.2.1, L'.2.1, hp ε hε, hv] with n h1 h2 h3 h4 h5
    have h6 := h1.2 _ h2.1
    have h7 := (h1.2 _ h3.1).1
    have e : ∀ o : F14.Occurrence, o.height + 1 ≤ q n → off n o < q n := by
      rintro ⟨s, k⟩ hk; cases s <;> simp [off] at hk ⊢ <;> omega
    have e1 := e _ h6.1
    have e2 := e _ h7
    refine ⟨by omega, e1.le, e2.le, ((r n).frontier (i n)).2, ?_, h4⟩
    rw [Nat.mod_eq_of_lt e1, Nat.mod_eq_of_lt e2]
    exact h6.2 _ h3.1 h5)
  have top : ∀ {o a h}, Loc U P b r H l i o t p a h →
      h = stateHeight (S07.branchPath β) (cs a) t p →
      Bstate β (cs a) t p h = β.exploration.geometry.trunk t := by
    rintro o a h L rfl; exact tip F hb L.1 a
  have low : ∀ a, Bstate β (cs a) t p 0 = β.parent.chart β.parent.target := by
    intro a
    have hm := P183.coordinate_mem hb (cs a) p htT
    refine (P183.D5_B_of D β hb).2.2.1 _ _ (zero_le_one.trans hm.1) hm.2.le ?_
    rw [P183.height_state hb (cs a) p htT L.1.pos]
    exact (hpos a).le
  have hl := hpos .left
  have hrr := hpos .right
  have cross : ∀ {o o' h h'}, Loc U P b r H l i o t p .left h → Loc U P b r H l i o' t p .right h' →
      (h = lL + lR - h' ∨ lL + lR ≤ |h - (lL + lR - h')|) →
      Bstate β (cs .left) t p h = Bstate β (cs .right) t p h' := by
    intro o o' h h' L L' hc
    have hR := L.range F
    have hR' := L'.range F
    rcases hc with hc | hc
    · rw [top L (by linarith), top L' (by linarith)]
    · rcases le_abs.1 hc with hc | hc
      · rw [top L (by linarith), top L' (by linarith)]
      · obtain rfl : h = 0 := by linarith
        obtain rfl : h' = 0 := by linarith
        rw [low, low]
  cases a <;> cases a' <;> simp only at hc
  · rcases hc with rfl | hc
    · rfl
    · rcases le_abs.1 hc with hc | hc <;> linarith [hR.1, hR.2, hR'.1, hR'.2]
  · exact cross L L' hc
  · exact (cross L' L (by
      rcases hc with hc | hc
      · exact Or.inl hc.symm
      · right; rwa [abs_sub_comm])).symm
  · rcases hc with hc | hc
    · rw [show h = h' by linarith]
    · rcases le_abs.1 hc with hc | hc <;> linarith [hR.1, hR.2, hR'.1, hR'.2]

end CriticalFK.P187
