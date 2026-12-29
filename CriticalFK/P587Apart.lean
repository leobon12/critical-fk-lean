import CriticalFK.P587Place

/-! Two targets of one run with long transmitted arcs, whose slots are far apart in the offspring
disk, have depths which are far apart, and are not both near the first slot of the run. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P587
open I01 F14 S19

lemma mod_if {x q : ℕ} (h : x < 2*q) : x % q = if x < q then x else x-q := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (not_lt.1 h1), Nat.mod_eq_of_lt (by omega)]

/-- Cyclic arithmetic of directed depths. -/
theorem depths_apart {a b σ q : ℕ} (ha : a < q) (hb : b < q) (hσ : σ < q) {D : ℝ}
    (h : ∀ s : ℕ, (s:ℝ) < D → b ≠ (a+s) % q ∧ a ≠ (b+s) % q) :
    (D ≤ |(((a+q-σ)%q : ℕ) : ℝ) - ((b+q-σ)%q : ℕ)| ∧
      D ≤ |(((σ+q-a)%q : ℕ) : ℝ) - ((σ+q-b)%q : ℕ)|) ∧
    ∀ ε : ℝ, 2*ε < D →
      ¬ (((((a+q-σ)%q : ℕ):ℝ) ≤ ε ∨ (((σ+q-a)%q : ℕ):ℝ) ≤ ε) ∧
        ((((b+q-σ)%q : ℕ):ℝ) ≤ ε ∨ (((σ+q-b)%q : ℕ):ℝ) ≤ ε)) := by
  obtain ⟨la,hla⟩ : ∃ la, la = (a+q-σ)%q := ⟨_,rfl⟩
  obtain ⟨lb,hlb⟩ : ∃ lb, lb = (b+q-σ)%q := ⟨_,rfl⟩
  obtain ⟨ra,hra⟩ : ∃ ra, ra = (σ+q-a)%q := ⟨_,rfl⟩
  obtain ⟨rb,hrb⟩ : ∃ rb, rb = (σ+q-b)%q := ⟨_,rfl⟩
  rw [← hla, ← hlb, ← hra, ← hrb]
  rw [rot_lt ha hσ] at hla
  rw [rot_lt hb hσ] at hlb
  rw [rot_lt hσ ha] at hra
  rw [rot_lt hσ hb] at hrb
  -- a shift by `s` in one of the two directions
  have hs1 : ∀ s : ℕ, s < q → (s:ℝ) < D → (a+s < q → b ≠ a+s) ∧ (q ≤ a+s → b ≠ a+s-q) := by
    intro s hs hD
    have h1 := (h s hD).1
    rw [mod_if (show a+s < 2*q by omega)] at h1
    exact ⟨fun h2 => by rwa [ite_eq_left h2] at h1, fun h2 => by rwa [ite_eq_right (not_lt.2 h2)] at h1⟩
  have hs2 : ∀ s : ℕ, s < q → (s:ℝ) < D → (b+s < q → a ≠ b+s) ∧ (q ≤ b+s → a ≠ b+s-q) := by
    intro s hs hD
    have h1 := (h s hD).2
    rw [mod_if (show b+s < 2*q by omega)] at h1
    exact ⟨fun h2 => by rwa [ite_eq_left h2] at h1, fun h2 => by rwa [ite_eq_right (not_lt.2 h2)] at h1⟩
  have hl : D ≤ |(la:ℝ) - lb| := by
    by_contra hc
    rw [not_le] at hc
    rcases le_total la lb with h1 | h1
    · have h2 : ((lb-la : ℕ):ℝ) < D := by
        rw [Nat.cast_sub h1]; exact lt_of_le_of_lt (by rw [abs_sub_comm]; exact le_abs_self _) hc
      have h3 := hs1 (lb-la) (by split_ifs at hla hlb <;> omega) h2
      split_ifs at hla hlb <;> omega
    · have h2 : ((la-lb : ℕ):ℝ) < D := by
        rw [Nat.cast_sub h1]; exact lt_of_le_of_lt (le_abs_self _) hc
      have h3 := hs2 (la-lb) (by split_ifs at hla hlb <;> omega) h2
      split_ifs at hla hlb <;> omega
  have hr : D ≤ |(ra:ℝ) - rb| := by
    by_contra hc
    rw [not_le] at hc
    rcases le_total ra rb with h1 | h1
    · have h2 : ((rb-ra : ℕ):ℝ) < D := by
        rw [Nat.cast_sub h1]; exact lt_of_le_of_lt (by rw [abs_sub_comm]; exact le_abs_self _) hc
      have h3 := hs2 (rb-ra) (by split_ifs at hra hrb <;> omega) h2
      split_ifs at hra hrb <;> omega
    · have h2 : ((ra-rb : ℕ):ℝ) < D := by
        rw [Nat.cast_sub h1]; exact lt_of_le_of_lt (le_abs_self _) hc
      have h3 := hs1 (ra-rb) (by split_ifs at hra hrb <;> omega) h2
      split_ifs at hra hrb <;> omega
  refine ⟨⟨hl,hr⟩,?_⟩
  rintro ε hε ⟨h1,h2⟩
  have p1 : (0:ℝ) ≤ la := Nat.cast_nonneg _
  have p2 : (0:ℝ) ≤ lb := Nat.cast_nonneg _
  have p3 : (0:ℝ) ≤ ra := Nat.cast_nonneg _
  have p4 : (0:ℝ) ≤ rb := Nat.cast_nonneg _
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (hl.trans (abs_le.2 ⟨by linarith,by linarith⟩ : |(la:ℝ)-lb| ≤ ε)) (by linarith)
  · have h3 : ((rb+la : ℕ):ℝ) < D := by push_cast; linarith
    by_cases h4 : rb+la < q
    · have h5 := hs2 (rb+la) h4 h3
      split_ifs at hla hrb <;> omega
    · have h6 : ((0:ℕ):ℝ) < D := lt_of_le_of_lt (by exact_mod_cast Nat.zero_le _) h3
      have h8 : ((rb+la-q : ℕ):ℝ) < D := lt_of_le_of_lt (by exact_mod_cast Nat.sub_le _ _) h3
      have h5 := hs2 (rb+la-q) (by split_ifs at hla hrb <;> omega) h8
      split_ifs at hla hrb <;> omega
  · have h3 : ((ra+lb : ℕ):ℝ) < D := by push_cast; linarith
    by_cases h4 : ra+lb < q
    · have h5 := hs1 (ra+lb) h4 h3
      split_ifs at hlb hra <;> omega
    · have h8 : ((ra+lb-q : ℕ):ℝ) < D := lt_of_le_of_lt (by exact_mod_cast Nat.sub_le _ _) h3
      have h5 := hs1 (ra+lb-q) (by split_ifs at hlb hra <;> omega) h8
      split_ifs at hlb hra <;> omega
  · exact absurd (hr.trans (abs_le.2 ⟨by linarith,by linarith⟩ : |(ra:ℝ)-rb| ≤ ε)) (by linarith)

/-- The margin in the size form. -/
lemma margin_eq (P : PolygonState) (J : S08.Filling) (y : ℕ) (ccw : Bool) :
    P.margin J y ccw = match P.place y with
      | none => 0
      | some x => match (P.polygon x.1).map Sigma.fst with
        | none => 0
        | some q => Nat.findGreatest (fun m => ∀ s ≤ m,
            P.place (if ccw then (y+s) % J.1 else (y+s*(J.1-1)) % J.1) =
              some (x.1, if ccw then (x.2+s) % q else (x.2+s*(q-1)) % q)) (min J.1 q) := by
  unfold PolygonState.margin
  cases P.place y with
  | none => rfl
  | some x =>
    cases h : P.polygon x.1 with
    | none => simp [h]
    | some F => simp [h]

/-- A shift inside the transmitted arc is a shift in the disk. -/
theorem no_shift {k : ℕ} {P : PolygonState} (hG : Good k P) (J : S08.Filling) {y y' a b : ℕ}
    {key : List ℕ} {F : S08.Filling} (hF : P.polygon key = some F)
    (hy : P.place y = some (key,a)) (hy' : P.place y' = some (key,b)) {D : ℝ}
    (hm : D < P.margin J y true)
    (hD : D ≤ min |(y:ℝ)-y'| ((J.1:ℝ) - |(y:ℝ)-y'|)) (s : ℕ) (hs : (s:ℝ) < D) :
    b ≠ (a+s) % F.1 := by
  intro hb
  have ha : a < F.1 := by
    obtain ⟨F',h1,h2⟩ := hG.bound _ _ hy
    dsimp only at h1 h2
    rw [hF] at h1
    rw [Option.some.inj h1]; exact h2
  rw [margin_eq, hy] at hm
  simp only [hF, Option.map_some, ite_true] at hm
  obtain ⟨m,hmd⟩ : ∃ m, m = Nat.findGreatest (fun m => ∀ s ≤ m,
    P.place ((y+s) % J.1) = some (key, (a+s) % F.1)) (min J.1 F.1) := ⟨_,rfl⟩
  rw [← hmd] at hm
  have hsm : s < m := by
    have := hs.trans hm
    exact_mod_cast this
  have hP := Nat.findGreatest_of_ne_zero hmd.symm (by omega)
  have hle : m ≤ min J.1 F.1 := hmd ▸ Nat.findGreatest_le _
  have hJ : m ≤ J.1 := hle.trans (min_le_left _ _)
  have h0 := hP 0 (Nat.zero_le _)
  rw [Nat.add_zero, Nat.add_zero, Nat.mod_eq_of_lt ha] at h0
  have hyJ : y < J.1 := by
    have := hG.inj _ _ _ h0 hy
    rw [← this]; exact Nat.mod_lt _ (by omega)
  have h1 := hP s hsm.le
  rw [← hb] at h1
  have h2 := hG.inj _ _ _ h1 hy'
  rw [mod_if (show y+s < 2*J.1 by omega)] at h2
  have hD1 := hD.trans (min_le_left _ _)
  have hD2 := hD.trans (min_le_right _ _)
  split_ifs at h2 with h3
  · rw [← h2] at hD1
    push_cast at hD1
    rw [show (y:ℝ)-(y+s) = -(s:ℝ) by ring, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)] at hD1
    linarith
  · rw [← h2, Nat.cast_sub (by omega)] at hD2
    push_cast at hD2
    have h4 : (0:ℝ) ≤ (J.1:ℝ) - s := by
      have : (s:ℝ) ≤ J.1 := by exact_mod_cast (by omega : s ≤ J.1)
      linarith
    rw [show (y:ℝ)-(y+s-J.1) = J.1-s by ring, abs_of_nonneg h4] at hD2
    linarith

end CriticalFK.P587
