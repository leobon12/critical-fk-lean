import CriticalFK.P502Interpolation
import CriticalFK.P418Finite

/-! P570: a piece of a walk between two times, cut at whole edges, stays as close to the walk as its edges are small. -/
noncomputable section
open Set Topology
open scoped Classical
namespace CriticalFK.P570
open I01

variable {k : ℕ}

/-- All drawn edges are shorter than ε on the sphere. -/
def Fine (x : FiniteSample k) (ε : ℝ) : Prop :=
  ∀ (d : DartCode) (s t : ℝ), dist (edgePoint x d s) (edgePoint x d t) < ε

theorem at_lt {w : WalkCode} {i : ℕ} (hi : i < w.steps.length) : w.at i = w.steps[i] := by
  simp [WalkCode.at, hi]

theorem at_end {w : WalkCode} (hn : 0 < w.steps.length) :
    w.at w.steps.length = flipCode (w.at (w.steps.length - 1)) := by
  have h : w.steps ≠ [] := List.length_pos_iff.1 hn
  rw [at_lt (w := w) (i := w.steps.length - 1) (by omega), WalkCode.at, List.getElem?_eq_none le_rfl, List.getLast?_eq_getLast_of_ne_nil h,
    List.getLast_eq_getElem]
  rfl

theorem part_length (w : WalkCode) {a b : ℕ} (hb : b ≤ w.steps.length) :
    (w.part a b).steps.length = b - a := by
  simp only [WalkCode.part, List.length_take, List.length_drop]
  omega

theorem part_at (w : WalkCode) {a b i : ℕ} (hb : b ≤ w.steps.length) (hi : i < b - a) :
    (w.part a b).at i = w.at (a + i) := by
  rw [at_lt (by rw [part_length w hb]; exact hi), at_lt (by omega)]
  simp [WalkCode.part]

theorem part_at_end (w : WalkCode) {a b : ℕ} (hb : b ≤ w.steps.length) (hab : a < b) :
    (w.part a b).at (b - a) = flipCode (w.at (b - 1)) := by
  have h := at_end (w := w.part a b) (by rw [part_length w hb]; omega)
  rw [part_length w hb, part_at w (i := b - a - 1) hb (by omega)] at h
  rw [h]
  congr 2
  omega

theorem at_code {x : FiniteSample k} {w : WalkCode} (hw : w.Valid x) (i : ℕ) : (w.at i).1 < k + 1 := by
  rcases lt_or_ge i w.steps.length with hi | hi
  · rw [at_lt hi]
    exact hw.2.1 _ (List.getElem_mem hi)
  · rw [WalkCode.at, List.getElem?_eq_none hi]
    cases hl : w.steps.getLast? with
    | none => simpa [hl] using hw.1
    | some d => simpa [hl, flipCode] using hw.2.1 d (List.mem_of_getLast? hl)

theorem part_valid {x : FiniteSample k} {w : WalkCode} (hw : w.Valid x) {a b : ℕ}
    (hb : b ≤ w.steps.length) : (w.part a b).Valid x := by
  have hj := hw.2.2.2
  refine ⟨at_code hw a, fun d hd => hw.2.1 d (List.mem_of_mem_drop (List.mem_of_mem_take hd)), ?_, ?_⟩
  · rcases Nat.lt_or_ge a b with h | h
    · rw [part_at w hb (by omega)]
      rfl
    · have : (w.part a b).steps = [] := List.length_eq_zero_iff.1 (by rw [part_length w hb]; omega)
      simp only [WalkCode.at, this]
      rfl
  · intro i hi
    rw [part_length w hb] at hi
    rw [part_at w hb hi]
    rcases Nat.lt_or_ge (i + 1) (b - a) with h | h
    · rw [part_at w hb h]
      exact hj (a + i) (by omega)
    · have h1 : i + 1 = b - a := by omega
      rw [h1, part_at_end w hb (by omega)]
      congr 3
      omega

/-- On its i-th time interval a valid walk is its i-th edge. -/
theorem walk_seg {x : FiniteSample k} {w : WalkCode} (hw : w.Valid x) {i : ℕ} (hi : i < w.steps.length)
    {t : ℝ} (h1 : (i : ℝ) ≤ t * w.steps.length) (h2 : t * w.steps.length ≤ i + 1) :
    walkPoint x w t = edgePoint x (w.at i) (t * w.steps.length - i) := by
  have hE (d : DartCode) (s : ℝ) : edgePoint x d s =
      ST4.uniformization (ST1.representative x.1.1).1 x.1.2 (P502.liftEdge x.1.1 d s) := by
    simp only [edgePoint, P502.liftEdge, P418.uniformization_eq]
  rw [P502.walkPoint_eq, hE]
  congr 1
  have hn : (0 : ℝ) < w.steps.length := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have he : w.steps.isEmpty = false := by
    rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff]
    omega
  have hjoin (i : ℕ) (hi : i < w.steps.length) :
      P502.liftEdge x.1.1 (w.at i) 1 = P502.liftVertex x.1.1 (w.at (i+1)) := by
    rw [P502.liftEdge_one]
    exact congrArg (ST1.vertexPoint (ST1.representative x.1.1).1.val) (hw.2.2.2 i hi)
  simp only [P502.liftWalk, he, Bool.false_eq_true, ite_false]
  by_cases h0 : t ≤ 0
  · have ht : t * w.steps.length ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 hn.le
    have hi0 : i = 0 := by exact_mod_cast le_antisymm (h1.trans ht) (Nat.cast_nonneg i)
    subst hi0
    have : t * w.steps.length = 0 := le_antisymm ht (by simpa using h1)
    simp [h0, this]
  rw [ite_eq_right h0]
  by_cases h3 : 1 ≤ t
  · have h4 : (w.steps.length : ℝ) ≤ t * w.steps.length := by nlinarith
    have h5 : w.steps.length = i + 1 := by
      have : (w.steps.length : ℝ) ≤ (i + 1 : ℕ) := by push_cast; linarith
      have : w.steps.length ≤ i + 1 := by exact_mod_cast this
      omega
    have h6 : t * w.steps.length - i = 1 := by
      have : (w.steps.length : ℝ) = i + 1 := by exact_mod_cast h5
      linarith
    rw [ite_eq_left h3, h6, hjoin i hi, ← h5]
  rw [ite_eq_right h3]
  rcases h2.eq_or_lt with h4 | h4
  · have hi2 : i + 1 < w.steps.length := by
      have : ((i + 1 : ℕ) : ℝ) < w.steps.length := by
        push_cast
        rw [← h4]
        nlinarith [not_le.1 h3]
      exact_mod_cast this
    have hf : ⌊t * w.steps.length⌋₊ = i + 1 := by
      rw [h4]
      exact_mod_cast Nat.floor_natCast (R := ℝ) (i + 1)
    simp only [hf]
    rw [h4]
    push_cast
    rw [sub_self, add_sub_cancel_left, hjoin i hi, P502.liftEdge_zero]
  · have hf : ⌊t * w.steps.length⌋₊ = i := (Nat.floor_eq_iff ((Nat.cast_nonneg i).trans h1)).2 ⟨h1, h4⟩
    simp only [hf]

theorem walk_empty (x : FiniteSample k) {w : WalkCode} (h : w.steps.length = 0) (s t : ℝ) :
    walkPoint x w s = walkPoint x w t := by
  have : w.steps = [] := List.length_eq_zero_iff.1 h
  simp [walkPoint, this]

/-- Two times of one edge. -/
theorem near {x : FiniteSample k} {w : WalkCode} (hw : w.Valid x) {ε : ℝ} (hε : 0 < ε) (hf : Fine x ε)
    {c : ℕ} {s t : ℝ} (hs : s ≤ 1) (ht : t ≤ 1) (hs1 : (c : ℝ) ≤ s * w.steps.length)
    (hs2 : s * w.steps.length ≤ c + 1) (ht1 : (c : ℝ) ≤ t * w.steps.length)
    (ht2 : t * w.steps.length ≤ c + 1) : dist (walkPoint x w s) (walkPoint x w t) < ε := by
  rcases Nat.lt_or_ge c w.steps.length with hc | hc
  · rw [walk_seg hw hc hs1 hs2, walk_seg hw hc ht1 ht2]
    exact hf _ _ _
  · rcases Nat.eq_zero_or_pos w.steps.length with h0 | h0
    · rw [walk_empty x h0 s t, dist_self]
      exact hε
    have hn : (0 : ℝ) < w.steps.length := by exact_mod_cast h0
    have hc' : (w.steps.length : ℝ) ≤ c := by exact_mod_cast hc
    have e1 : s = 1 := le_antisymm hs (by nlinarith)
    have e2 : t = 1 := le_antisymm ht (by nlinarith)
    rw [e1, e2, dist_self]
    exact hε

/-- A piece of the walk is the walk with a linear change of time. -/
theorem part_point {x : FiniteSample k} {w : WalkCode} (hw : w.Valid x) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ w.steps.length) (hn : 0 < w.steps.length) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    walkPoint x (w.part a b) s = walkPoint x w ((a + s * (b - a : ℕ)) / w.steps.length) := by
  have hn' : (0 : ℝ) < w.steps.length := by exact_mod_cast hn
  have hl := part_length w (a := a) hb
  have hT : (a + s * (b - a : ℕ)) / w.steps.length * w.steps.length = a + s * (b - a : ℕ) :=
    div_mul_cancel₀ _ hn'.ne'
  rcases hab.eq_or_lt with rfl | hlt
  · have h1 : walkPoint x (w.part a a) s = vertexLocation x (dartOf k (w.at a)) := by
      have : (w.part a a).steps = [] := List.length_eq_zero_iff.1 (by rw [hl]; omega)
      simp only [walkPoint, this]
      rfl
    have h2 (c : DartCode) : edgePoint x c 0 = vertexLocation x (dartOf k c) := by
      have h3 := P502.walkPoint_eq x ⟨c, []⟩ 0
      have h4 : walkPoint x ⟨c, []⟩ 0 = vertexLocation x (dartOf k c) := by simp [walkPoint]
      rw [← h4, h3]
      simp only [edgePoint, P502.liftWalk, List.isEmpty_nil, ite_true, P418.uniformization_eq]
      rw [← P502.liftEdge_zero]
      rfl
    rw [h1]
    simp only [Nat.sub_self, Nat.cast_zero, mul_zero, add_zero] at hT ⊢
    rcases hb.eq_or_lt with h | h
    · rw [h, div_self hn'.ne']
      have he : w.steps.isEmpty = false := by
        rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff]; exact hn
      simp [walkPoint, he]
    · rw [walk_seg hw h (by rw [hT]) (by rw [hT]; linarith), hT, sub_self, h2]
  · set n := b - a with hnn
    have hn0 : 0 < n := by omega
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
    obtain ⟨i, hi, h1, h2⟩ : ∃ i < n, (i : ℝ) ≤ s * n ∧ s * n ≤ i + 1 := by
      rcases hs.2.eq_or_lt with rfl | h
      · refine ⟨n - 1, by omega, ?_, ?_⟩ <;> rw [one_mul, Nat.cast_sub hn0] <;> push_cast <;> linarith
      · have h0 : 0 ≤ s * n := mul_nonneg hs.1 hnr.le
        refine ⟨⌊s * n⌋₊, (Nat.floor_lt h0).2 (by nlinarith), Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩
    rw [walk_seg (part_valid hw hb) (by rw [hl]; exact hi) (by rw [hl]; exact h1) (by rw [hl]; exact h2),
      walk_seg hw (i := a + i) (by omega) (by rw [hT]; push_cast; linarith) (by rw [hT]; push_cast; linarith),
      part_at w hb hi, hl, hT]
    congr 1
    push_cast
    ring

/-- The walk between the first and the last of finitely many times, cut at vertices. -/
theorem subwalk {x : FiniteSample k} {w : WalkCode} (hw : w.Valid x) {ε : ℝ} (hε : 0 < ε) (hf : Fine x ε)
    {m : ℕ} (hm : 0 < m) {τ : Fin (m + 1) → ℝ} (hτ : Monotone τ) (h01 : ∀ i, τ i ∈ Icc (0 : ℝ) 1) :
    ∃ w' : WalkCode, w'.Valid x ∧ w'.steps.length ≤ w.steps.length ∧ ∃ σ : Fin (m + 1) → ℝ, Monotone σ ∧
      σ 0 = 0 ∧ σ (Fin.last m) = 1 ∧ (∀ i, dist (walkPoint x w' (σ i)) (walkPoint x w (τ i)) < ε) ∧
      ∀ i : Fin m, ∀ s ∈ Icc (σ i.castSucc) (σ i.succ), ∃ t ∈ Icc (τ i.castSucc) (τ i.succ),
        dist (walkPoint x w' s) (walkPoint x w t) < ε := by
  have hlast : Fin.last m ≠ 0 := by simp [Fin.ext_iff]; omega
  let f : Fin (m + 1) → ℝ := fun i => if i = 0 then 0 else 1
  have hfm : Monotone f := by
    intro i j hij
    simp only [f]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact zero_le_one
    · exact absurd (le_antisymm (h2 ▸ hij) (Fin.zero_le i)) h1
    · exact le_rfl
  have hf0 : f 0 = 0 := by simp [f]
  have hf1 : f (Fin.last m) = 1 := by simp [f, hlast]
  rcases Nat.eq_zero_or_pos w.steps.length with hn | hn
  · refine ⟨w, hw, le_rfl, f, hfm, hf0, hf1, fun i => ?_, fun i s _ => ⟨τ i.castSucc,
      ⟨le_rfl, hτ (Fin.castSucc_le_succ i)⟩, ?_⟩⟩
    all_goals rw [walk_empty x hn _ (τ _), dist_self]; exact hε
  have hn' : (0 : ℝ) < w.steps.length := by exact_mod_cast hn
  let a : Fin (m + 1) → ℕ := fun i => ⌊τ i * w.steps.length⌋₊
  have ha : Monotone a := fun i j hij => Nat.floor_le_floor (mul_le_mul_of_nonneg_right (hτ hij) hn'.le)
  have ha1 (i) : (a i : ℝ) ≤ τ i * w.steps.length := Nat.floor_le (mul_nonneg (h01 i).1 hn'.le)
  have ha2 (i) : τ i * w.steps.length ≤ a i + 1 := (Nat.lt_floor_add_one _).le
  have hal (i) : a i ≤ w.steps.length := by
    have : (a i : ℝ) ≤ w.steps.length := (ha1 i).trans (by nlinarith [(h01 i).2])
    exact_mod_cast this
  set A := a 0 with hA
  set B := a (Fin.last m) with hB
  have hAB : A ≤ B := ha (Fin.zero_le _)
  obtain ⟨σ, s1, s2, s3, s4⟩ : ∃ σ : Fin (m + 1) → ℝ, Monotone σ ∧ σ 0 = 0 ∧ σ (Fin.last m) = 1 ∧
      ∀ i, (A : ℝ) + σ i * (B - A : ℕ) = a i := by
    rcases hAB.eq_or_lt with h | h
    · refine ⟨f, hfm, hf0, hf1, fun i => ?_⟩
      have h1 : a i = A := le_antisymm (h ▸ ha (Fin.le_last i)) (ha (Fin.zero_le i))
      rw [h1, ← h]
      simp
    · have hr : (0 : ℝ) < (B - A : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt h
      refine ⟨fun i => ((a i : ℝ) - A) / (B - A : ℕ), fun i j hij => ?_, ?_, ?_, fun i => ?_⟩
      · exact div_le_div_of_nonneg_right (sub_le_sub_right (by exact_mod_cast ha hij) _) hr.le
      · simp [hA]
      · change ((B : ℝ) - A) / (B - A : ℕ) = 1
        rw [← Nat.cast_sub hAB]
        exact div_self hr.ne'
      · rw [div_mul_cancel₀ _ hr.ne']
        ring
  have s01 (i) : σ i ∈ Icc (0 : ℝ) 1 := ⟨s2 ▸ s1 (Fin.zero_le i), s3 ▸ s1 (Fin.le_last i)⟩
  have hdm (r : ℝ) : r / w.steps.length * w.steps.length = r := div_mul_cancel₀ _ hn'.ne'
  have hd1 {r : ℝ} (hr : r ≤ w.steps.length) : r / w.steps.length ≤ 1 := (div_le_one hn').2 hr
  refine ⟨w.part A B, part_valid hw (hal _), ?_, σ, s1, s2, s3, fun i => ?_, fun i s hs => ?_⟩
  · rw [part_length w (hal _)]
    exact (Nat.sub_le _ _).trans (hal _)
  · rw [part_point hw hAB (hal _) hn (s01 i), s4]
    exact near hw hε hf (c := a i) (hd1 (by exact_mod_cast hal i)) (h01 i).2 (by rw [hdm])
      (by rw [hdm]; linarith) (ha1 i) (ha2 i)
  · have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨(s01 _).1.trans hs.1, hs.2.trans (s01 _).2⟩
    rw [part_point hw hAB (hal _) hn hs01]
    set u := (A : ℝ) + s * (B - A : ℕ) with hu
    have hu1 : (a i.castSucc : ℝ) ≤ u := by
      rw [← s4, hu]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hs.1 (Nat.cast_nonneg _)) _
    have hu2 : u ≤ a i.succ := by
      rw [← s4, hu]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hs.2 (Nat.cast_nonneg _)) _
    have huN : u ≤ w.steps.length := hu2.trans (by exact_mod_cast hal i.succ)
    rcases le_total (τ i.castSucc * w.steps.length) u with h | h
    · refine ⟨u / w.steps.length, ⟨(le_div_iff₀ hn').2 h, (div_le_iff₀ hn').2 (hu2.trans (ha1 _))⟩, ?_⟩
      rw [dist_self]
      exact hε
    · refine ⟨τ i.castSucc, ⟨le_rfl, hτ (Fin.castSucc_le_succ i)⟩, ?_⟩
      exact near hw hε hf (c := a i.castSucc) (hd1 huN) (h01 _).2 (by rw [hdm]; exact hu1)
        (by rw [hdm]; exact h.trans (ha2 _)) (ha1 _) (ha2 _)

end CriticalFK.P570

#print axioms CriticalFK.P570.subwalk
