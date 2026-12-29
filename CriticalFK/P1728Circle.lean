import CriticalFK.P1176
import CriticalFK.P70InterfaceCircle

/-! P1728: the central ring in its natural parametrization, turned to the root: at the time `t` it is in the triangle of a letter `i` of the
ring word with `i / N` near `t`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1728
open ST1 S03 I01 P1176

theorem quotient_apply {X : Type} [TopologicalSpace X] [T2Space X] {m : ℕ} (hm : 0 < m) (q : Fin m × unitInterval → X)
    (hq : Continuous q) (hs : Function.Surjective q)
    (hf : ∀ a b, q a = q b ↔ P70.circleCoordinate a.1 a.2 = P70.circleCoordinate b.1 b.2) (i : Fin m) (s : unitInterval) :
    P70.circleQuotientHomeo hm q hq hs hf (((((i.val : ℝ) + s.val) / m : ℝ)) : AddCircle (1 : ℝ)) = q (i, s) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  unfold P70.circleQuotientHomeo
  dsimp only
  rw [Homeomorph.trans_apply, Homeomorph.symm_apply_eq]
  have h1 := (hf _ (i, s)).mp (hs (q (i, s))).choose_spec
  refine Eq.trans ?_ h1.symm
  rw [AddCircle.homeomorphAddCircle_apply_mk]
  unfold P70.circleCoordinate
  congr 1
  field_simp

/-- The interface circle at the place `i + s` of its labels. -/
theorem circle_apply {n : ℕ+} (M : Decorated n) (L : Interface M.1.val M.2) (i : Fin (P70.interfaceLabel M L).size) (s : unitInterval) :
    (P70.interfaceCircle M L ((((i.val : ℝ) + s.val) / (P70.interfaceLabel M L).size : ℝ) : AddCircle (1 : ℝ))).val =
      P70.orientedSegment M ((P70.interfaceLabel M L).flag i) s := by
  have : T2Space (FlagSphere M.1.val) := P70.flagSphere_t2 M.1.val
  have h := quotient_apply (P70.interfaceLabel M L).positive (P70.interfaceLabel M L).traceMap (P70.interfaceLabel M L).traceMap_continuous
    (P70.interfaceLabel M L).traceMap_surjective (P70.interfaceLabel M L).traceMap_fibers i s
  exact congrArg Subtype.val h

theorem label_iterate {n : ℕ+} {M : Decorated n} {L : Interface M.1.val M.2} (l : P70.InterfaceLabel M L) (i : Fin l.size) (a : ℕ) :
    l.flag ⟨(i.val + a) % l.size, Nat.mod_lt _ l.positive⟩ = (P70.interfaceNext M)^[a] (l.flag i) := by
  induction a with
  | zero => exact congrArg l.flag (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  | succ a ih =>
    rw [Function.iterate_succ_apply', ← ih, ← l.next]
    refine congrArg l.flag (Fin.ext ?_)
    simp only [P70.finiteSucc]
    rw [Nat.mod_add_mod, add_assoc]

section reads
variable {n : ℕ+} {M : Decorated n} {N : ℕ} {w : Fin N → Bool} {f : Fin N → Bool → ST1.Flag n}

theorem reads_bit (h : Reads M w f) (h0 : ∀ hN : 0 < N, (f ⟨0, hN⟩ true).2 = false) (i : Fin N) :
    (f i true).2 = false ∧ (f i false).2 = true := by
  have h1 : ∀ i, (f i true).2 = false := by
    refine fin_ind h0 fun i hi => ?_
    have h1 := h.other (cyclicNext i) false
    rw [Bool.not_false] at h1
    rw [h1, P70.seam_bit, h.link, P70.across_bit, hi]; rfl
  refine ⟨h1 i, ?_⟩
  have h2 := h.other i true
  rw [Bool.not_true] at h2
  rw [h2, P70.seam_bit, h1]; rfl

theorem next_false (h : Reads M w f) (h0 : ∀ hN : 0 < N, (f ⟨0, hN⟩ true).2 = false) (i : Fin N) :
    P70.interfaceNext M (f i false) = f i true := by
  unfold P70.interfaceNext
  rw [(reads_bit h h0 i).2]
  exact (h.other i false).symm

theorem next_true (h : Reads M w f) (h0 : ∀ hN : 0 < N, (f ⟨0, hN⟩ true).2 = false) (i : Fin N) :
    P70.interfaceNext M (f i true) = f (cyclicNext i) false := by
  unfold P70.interfaceNext
  rw [(reads_bit h h0 i).1]
  exact (h.link i).symm

theorem walk_even (h : Reads M w f) (h0 : ∀ hN : 0 < N, (f ⟨0, hN⟩ true).2 = false) (hN : 0 < N) (i : ℕ) :
    (P70.interfaceNext M)^[2 * i] (f ⟨0, hN⟩ false) = f ⟨i % N, Nat.mod_lt _ hN⟩ false := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show 2 * (i + 1) = (2 * i + 1) + 1 by ring, Function.iterate_succ_apply', Function.iterate_succ_apply', ih, next_false h h0,
      next_true h h0]
    refine congrArg (f · false) (Fin.ext ?_)
    simp only [cyclicNext]
    rw [Nat.mod_add_mod]

theorem walk_odd (h : Reads M w f) (h0 : ∀ hN : 0 < N, (f ⟨0, hN⟩ true).2 = false) (hN : 0 < N) (i : ℕ) :
    (P70.interfaceNext M)^[2 * i + 1] (f ⟨0, hN⟩ false) = f ⟨i % N, Nat.mod_lt _ hN⟩ true := by
  rw [Function.iterate_succ_apply', walk_even h h0, next_false h h0]

/-- The loop has two flags for each letter. -/
theorem label_size (h : Reads M w f) (h0 : ∀ hN : 0 < N, (f ⟨0, hN⟩ true).2 = false) (hinj : ∀ i j b, f i b = f j b → i = j) (hN : 0 < N)
    {L : Interface M.1.val M.2} (l : P70.InterfaceLabel M L) (i0 : Fin l.size) (hi : l.flag i0 = f ⟨0, hN⟩ false) : l.size = 2 * N := by
  apply le_antisymm
  · have h1 := label_iterate l i0 (2 * N)
    rw [hi, walk_even h h0 hN N] at h1
    have h2 : (⟨N % N, Nat.mod_lt _ hN⟩ : Fin N) = ⟨0, hN⟩ := Fin.ext (Nat.mod_self N)
    rw [h2, ← hi] at h1
    have h3 := congrArg Fin.val (l.injective h1)
    have h4 : i0.val + 2 * N ≡ i0.val + 0 [MOD l.size] := by
      unfold Nat.ModEq
      rw [add_zero, Nat.mod_eq_of_lt i0.isLt]; exact h3
    have h5 := Nat.ModEq.add_left_cancel' _ h4
    exact Nat.le_of_dvd (by omega) ((Nat.modEq_zero_iff_dvd).1 h5)
  · let g : Fin (2 * N) → Fin l.size := fun a => ⟨(i0.val + a.val) % l.size, Nat.mod_lt _ l.positive⟩
    have hg : Function.Injective g := by
      intro a b hab
      have h1 := congrArg l.flag hab
      change l.flag ⟨_, _⟩ = l.flag ⟨_, _⟩ at h1
      rw [label_iterate, label_iterate, hi] at h1
      have ha := a.isLt
      have hb := b.isLt
      have key : ∀ c : ℕ, c < 2 * N → ∃ hc : c / 2 < N, (P70.interfaceNext M)^[c] (f ⟨0, hN⟩ false) = f ⟨c / 2, hc⟩ (decide (c % 2 = 1)) := by
        intro c hc
        have hc' : c / 2 < N := by omega
        refine ⟨hc', ?_⟩
        rcases Nat.mod_two_eq_zero_or_one c with h2 | h2
        · have h3 := walk_even h h0 hN (c / 2)
          rw [show 2 * (c / 2) = c by omega] at h3
          rw [h3, h2]
          exact congrArg (f · false) (Fin.ext (Nat.mod_eq_of_lt hc'))
        · have h3 := walk_odd h h0 hN (c / 2)
          rw [show 2 * (c / 2) + 1 = c by omega] at h3
          rw [h3, h2]
          exact congrArg (f · true) (Fin.ext (Nat.mod_eq_of_lt hc'))
      obtain ⟨a1, a2⟩ := key a ha
      obtain ⟨b1, b2⟩ := key b hb
      rw [a2, b2] at h1
      have hbit := congrArg Prod.snd h1
      have hb1 : ∀ i b, (f i b).2 = !b := fun i b => by
        cases b
        · exact (reads_bit h h0 i).2
        · exact (reads_bit h h0 i).1
      rw [hb1, hb1] at hbit
      have hbit' : (decide (a.val % 2 = 1)) = decide (b.val % 2 = 1) := by simpa using hbit
      rw [hbit'] at h1
      have h5 := congrArg Fin.val (hinj _ _ _ h1)
      have h6 := decide_eq_decide.1 hbit'
      dsimp only at h5
      exact Fin.ext (by omega)
    simpa using Fintype.card_le_of_injective g hg

/-- **The natural parametrization follows the letters.** -/
theorem circle_letters (h : Reads M w f) (h0 : ∀ hN : 0 < N, (f ⟨0, hN⟩ true).2 = false) (hinj : ∀ i j b, f i b = f j b → i = j) (hN : 0 < N)
    {L : Interface M.1.val M.2} (hL : (interfaceGraph M.1.val M.2).connectedComponentMk (f ⟨0, hN⟩ true) = L) :
    ∃ c : ℝ, ∀ t ∈ Ico (0 : ℝ) 1, ∃ (i : Fin N) (b : Bool) (p : Triangle), |(i.val : ℝ) / N - t| ≤ 1 / N ∧
      (P70.interfaceCircle M L ((t + c : ℝ) : AddCircle (1 : ℝ))).val = flagInclusion M.1.val (f i b) p := by
  set l := P70.interfaceLabel M L with hl
  have h1 : (interfaceGraph M.1.val M.2).connectedComponentMk (f ⟨0, hN⟩ false) = L := by
    rw [← hL, SimpleGraph.ConnectedComponent.eq]
    refine SimpleGraph.Adj.reachable ?_
    rw [← P70.interfacePerm_graph]
    refine ⟨fun he => ?_, .inl (next_false h h0 _)⟩
    have h2 := congrArg Prod.snd he
    rw [(reads_bit h h0 _).1, (reads_bit h h0 _).2] at h2
    cases h2
  obtain ⟨i0, hi0⟩ := l.surjective _ h1
  have hsz := label_size h h0 hinj hN l i0 hi0
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : (l.size : ℝ) = 2 * N := by rw [hsz]; push_cast; ring
  refine ⟨i0.val / l.size, fun t ht => ?_⟩
  set a := ⌊t * l.size⌋₊ with had
  have e1 : (a : ℝ) ≤ t * l.size := Nat.floor_le (mul_nonneg ht.1 (Nat.cast_nonneg _))
  have e2 : t * l.size < a + 1 := Nat.lt_floor_add_one _
  have e3 : a < 2 * N := by
    have : (a : ℝ) < 2 * N := by
      refine e1.trans_lt ?_
      rw [hm]; nlinarith [ht.2]
    exact_mod_cast this
  let s : unitInterval := ⟨t * l.size - a, by linarith, by linarith⟩
  have h2 := circle_apply M L ⟨(i0.val + a) % l.size, Nat.mod_lt _ l.positive⟩ s
  have h3 : ((((((i0.val + a) % l.size : ℕ) : ℝ) + s.val) / l.size : ℝ) : AddCircle (1 : ℝ)) = ((t + i0.val / l.size : ℝ) : AddCircle (1 : ℝ)) := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, (i0.val + a) % l.size + l.size * k = i0.val + a := ⟨_, Nat.mod_add_div _ _⟩
    have hd : (((i0.val + a) % l.size : ℕ) : ℝ) = i0.val + a - l.size * k := by
      have h4 : (((i0.val + a) % l.size : ℕ) : ℝ) + l.size * k = i0.val + a := by exact_mod_cast hk
      linarith
    have hm0 : (l.size : ℝ) ≠ 0 := by rw [hm]; positivity
    have e : ((((i0.val + a) % l.size : ℕ) : ℝ) + s.val) / l.size = (t + i0.val / l.size) + ((-(k : ℤ) : ℤ) : ℝ) * 1 := by
      rw [hd]
      change (_ + (t * l.size - a)) / _ = _
      push_cast
      field_simp
      ring
    rw [e, AddCircle.coe_add, ← zsmul_eq_mul, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  have h4 := label_iterate l i0 a
  rw [hi0] at h4
  have hc' : a / 2 < N := by omega
  have key : ∃ b, (P70.interfaceNext M)^[a] (f ⟨0, hN⟩ false) = f ⟨a / 2, hc'⟩ b := by
    rcases Nat.mod_two_eq_zero_or_one a with h5 | h5
    · have h6 := walk_even h h0 hN (a / 2)
      rw [show 2 * (a / 2) = a by omega] at h6
      exact ⟨false, h6.trans (congrArg (f · false) (Fin.ext (Nat.mod_eq_of_lt hc')))⟩
    · have h6 := walk_odd h h0 hN (a / 2)
      rw [show 2 * (a / 2) + 1 = a by omega] at h6
      exact ⟨true, h6.trans (congrArg (f · true) (Fin.ext (Nat.mod_eq_of_lt hc')))⟩
  obtain ⟨b, hb⟩ := key
  refine ⟨⟨a / 2, hc'⟩, b, segmentPoint M.2 (f ⟨a / 2, hc'⟩ b) (P70.orientedParameter (f ⟨a / 2, hc'⟩ b) s), ?_, ?_⟩
  · have h5 : (2 * (a / 2 : ℕ) : ℝ) ≤ a := by exact_mod_cast (show 2 * (a / 2) ≤ a by omega)
    have h6 : (a : ℝ) ≤ 2 * (a / 2 : ℕ) + 1 := by exact_mod_cast (show a ≤ 2 * (a / 2) + 1 by omega)
    rw [hm] at e1 e2
    have h7 : (((a / 2 : ℕ) : ℝ) / N - t) = ((a / 2 : ℕ) - t * N) / N := by field_simp
    rw [h7, abs_div, abs_of_pos hN']
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hN'.le
  · rw [← h3]
    refine h2.trans ?_
    change P70.orientedSegment M (l.flag _) s = _
    rw [h4, hb]
    rfl

end reads

end CriticalFK.P1728
#print axioms CriticalFK.P1728.circle_letters
