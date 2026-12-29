import CriticalFK.P881Defs

/-! Pure algebra: solving for the target marks one generation after the other,
and affine expressions for the operations of `P881Defs`. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P881
open I01

theorem map_eq_of_support {d : ℕ} (f : IntVec d →ₗ[ℤ] ℤ) (y y' : IntVec d)
    (h : ∀ i, y i ≠ y' i → f (Pi.single i 1) = 0) : f y = f y' := by
  have key : ∀ v : IntVec d, f v = ∑ i, v i * f (Pi.single i 1) := by
    intro v
    conv_lhs => rw [← LinearMap.sum_single_apply (fun _ : Fin d => ℤ) v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (v i) : IntVec d) = v i • Pi.single i (1 : ℤ) := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul, smul_eq_mul]
  rw [key y, key y']
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : y i = y' i
  · rw [hi]
  · rw [h i hi, mul_zero, mul_zero]

/-- Each address in A has a coordinate of its own; its equation involves other
such coordinates of strictly shorter addresses only. Then all are solvable,
and the other coordinates may be prescribed. -/
theorem solve_marks {α : Type} {d : ℕ} (A : α → Prop) (len : α → ℕ) (t : α → Fin d)
    (ht : ∀ a a', A a → A a' → t a = t a' → a = a')
    (s : α → ℤ) (hs : ∀ a, A a → s a = 1 ∨ s a = -1)
    (f : α → IntVec d →ₗ[ℤ] ℤ) (κ : α → ℤ)
    (hf : ∀ a a', A a → A a' → len a ≤ len a' → f a (Pi.single (t a') 1) = 0)
    (base : IntVec d) (N : ℕ) : ∃ y : IntVec d,
      (∀ i, (∀ a, A a → t a ≠ i) → y i = base i) ∧
      ∀ a, A a → len a < N → s a * y (t a) + (f a y + κ a) = 0 := by
  induction N with
  | zero => exact ⟨base, fun _ _ => rfl, fun a _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨y, hy, hq⟩ := ih
    let y' : IntVec d := fun i =>
      if h : ∃ a, A a ∧ len a = N ∧ t a = i then
        -(s h.choose * (f h.choose y + κ h.choose)) else y i
    have hv : ∀ a, A a → len a = N → y' (t a) = -(s a * (f a y + κ a)) := by
      intro a ha hl
      have h : ∃ b, A b ∧ len b = N ∧ t b = t a := ⟨a, ha, hl, rfl⟩
      have he : h.choose = a := ht _ _ h.choose_spec.1 ha h.choose_spec.2.2
      simp only [y', dite_eq_left h, he]
    have hn : ∀ i, (¬ ∃ a, A a ∧ len a = N ∧ t a = i) → y' i = y i := by
      intro i h
      simp only [y', dite_eq_right h]
    have hfe : ∀ a, A a → len a ≤ N → f a y' = f a y := by
      intro a ha hl
      refine map_eq_of_support _ _ _ fun i hi => ?_
      by_contra hne
      by_cases h : ∃ b, A b ∧ len b = N ∧ t b = i
      · obtain ⟨b, hb, hbl, rfl⟩ := h
        exact hne (hf a b ha hb (hbl ▸ hl))
      · exact hi (hn i h)
    refine ⟨y', fun i hi => ?_, fun a ha hl => ?_⟩
    · rw [hn i (fun ⟨a, ha, _, h⟩ => hi a ha h)]
      exact hy i hi
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h | h
      · rw [hfe a ha h.le, hn]
        · exact hq a ha h
        · rintro ⟨b, hb, hbl, hbt⟩
          have := ht _ _ hb ha hbt
          subst this
          omega
      · rw [hfe a ha h.le, hv a ha h]
        rcases hs a ha with h1 | h1 <;> rw [h1] <;> ring

/-- An integer function of the coordinates which is given by an expression. -/
def Aff (c : FiniteChartCode)
    (F : IntVec c.key.schema.first.length → IntVec c.key.schema.chunks → ℤ) : Prop :=
  ∃ e : Expr c, ∀ Y E, e.eval Y E = F Y E

variable {c : FiniteChartCode}

theorem Aff.expr (e : Expr c) : Aff c (fun Y E => e.eval Y E) := ⟨e, fun _ _ => rfl⟩
theorem Aff.const (n : ℤ) : Aff c (fun _ _ => n) := ⟨.unit n, fun _ _ => rfl⟩
theorem Aff.add {F G} (hF : Aff c F) (hG : Aff c G) : Aff c (fun Y E => F Y E + G Y E) := by
  obtain ⟨e, he⟩ := hF
  obtain ⟨g, hg⟩ := hG
  exact ⟨.add e g, fun Y E => by simp only [S12.SlotExpression.eval, he, hg]⟩
theorem Aff.neg {F} (hF : Aff c F) : Aff c (fun Y E => -F Y E) := by
  obtain ⟨e, he⟩ := hF
  exact ⟨.neg e, fun Y E => by simp only [S12.SlotExpression.eval, he]⟩
theorem Aff.sub {F G} (hF : Aff c F) (hG : Aff c G) : Aff c (fun Y E => F Y E - G Y E) := by
  simpa only [sub_eq_add_neg] using hF.add hG.neg
theorem Aff.sum {ι : Type} (T : Finset ι) {F : ι → _ → _ → ℤ} (h : ∀ i, Aff c (F i)) :
    Aff c (fun Y E => ∑ i ∈ T, F i Y E) := by
  induction T using Finset.induction_on with
  | empty => simpa using Aff.const (c := c) 0
  | insert a T ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih
theorem Aff.first (i) : Aff c (fun Y _ => Y i) := ⟨.first i, fun _ _ => rfl⟩
theorem Aff.val (k : S12.CoordinateKey) : Aff c (fun Y _ => val c Y k) := by
  unfold P881.val
  split
  · exact Aff.first _
  · exact Aff.const 0
theorem Aff.disc (r : ℕ) : Aff c (fun _ E => disc c E r) := by
  unfold P881.disc
  split
  · exact ⟨.discrepancy _, fun _ _ => rfl⟩
  · exact Aff.const 0
theorem Aff.outerTotal (R i) : Aff c (fun Y _ => outerTotal c R Y i) :=
  Aff.sum _ fun _ => Aff.val _
theorem Aff.size (R) (k : Source) : Aff c (fun Y E => k.size c R Y E) := by
  cases k with
  | bridge i => exact Aff.val _
  | outer i => exact Aff.outerTotal R i
  | inner i => exact Aff.sum _ fun _ => (Aff.val _).add (Aff.disc _)

/-- The lengths after n operations are affine if the lengths at birth are. -/
theorem Aff.run (R : ℕ → Finset ℕ) (ops : List Op) {L M} (hL : Aff c L) (hM : Aff c M) (n : ℕ) :
    Aff c (fun Y E => (run c R Y ops (L Y E, M Y E) n).1) ∧
    Aff c (fun Y E => (run c R Y ops (L Y E, M Y E) n).2) := by
  induction n with
  | zero => exact ⟨hL, hM⟩
  | succ n ih =>
    simp only [P881.run]
    cases ops[n]? with
    | none => exact ih
    | some o =>
      cases o with
      | sweep i => exact ⟨ih.1.add (Aff.val _), ih.2.add (Aff.val _)⟩
      | bridge i s =>
        cases s
        · exact ⟨ih.1.add ((Aff.val _).neg.sub (Aff.const 2)), ih.2⟩
        · exact ⟨ih.1, ih.2.add ((Aff.val _).neg.sub (Aff.const 2))⟩
      | ring i s =>
        cases s
        · exact ⟨ih.1.add ((Aff.outerTotal _ _).sub (Aff.const 2)), ih.2⟩
        · exact ⟨ih.1, ih.2.add ((Aff.outerTotal _ _).sub (Aff.const 2))⟩

section value
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {z : Ω × MosaicMarks}

theorem ValueAt.of_aff {f : Obs} {F} (hF : Aff c F)
    (h : ∀ᶠ j in atTop, obsAt p z f j = F (coordY p c z j) (coordE p c z j))
    (y : IntVec c.key.schema.first.length) : ValueAt p c z f y (F y 0) := by
  obtain ⟨e, he⟩ := hF
  exact ⟨e, h.mono fun j hj => hj.trans (he _ _).symm, he _ _⟩
end value

end CriticalFK.P881
