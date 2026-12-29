import CriticalFK.P1345Near

/-! P1345: a formal point (y,δ) at which the whole history is bounded, for δ = 0
and for every unit discrepancy δ. This is `P881.exists_normal` with a discrepancy. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P1345
open I01 P881

section value
variable {Ω : Type} [MeasurableSpace Ω] (p : PrimaryData Ω) (c : FiniteChartCode)
  (z : Ω × MosaicMarks)

/-- The value of an observed integer at the formal point (y,δ). -/
def ValueOn (f : Obs) (y : IntVec c.key.schema.first.length)
    (δ : IntVec c.key.schema.chunks) (n : ℤ) : Prop :=
  ∃ e, Reads p c z f e ∧ e.eval y δ = n

/-- `P881.Normal` at a point with a discrepancy. The only differences: the inner side of
a ring has two or three bases, and the right length at a birth is zero or one. -/
structure NormalOn (δ : IntVec c.key.schema.chunks) (y : IntVec c.key.schema.first.length) :
    Prop where
  outer : ∀ i r, c.key.schema.first[i] = .outer r → 0 ≤ y i ∧ y i ≤ 2
  sweep : ∀ i r, c.key.schema.first[i] = .sweepLeft r ∨ c.key.schema.first[i] = .sweepRight r →
    |y i| ≤ 10
  bridge : ∀ i r, c.key.schema.first[i] = .bridge r → y i = 2
  source : ∀ i b, c.key.schema.first[i] = .freshMark b 0 → y i = 0
  ring : ∀ i r, (reqs c)[i]? = some r → r.isChunk = true → outerTotal c (ringOf p c z) y i = 2
  inner : ∀ i r, (reqs c)[i]? = some r → r.isChunk = true →
    innerTotal c (ringOf p c z) y δ i = 2 ∨ innerTotal c (ringOf p c z) y δ i = 3
  birth : ∀ a, Active c a → ValueOn p c z (fun x P m => (birth a x P m).1) y δ 0 ∧
    ∃ n : ℤ, (n = 0 ∨ n = 1) ∧ ValueOn p c z (fun x P m => (birth a x P m).2) y δ n
  jump : ∀ i r, (reqs c)[i]? = some r → r.isJump = true →
    ValueOn p c z (fun x P m => (before c i x P m).1) y δ 1 ∧
    ValueOn p c z (fun x P m => (before c i x P m).2) y δ 0
  state : ∀ i r, (reqs c)[i]? = some r → explores r = true → ∃ l l' u u' : ℤ,
    (|l| ≤ 10 ∧ |l'| ≤ 10 ∧ |u| ≤ 10 ∧ |u'| ≤ 10) ∧
    ValueOn p c z (fun x P m => (before c i x P m).1) y δ l ∧
    ValueOn p c z (fun x P m => (before c i x P m).2) y δ l' ∧
    ValueOn p c z (fun x P m => (after c i x P m).1) y δ u ∧
    ValueOn p c z (fun x P m => (after c i x P m).2) y δ u'
  terminal : ∀ i a t, (reqs c)[i]? = some (.terminal a t) →
    ∃ n : ℤ, |n| ≤ 10 ∧ ValueOn p c z (terminalSize c i) y δ n
end value

section main
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode}
  {z : Ω × MosaicMarks} {δ : IntVec c.key.schema.chunks}

theorem ValueOn.of_aff {f : Obs} {F} (hF : Aff c F)
    (h : ∀ᶠ j in atTop, obsAt p z f j = F (coordY p c z j) (coordE p c z j))
    (y : IntVec c.key.schema.first.length) : ValueOn p c z f y δ (F y δ) := by
  obtain ⟨e, he⟩ := hF
  exact ⟨e, h.mono fun j hj => hj.trans (he _ _).symm, he _ _⟩

theorem ValueOn.add {f g : Obs} {y : IntVec c.key.schema.first.length} {n n' : ℤ}
    (h : ValueOn p c z f y δ n) (h' : ValueOn p c z g y δ n') :
    ValueOn p c z (fun x P m => f x P m + g x P m) y δ (n + n') := by
  obtain ⟨e, he, hn⟩ := h
  obtain ⟨e', he', hn'⟩ := h'
  exact ⟨.add e e', (he.and he').mono fun j hj => congrArg₂ (· + ·) hj.1 hj.2,
    congrArg₂ (· + ·) hn hn'⟩

theorem ValueOn.congr {f g : Obs} {y : IntVec c.key.schema.first.length} {n : ℤ}
    (h : ValueOn p c z f y δ n) (hg : ∀ᶠ j in atTop, obsAt p z g j = obsAt p z f j) :
    ValueOn p c z g y δ n := by
  obtain ⟨e, he, hn⟩ := h
  exact ⟨e, (he.and hg).mono fun j hj => hj.2.trans hj.1, hn⟩

/-- The point y with the prescribed states along the histories H. -/
structure SolvedOn (p : PrimaryData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks)
    (δ : IntVec c.key.schema.chunks) (H : S12.Address → List Op) (Q : S12.Address → ℤ)
    (y : IntVec c.key.schema.first.length) : Prop where
  walk : ∀ a, Active c a → Walk p c z a (H a)
  small : ∀ a, Q a = 0 ∨ Q a = 1
  based : BasedFrom p c z H Q y
  state : ∀ a, Active c a → ∀ n, n ≤ (H a).length →
      ∀ f : PalmSample → ℝ → MosaicMarks → ℤ × ℤ,
      (∀ᶠ j in atTop, f (p.finite j z.1) (p.scale j) z.2 =
        run c (ringOf p c z) (coordY p c z j) (H a)
          (birth a (p.finite j z.1) (p.scale j) z.2) n) →
      ValueOn p c z (fun x P m => (f x P m).1) y δ (virtFrom (Q a) (H a) n).1 ∧
      ValueOn p c z (fun x P m => (f x P m).2) y δ (virtFrom (Q a) (H a) n).2
  start : ∀ i a, (reqs c)[i]? = some (.terminal a .start) →
    ∃ n : ℤ, |n| ≤ 10 ∧ ValueOn p c z (terminalSize c i) y δ n

theorem exists_solvedOn (hδ : UnitPoint c δ) (hW : Walks p c z) (hB : Births p c z) :
    ∃ H Q y, SolvedOn p c z δ H Q y := by
  let H : S12.Address → List Op := fun a => if h : Active c a then (hW a h).choose else []
  have hH : ∀ a, Active c a → Walk p c z a (H a) := by
    intro a ha
    simp only [H, dite_eq_left ha]
    exact (hW a ha).choose_spec
  obtain ⟨t, hinj, hkey, hbirth, hterm⟩ := hB
  let S (a : S12.Address) (q : ℤ × Expr c × Source) : Prop :=
    (q.1 = 1 ∨ q.1 = -1) ∧ q.2.2.Valid c ∧
      (∀ a', Active c a' → a.length ≤ a'.length →
        q.2.1.compile.first (Pi.single (t a') 1) = 0) ∧
      ∀ᶠ j in atTop,
        (birth a (p.finite j z.1) (p.scale j) z.2).1 =
          q.1 * coordY p c z j (t a) + q.2.1.eval (coordY p c z j) (coordE p c z j) ∧
        (birth a (p.finite j z.1) (p.scale j) z.2).1 +
          (birth a (p.finite j z.1) (p.scale j) z.2).2 + 2 =
          q.2.2.size c (ringOf p c z) (coordY p c z j) (coordE p c z j)
  have hex : ∀ a, ∃ q, Active c a → S a q := by
    intro a
    by_cases ha : Active c a
    · obtain ⟨s, g, k, h⟩ := hbirth a ha
      exact ⟨(s,g,k), fun _ => h⟩
    · exact ⟨(1,.unit 0,.bridge 0), fun h => absurd h ha⟩
  choose q hq using hex
  let Q : S12.Address → ℤ := fun a => sourceExtra c (ringOf p c z) δ (q a).2.2
  let b : IntVec c.key.schema.first.length :=
    fun i => baseFrom c H Q (ringOf p c z) c.key.schema.first[i]
  -- one bound for the lengths of all active addresses
  obtain ⟨N, hN⟩ : ∃ N, ∀ a, Active c a → a.length < N := by
    refine ⟨(((reqs c).map fun r => r.address.length).sum) + 1, ?_⟩
    rintro a ⟨r, hr, rfl, _⟩
    exact Nat.lt_succ_of_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (f := fun r : MosaicRequest => r.address.length) hr))
  obtain ⟨y, hyb, hys⟩ := solve_marks (Active c) List.length t hinj (fun a => (q a).1)
    (fun a ha => (hq a ha).1) (fun a => (q a).2.1.compile.first)
    (fun a => (q a).2.1.compile.discrepancy δ + (q a).2.1.compile.constant)
    (fun a a' ha ha' => (hq a ha).2.2.1 a' ha') b N
  have hy : BasedFrom p c z H Q y := by
    intro i hi
    refine hyb i fun a ha h => ?_
    obtain ⟨b, n, hk⟩ := hkey a ha
    subst h
    exact hi b n hk
  have hgval : ∀ a, (q a).2.1.eval y δ = (q a).2.1.compile.first y +
      ((q a).2.1.compile.discrepancy δ + (q a).2.1.compile.constant) := by
    intro a
    rw [← S12.compile_eval, S12.IntegerRow.eval, add_assoc]
  -- the birth lengths as affine functions, with the values (0, Q a) at (y,δ)
  let L (a : S12.Address) (Y : IntVec c.key.schema.first.length)
      (E : IntVec c.key.schema.chunks) : ℤ := (q a).1 * Y (t a) + (q a).2.1.eval Y E
  let M (a : S12.Address) (Y : IntVec c.key.schema.first.length)
      (E : IntVec c.key.schema.chunks) : ℤ :=
    (q a).2.2.size c (ringOf p c z) Y E - 2 - L a Y E
  have hLa : ∀ a, Active c a → Aff c (L a) := by
    intro a ha
    refine Aff.add ?_ (Aff.expr _)
    rcases (hq a ha).1 with h | h
    · simpa only [h, one_mul] using Aff.first (c := c) (t a)
    · simpa only [h, neg_mul, one_mul] using (Aff.first (c := c) (t a)).neg
  have hMa : ∀ a, Active c a → Aff c (M a) := fun a ha =>
    ((Aff.size _ _).sub (Aff.const 2)).sub (hLa a ha)
  have hL0 : ∀ a, Active c a → L a y δ = 0 := by
    intro a ha
    simp only [L, hgval]
    exact hys a ha (hN a ha)
  have hM0 : ∀ a, Active c a → M a y δ = Q a := by
    intro a ha
    simp only [M, hL0 a ha, hy.size (hq a ha).2.1, Q]
    ring
  have hbr : ∀ a, Active c a → ∀ᶠ j in atTop,
      birth a (p.finite j z.1) (p.scale j) z.2 =
        (L a (coordY p c z j) (coordE p c z j), M a (coordY p c z j) (coordE p c z j)) := by
    intro a ha
    refine (hq a ha).2.2.2.mono fun j hj => Prod.ext hj.1 ?_
    have h1 := hj.1
    have h2 := hj.2
    simp only [M, L]
    omega
  refine ⟨H, Q, y, hH, fun a => sourceExtra_bound hδ _, hy, fun a ha n hn f hf => ?_,
    fun i a h => ?_⟩
  · have hA := Aff.run (ringOf p c z) (H a) (hLa a ha) (hMa a ha) n
    have hr := hy.run (hH a ha) n hn
    have hf' := (hf.and (hbr a ha)).mono fun j hj => hj.1.trans (by rw [hj.2])
    have h1 := ValueOn.of_aff (δ := δ) (f := fun x P m => (f x P m).1) hA.1
      (hf'.mono fun j hj => congrArg Prod.fst hj) y
    have h2 := ValueOn.of_aff (δ := δ) (f := fun x P m => (f x P m).2) hA.2
      (hf'.mono fun j hj => congrArg Prod.snd hj) y
    simp only [hL0 a ha, hM0 a ha, hr] at h1 h2
    exact ⟨h1, h2⟩
  · obtain ⟨k, hk, hs⟩ := hterm i a h
    refine ⟨_, ?_, ValueOn.of_aff (δ := δ) (f := terminalSize c i)
      (Aff.size (ringOf p c z) k) hs y⟩
    rw [hy.size hk]
    rcases sourceExtra_bound (p := p) (z := z) hδ k with h | h <;> rw [h] <;> norm_num

theorem SolvedOn.jump {H Q y} (h : SolvedOn p c z δ H Q y) {i : ℕ} {r : MosaicRequest}
    (hi : (reqs c)[i]? = some r) (hr : r.isJump = true) :
    ValueOn p c z (fun x P m => (before c i x P m).1) y δ 1 ∧
    ValueOn p c z (fun x P m => (before c i x P m).2) y δ 0 := by
  have ha := active_of hi (explores_of_jump hr)
  have hw := h.walk _ ha
  obtain ⟨n, o, ho, hin⟩ := hw.all i r hi rfl (.inl hr)
  have hj : o.isJump := by
    cases o with
    | sweep k =>
      obtain ⟨t, u, hk⟩ := hw.belongs _ (List.mem_of_getElem? ho)
      obtain rfl : i = k := Finset.mem_singleton.mp hin
      rw [Option.some.inj (hi.symm.trans hk)] at hr
      exact absurd hr (by simp [MosaicRequest.isJump])
    | bridge => trivial
    | ring => trivial
  have hv : virtFrom (Q r.address) (H r.address) n = (1,0) := by
    obtain ⟨m, k, rfl, hm⟩ := hw.spaced n o ho hj
    simp only [virtFrom_succ, virt, hm]
    exact ite_eq_left ⟨o, ho, hj⟩
  have := h.state _ ha n (Nat.le_of_succ_le (getElem_lt ho)) (before c i)
    ((hw.lengths n o ho i hin).mono fun j hj => hj.1)
  rwa [hv] at this

theorem ten {q : ℤ} (hq : q = 0 ∨ q = 1) (l : List Op) (n : ℕ) :
    |(virtFrom q l n).1| ≤ 10 ∧ |(virtFrom q l n).2| ≤ 10 :=
  ⟨(virtFrom_bound hq l n).1.trans (by norm_num), (virtFrom_bound hq l n).2.trans (by norm_num)⟩

theorem SolvedOn.bounds {H Q y} (h : SolvedOn p c z δ H Q y) {i : ℕ} {r : MosaicRequest}
    (hi : (reqs c)[i]? = some r) (hr : explores r = true) : ∃ l l' u u' : ℤ,
    (|l| ≤ 10 ∧ |l'| ≤ 10 ∧ |u| ≤ 10 ∧ |u'| ≤ 10) ∧
    ValueOn p c z (fun x P m => (before c i x P m).1) y δ l ∧
    ValueOn p c z (fun x P m => (before c i x P m).2) y δ l' ∧
    ValueOn p c z (fun x P m => (after c i x P m).1) y δ u ∧
    ValueOn p c z (fun x P m => (after c i x P m).2) y δ u' := by
  have ha := active_of hi hr
  have hw := h.walk _ ha
  have hb := ten (h.small r.address) (H r.address)
  rcases explores_cases hr with hk | ⟨t, ht, hk⟩
  · obtain ⟨n, o, ho, hin⟩ := hw.all i r hi rfl hk
    have hl := hw.lengths n o ho i hin
    have h1 := h.state _ ha n (Nat.le_of_succ_le (getElem_lt ho)) (before c i)
      (hl.mono fun j hj => hj.1)
    have h2 := h.state _ ha (n+1) (getElem_lt ho) (after c i) (hl.mono fun j hj => hj.2)
    exact ⟨_, _, _, _, ⟨(hb _).1, (hb _).2, (hb _).1, (hb _).2⟩, h1.1, h1.2, h2.1, h2.2⟩
  · have hl := hw.terminal i t (hi.trans (congrArg some hk)) ht
    have h1 := h.state _ ha _ le_rfl (before c i) (hl.mono fun j hj => hj.1)
    have h2 := h.state _ ha _ le_rfl (after c i) (hl.mono fun j hj => hj.2.1)
    exact ⟨_, _, _, _, ⟨(hb _).1, (hb _).2, (hb _).1, (hb _).2⟩, h1.1, h1.2, h2.1, h2.2⟩

theorem SolvedOn.terminal {H Q y} (h : SolvedOn p c z δ H Q y) {i : ℕ} {a : S12.Address}
    {t : MosaicTime} (hi : (reqs c)[i]? = some (.terminal a t)) :
    ∃ n : ℤ, |n| ≤ 10 ∧ ValueOn p c z (terminalSize c i) y δ n := by
  by_cases ht : t = .start
  · subst ht
    exact h.start i a hi
  · have ha : Active c a := active_of hi (explores_terminal ht)
    have hl := (h.walk a ha).terminal i t hi ht
    have hs := h.state a ha _ le_rfl (after c i) (hl.mono fun j hj => hj.2.1)
    have h2 : ValueOn p c z (fun _ _ _ => 2) y δ 2 := ⟨.unit 2, .of_forall fun _ => rfl, rfl⟩
    refine ⟨_, ?_, ((hs.1.add hs.2).add h2).congr (hl.mono fun j hj => ?_)⟩
    · have := virtFrom_bound (h.small a) (H a) (H a).length
      simp only [abs_le] at *
      omega
    · rw [hj.2.2, ← hj.2.1]
      rfl

theorem SolvedOn.normal {H Q y} (hδ : UnitPoint c δ) (h : SolvedOn p c z δ H Q y) :
    NormalOn p c z δ y where
  outer i r hk := by
    rw [h.based i (by simp [hk]), hk]
    simp only [baseFrom]
    split <;> norm_num
  sweep i r hk := by
    rcases hk with hk | hk <;> rw [h.based i (by simp [hk]), hk]
    · exact (changeFrom_bound c H h.small r).1
    · exact (changeFrom_bound c H h.small r).2
  bridge i r hk := by
    rw [h.based i (by simp [hk]), hk]
    rfl
  source i b hk := by
    rw [h.based i (by simp [hk]), hk]
    rfl
  ring i r hi hr := h.based.outerTotal hi hr
  inner i r hi hr := by
    rw [h.based.innerTotal hi hr]
    rcases extra_bound (p := p) (z := z) hδ i with h | h <;> rw [h] <;> norm_num
  birth a ha := by
    have := h.state a ha 0 (Nat.zero_le _) (birth a) (.of_forall fun _ => rfl)
    exact ⟨this.1, Q a, h.small a, this.2⟩
  jump _ _ hi hr := h.jump hi hr
  state _ _ hi hr := h.bounds hi hr
  terminal _ _ _ hi := h.terminal hi

/-- For every unit discrepancy there is a point at which all lengths are bounded. -/
theorem exists_normalOn (hδ : UnitPoint c δ) (hW : Walks p c z) (hB : Births p c z) :
    ∃ y, NormalOn p c z δ y := by
  obtain ⟨H, Q, y, h⟩ := exists_solvedOn hδ hW hB
  exact ⟨y, h.normal hδ⟩

/-- The normal points of P881 are the ones without discrepancy. -/
theorem normalOn_zero {y} (h : Normal p c z y) : NormalOn p c z 0 y where
  outer := h.outer
  sweep := h.sweep
  bridge := h.bridge
  source := h.source
  ring := h.ring
  inner i r hi hr := by
    left
    rw [← h.ring i r hi hr]
    simp only [innerTotal, disc_zero, add_zero, outerTotal]
  birth a ha := ⟨(h.birth a ha).1, 0, .inl rfl, (h.birth a ha).2⟩
  jump := h.jump
  state := h.state
  terminal := h.terminal

#print axioms exists_normalOn
end main
end CriticalFK.P1345
