import CriticalFK.P881Base

/-! From the two ledgers to a normal point. -/
noncomputable section
open Set MeasureTheory Filter CriticalFK.F07
open scoped Classical BigOperators
namespace CriticalFK.P881
open I01

theorem active_of {c : FiniteChartCode} {i : ℕ} {r : MosaicRequest} (h : (reqs c)[i]? = some r)
    (hr : explores r = true) : Active c r.address := ⟨r, List.mem_of_getElem? h, rfl, hr⟩

theorem explores_of_jump {r : MosaicRequest} (h : r.isJump = true) : explores r = true := by
  cases r <;> first | rfl | exact absurd h (by simp [MosaicRequest.isJump])

theorem explores_cases {r : MosaicRequest} (h : explores r = true) :
    (r.isJump = true ∨ r.isSweep = true) ∨ ∃ t, t ≠ .start ∧ r = .terminal r.address t := by
  cases r with
  | terminal a t => exact .inr ⟨t, by rintro rfl; exact absurd h (by simp [explores]), rfl⟩
  | sweep => exact .inl (.inr rfl)
  | bridge => exact .inl (.inl rfl)
  | face => exact .inl (.inl rfl)
  | chunk => exact .inl (.inl rfl)
  | fresh => exact absurd h (by simp [explores])
  | central => exact absurd h (by simp [explores])

theorem explores_terminal {a : S12.Address} {t : MosaicTime} (h : t ≠ .start) :
    explores (.terminal a t) = true := by
  cases t <;> first | rfl | exact absurd rfl h

section main
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {c : FiniteChartCode}
  {z : Ω × MosaicMarks}

/-- The point y with the prescribed states along the histories H. -/
structure Solved (p : PrimaryData Ω) (c : FiniteChartCode) (z : Ω × MosaicMarks)
    (H : S12.Address → List Op) (y : IntVec c.key.schema.first.length) : Prop where
  walk : ∀ a, Active c a → Walk p c z a (H a)
  based : Based p c z H y
  state : ∀ a, Active c a → ∀ n, n ≤ (H a).length →
      ∀ f : PalmSample → ℝ → MosaicMarks → ℤ × ℤ,
      (∀ᶠ j in atTop, f (p.finite j z.1) (p.scale j) z.2 =
        run c (ringOf p c z) (coordY p c z j) (H a)
          (birth a (p.finite j z.1) (p.scale j) z.2) n) →
      ValueAt p c z (fun x P m => (f x P m).1) y (virt (H a) n).1 ∧
      ValueAt p c z (fun x P m => (f x P m).2) y (virt (H a) n).2
  start : ∀ i a, (reqs c)[i]? = some (.terminal a .start) →
    ValueAt p c z (terminalSize c i) y 2

theorem exists_solved (hW : Walks p c z) (hB : Births p c z) : ∃ H y, Solved p c z H y := by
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
  let b : IntVec c.key.schema.first.length :=
    fun i => base c (ringOf p c z) H c.key.schema.first[i]
  -- one bound for the lengths of all active addresses
  obtain ⟨N, hN⟩ : ∃ N, ∀ a, Active c a → a.length < N := by
    refine ⟨(((reqs c).map fun r => r.address.length).sum) + 1, ?_⟩
    rintro a ⟨r, hr, rfl, _⟩
    exact Nat.lt_succ_of_le (List.single_le_sum (fun _ _ => Nat.zero_le _) _
      (List.mem_map_of_mem (f := fun r : MosaicRequest => r.address.length) hr))
  obtain ⟨y, hyb, hys⟩ := solve_marks (Active c) List.length t hinj (fun a => (q a).1)
    (fun a ha => (hq a ha).1) (fun a => (q a).2.1.compile.first)
    (fun a => (q a).2.1.compile.constant) (fun a a' ha ha' => (hq a ha).2.2.1 a' ha') b N
  have hy : Based p c z H y := by
    intro i hi
    refine hyb i fun a ha h => ?_
    obtain ⟨b, n, hk⟩ := hkey a ha
    subst h
    exact hi b n hk
  have hgval : ∀ a, (q a).2.1.eval y 0 =
      (q a).2.1.compile.first y + (q a).2.1.compile.constant := by
    intro a
    rw [← S12.compile_eval]
    simp [S12.IntegerRow.eval]
  -- the birth lengths as affine functions, both zero at y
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
  have hL0 : ∀ a, Active c a → L a y 0 = 0 := by
    intro a ha
    simp only [L, hgval]
    exact hys a ha (hN a ha)
  have hM0 : ∀ a, Active c a → M a y 0 = 0 := by
    intro a ha
    simp only [M, hL0 a ha, hy.size (hq a ha).2.1]
    norm_num
  have hbr : ∀ a, Active c a → ∀ᶠ j in atTop,
      birth a (p.finite j z.1) (p.scale j) z.2 =
        (L a (coordY p c z j) (coordE p c z j), M a (coordY p c z j) (coordE p c z j)) := by
    intro a ha
    refine (hq a ha).2.2.2.mono fun j hj => Prod.ext hj.1 ?_
    have h1 := hj.1
    have h2 := hj.2
    simp only [M, L]
    omega
  -- every state on the way has the prescribed value
  have hst : ∀ a, Active c a → ∀ n, n ≤ (H a).length →
      ∀ f : PalmSample → ℝ → MosaicMarks → ℤ × ℤ,
      (∀ᶠ j in atTop, f (p.finite j z.1) (p.scale j) z.2 =
        run c (ringOf p c z) (coordY p c z j) (H a)
          (birth a (p.finite j z.1) (p.scale j) z.2) n) →
      ValueAt p c z (fun x P m => (f x P m).1) y (virt (H a) n).1 ∧
      ValueAt p c z (fun x P m => (f x P m).2) y (virt (H a) n).2 := by
    intro a ha n hn f hf
    have hA := Aff.run (ringOf p c z) (H a) (hLa a ha) (hMa a ha) n
    have hr := hy.run (hH a ha) n hn
    have hf' := (hf.and (hbr a ha)).mono fun j hj => hj.1.trans (by rw [hj.2])
    have h1 := ValueAt.of_aff (f := fun x P m => (f x P m).1) hA.1
      (hf'.mono fun j hj => congrArg Prod.fst hj) y
    have h2 := ValueAt.of_aff (f := fun x P m => (f x P m).2) hA.2
      (hf'.mono fun j hj => congrArg Prod.snd hj) y
    simp only [hL0 a ha, hM0 a ha, hr] at h1 h2
    exact ⟨h1, h2⟩
  refine ⟨H, y, hH, hy, hst, fun i a h => ?_⟩
  obtain ⟨k, hk, hs⟩ := hterm i a h
  have := ValueAt.of_aff (f := terminalSize c i) (Aff.size (ringOf p c z) k) hs y
  rwa [hy.size hk] at this

theorem ValueAt.add {f g : Obs} {y : IntVec c.key.schema.first.length} {n n' : ℤ}
    (h : ValueAt p c z f y n) (h' : ValueAt p c z g y n') :
    ValueAt p c z (fun x P m => f x P m + g x P m) y (n + n') := by
  obtain ⟨e, he, hn⟩ := h
  obtain ⟨e', he', hn'⟩ := h'
  exact ⟨.add e e', (he.and he').mono fun j hj => congrArg₂ (· + ·) hj.1 hj.2,
    congrArg₂ (· + ·) hn hn'⟩

theorem ValueAt.congr {f g : Obs} {y : IntVec c.key.schema.first.length} {n : ℤ}
    (h : ValueAt p c z f y n) (hg : ∀ᶠ j in atTop, obsAt p z g j = obsAt p z f j) :
    ValueAt p c z g y n := by
  obtain ⟨e, he, hn⟩ := h
  exact ⟨e, (he.and hg).mono fun j hj => hj.2.trans hj.1, hn⟩

theorem getElem_lt {l : List Op} {n : ℕ} {o : Op} (h : l[n]? = some o) : n + 1 ≤ l.length :=
  (List.getElem?_eq_some_iff.mp h).1

theorem virt_ten (l : List Op) (n : ℕ) : |(virt l n).1| ≤ 10 ∧ |(virt l n).2| ≤ 10 :=
  ⟨(virt_bound l n).1.trans (by norm_num), (virt_bound l n).2.trans (by norm_num)⟩

theorem Solved.jump {H y} (h : Solved p c z H y) {i : ℕ} {r : MosaicRequest}
    (hi : (reqs c)[i]? = some r) (hr : r.isJump = true) :
    ValueAt p c z (fun x P m => (before c i x P m).1) y 1 ∧
    ValueAt p c z (fun x P m => (before c i x P m).2) y 0 := by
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
  have hv : virt (H r.address) n = (1,0) := by
    obtain ⟨m, k, rfl, hm⟩ := hw.spaced n o ho hj
    simp only [virt, hm]
    exact ite_eq_left ⟨o, ho, hj⟩
  have := h.state _ ha n (Nat.le_of_succ_le (getElem_lt ho)) (before c i)
    ((hw.lengths n o ho i hin).mono fun j hj => hj.1)
  rwa [hv] at this

theorem Solved.bounds {H y} (h : Solved p c z H y) {i : ℕ} {r : MosaicRequest}
    (hi : (reqs c)[i]? = some r) (hr : explores r = true) : ∃ l l' u u' : ℤ,
    (|l| ≤ 10 ∧ |l'| ≤ 10 ∧ |u| ≤ 10 ∧ |u'| ≤ 10) ∧
    ValueAt p c z (fun x P m => (before c i x P m).1) y l ∧
    ValueAt p c z (fun x P m => (before c i x P m).2) y l' ∧
    ValueAt p c z (fun x P m => (after c i x P m).1) y u ∧
    ValueAt p c z (fun x P m => (after c i x P m).2) y u' := by
  have ha := active_of hi hr
  have hw := h.walk _ ha
  rcases explores_cases hr with hk | ⟨t, ht, hk⟩
  · obtain ⟨n, o, ho, hin⟩ := hw.all i r hi rfl hk
    have hl := hw.lengths n o ho i hin
    have h1 := h.state _ ha n (Nat.le_of_succ_le (getElem_lt ho)) (before c i)
      (hl.mono fun j hj => hj.1)
    have h2 := h.state _ ha (n+1) (getElem_lt ho) (after c i) (hl.mono fun j hj => hj.2)
    exact ⟨_, _, _, _, ⟨(virt_ten _ _).1, (virt_ten _ _).2, (virt_ten _ _).1, (virt_ten _ _).2⟩,
      h1.1, h1.2, h2.1, h2.2⟩
  · have hl := hw.terminal i t (hi.trans (congrArg some hk)) ht
    have h1 := h.state _ ha _ le_rfl (before c i) (hl.mono fun j hj => hj.1)
    have h2 := h.state _ ha _ le_rfl (after c i) (hl.mono fun j hj => hj.2.1)
    exact ⟨_, _, _, _, ⟨(virt_ten _ _).1, (virt_ten _ _).2, (virt_ten _ _).1, (virt_ten _ _).2⟩,
      h1.1, h1.2, h2.1, h2.2⟩

theorem Solved.terminal {H y} (h : Solved p c z H y) {i : ℕ} {a : S12.Address} {t : MosaicTime}
    (hi : (reqs c)[i]? = some (.terminal a t)) :
    ∃ n : ℤ, |n| ≤ 10 ∧ ValueAt p c z (terminalSize c i) y n := by
  by_cases ht : t = .start
  · subst ht
    exact ⟨2, by norm_num, h.start i a hi⟩
  · have ha : Active c a := active_of hi (explores_terminal ht)
    have hl := (h.walk a ha).terminal i t hi ht
    have hs := h.state a ha _ le_rfl (after c i) (hl.mono fun j hj => hj.2.1)
    have h2 : ValueAt p c z (fun _ _ _ => 2) y 2 := ⟨.unit 2, .of_forall fun _ => rfl, rfl⟩
    refine ⟨_, ?_, ((hs.1.add hs.2).add h2).congr (hl.mono fun j hj => ?_)⟩
    · have := virt_bound (H a) (H a).length
      simp only [abs_le] at *
      omega
    · rw [hj.2.2, ← hj.2.1]
      rfl

theorem Solved.normal {H y} (h : Solved p c z H y) : Normal p c z y where
  outer i r hk := by
    rw [h.based i (by simp [hk]), hk]
    simp only [base]
    split <;> norm_num
  sweep i r hk := by
    rcases hk with hk | hk <;> rw [h.based i (by simp [hk]), hk]
    · exact (sweepChange_bound c H r).1
    · exact (sweepChange_bound c H r).2
  bridge i r hk := by
    rw [h.based i (by simp [hk]), hk]
    rfl
  source i b hk := by
    rw [h.based i (by simp [hk]), hk]
    rfl
  ring i r hi hr := h.based.outerTotal hi hr
  birth a ha := h.state a ha 0 (Nat.zero_le _) (birth a) (.of_forall fun _ => rfl)
  jump _ _ hi hr := h.jump hi hr
  state _ _ hi hr := h.bounds hi hr
  terminal _ _ _ hi := h.terminal hi

theorem exists_normal (hW : Walks p c z) (hB : Births p c z) : ∃ y, Normal p c z y := by
  obtain ⟨H, y, h⟩ := exists_solved hW hB
  exact ⟨y, h.normal⟩

end main
end CriticalFK.P881
