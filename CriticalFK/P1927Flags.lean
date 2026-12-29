import CriticalFK.P1927Pars
import CriticalFK.P1927Stage
import CriticalFK.P1927Nums
import CriticalFK.P1492Fitted

/-! P1927: where the named flags and the gap flags of a stage lie: in a main step, in a step of the helper, or in the ring. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1927
open I01 S03 ST1 P490 P506 P579 P1487 P1492 P1488

variable {n n' : ℕ+} {M : ST1.Decorated n} {M' : ST1.Decorated n'}

section One
variable {W : Stage M} {e : PassageCase} {r P : ℝ} (hk : W.Ok e r P)
include hk

theorem main0 : W.main.state 0 = W.disk := (run_facts W.trace.steps W.disk W.trace.survivor W.trace hk.geo hk.runs).2.1
theorem inner0 : W.inner.state 0 = W.poly := (run_facts W.run.steps W.poly W.run.survivor W.run hk.polyGeo hk.polyRuns).2.1
theorem mainW : Walk M W.trace.steps.length W.main.state W.main.child (stp W.trace) W.trace.height W.trace.floor := walkOf (G := W.main) (hk.drawn 0)
theorem innerW : Walk M W.run.steps.length W.inner.state W.inner.child (stp W.run) W.run.height W.run.floor := walkOf (G := W.inner) (hk.drawn 2)

theorem step_out : W.step < W.trace.steps.length ∧ W.step < W.base - outerCut e r false ∨ W.base + outerCut e r true ≤ W.step ∧ W.step ≤ W.trace.steps.length := by
  have := hk.cuts
  rcases hk.kind with h | h
  · have := (hk.past h).1; omega
  · have := hk.future h; exact .inr ⟨this.1, this.2.1⟩
theorem step_le : W.step ≤ W.trace.steps.length := by rcases step_out hk with h | h <;> omega

theorem last_state : W.main.last = W.main.state W.trace.steps.length := (state_last (G := W.main) (hk.drawn 0)).symm
theorem last_child : W.main.last = W.main.child W.trace.steps.length := (child_last (G := W.main) (hk.drawn 0)).symm
theorem last_inner : W.inner.last = W.inner.state W.run.steps.length := (state_last (G := W.inner) (hk.drawn 2)).symm

theorem used_geo : DiskGeometry W.used := by
  have w := mainW hk
  rcases Nat.lt_or_eq_of_le (step_le hk) with h | h
  · exact (step_facts (w.geo _ h.le) (w.step _ h)).1.gC
  · unfold Stage.used; rw [h, ← last_child hk, last_state hk]; exact w.geo _ le_rfl

theorem seam_iff {t : Flag n} : t ∈ W.seamFlags ↔ W.step < W.trace.steps.length ∧ Own (W.main.state W.step) (W.main.state (W.step+1)) t ∨
    W.step = W.trace.steps.length ∧ .inl t ∈ range (W.main.state W.trace.steps.length).dart := by
  have w := mainW hk
  unfold Stage.seamFlags
  split_ifs with h
  · have h1 : W.step ≠ W.trace.steps.length := h.ne
    simp only [h, h1, true_and, false_and, or_false, mem_sdiff, Own, inl_flags (w.geo _ h.le), inl_flags (w.geo _ h)]
  · have h1 : W.step = W.trace.steps.length := le_antisymm (step_le hk) (not_lt.1 h)
    rw [last_state hk, inl_flags (w.geo _ le_rfl)]
    simp [h1]

theorem used_seam {t : Flag n} (h : .inl t ∈ range W.used.dart) : t ∈ W.seamFlags := by
  have w := mainW hk
  rw [seam_iff hk]
  rcases Nat.lt_or_eq_of_le (step_le hk) with h1 | h1
  · exact .inl ⟨h1, child_own (w.geo _ h1.le) (w.step _ h1) h⟩
  · refine .inr ⟨h1, ?_⟩
    unfold Stage.used at h
    rwa [h1, ← last_child hk, last_state hk] at h

theorem own_not_seam {x : ℕ} (hx : x < W.trace.steps.length) (hne : x ≠ W.step) {t : Flag n} (h : Own (W.main.state x) (W.main.state (x+1)) t) : t ∉ W.seamFlags := by
  have w := mainW hk
  rw [seam_iff hk]
  rintro (⟨h1, h2⟩ | ⟨-, h2⟩)
  · exact hne (w.own_unique hx h1 h h2)
  · exact h.2 (w.nest hx le_rfl h2)

theorem inner_used {y : ℕ} (hy : y ≤ W.run.steps.length) {t : Flag n} (h : .inl t ∈ range (W.inner.state y).dart) :
    .inl t ∈ range W.poly.dart ∧ .inl t ∈ range W.used.dart := by
  have h1 := (innerW hk).nest (Nat.zero_le y) hy h
  rw [inner0 hk] at h1
  exact ⟨h1, (inl_flags (used_geo hk)).1 (hk.polyFlags ((inl_flags hk.polyGeo).2 h1))⟩

theorem ring_seam {i b} {t : Flag n} (h : W.Seam e i b t) : t ∈ W.seamFlags ∧ .inl t ∉ range W.used.dart := by
  obtain ⟨hp, side, runs, h1, h2⟩ := h
  have w := mainW hk
  obtain ⟨h3, h4⟩ := stp_map h1
  have st := w.step _ h4
  rw [h3] at st
  have := ring_own (w.geo _ h4.le) st h2
  exact ⟨(seam_iff hk).2 (.inl ⟨h4, this.1⟩), this.2⟩

/-- Places of the ring in the recorded chunks and in the omitted middle. -/
def Chunk (W : Stage M) (e : PassageCase) (P : ℝ) (i : ℕ) : Prop := ∃ c k, i = basePos (W.trace.seam W.step (W.label e)).1 (W.corner e P c) + 1 + k ∧
  i < basePos (W.trace.seam W.step (W.label e)).1 (W.corner e P c + (seamFar e P - seamNear e P + 1))
def Middle (W : Stage M) (e : PassageCase) (P : ℝ) (i : ℕ) : Prop :=
  basePos (W.trace.seam W.step (W.label e)).1 ((W.trace.seam W.step (W.label e)).2 - seamNear e P + 1) ≤ i ∧
    i ≤ basePos (W.trace.seam W.step (W.label e)).1 ((W.trace.seam W.step (W.label e)).2 + seamNear e P)

theorem named_own {a : Name} {t : Flag n} (h : W.Named e r P a t) :
    (∃ x, (W.base - outerCut e r false ≤ x ∧ x < W.base - innerCut e r ∨ W.base + innerCut e r ≤ x ∧ x < W.base + outerCut e r true) ∧
      Own (W.main.state x) (W.main.state (x+1)) t) ∨
    (∃ y, helperInner e r ≤ y ∧ y < helperOuterCut e r ∧ Own (W.inner.state y) (W.inner.state (y+1)) t) ∨
    ∃ i b, Chunk W e P i ∧ W.Seam e i b t := by
  have w := mainW hk
  have v := innerW hk
  have c1 := hk.cuts
  have c2 := hk.long
  have key : ∀ (j : Fin 3) (k : ℕ), k < count e r j → Own ((W.drawn j).state (W.first e r j + k)) ((W.drawn j).state (W.first e r j + k + 1)) t →
      (∃ x, (W.base - outerCut e r false ≤ x ∧ x < W.base - innerCut e r ∨ W.base + innerCut e r ≤ x ∧ x < W.base + outerCut e r true) ∧
        Own (W.main.state x) (W.main.state (x+1)) t) ∨
      ∃ y, helperInner e r ≤ y ∧ y < helperOuterCut e r ∧ Own (W.inner.state y) (W.inner.state (y+1)) t := by
    intro j k hj h1
    fin_cases j
    · simp only [Stage.first, count, Stage.drawn] at hj h1
      norm_num at hj h1
      exact .inl ⟨_, .inl ⟨Nat.le_add_right _ k, by omega⟩, h1⟩
    · simp only [Stage.first, count, Stage.drawn] at hj h1
      norm_num at hj h1
      exact .inl ⟨_, .inr ⟨Nat.le_add_right _ k, by omega⟩, h1⟩
    · simp only [Stage.first, count, Stage.drawn] at hj h1
      norm_num at hj h1
      exact .inr ⟨_, Nat.le_add_right _ k, by omega, h1⟩
  rcases a with ⟨j, k, m⟩ | ⟨j, k, i, b⟩ | ⟨c, k, b⟩
  · obtain ⟨h1, h2⟩ := h
    have w' := walkOf (hk.drawn j)
    have hx := hk.inside h1
    exact (key j k h1 (child_own (w'.geo _ hx.le) (w'.step _ hx) (ChildFlag.mem h2))).imp_right .inl
  · obtain ⟨h1, side, runs, h2, h3⟩ := h
    have w' := walkOf (hk.drawn j)
    have hx := hk.inside h1
    have st := w'.step _ hx
    rw [(stp_map h2).1] at st
    exact (key j k h1 (ring_own (w'.geo _ hx.le) st h3).1).imp_right .inl
  · exact .inr (.inr ⟨_, b, ⟨c, k, rfl, h.1⟩, h.2⟩)

variable (hb : Big e r P)
include hb

theorem gap_own {t : Flag n} (h : W.Gap e r P t) :
    (∃ x, W.base - innerCut e r ≤ x ∧ x < W.base + innerCut e r ∧ Own (W.main.state x) (W.main.state (x+1)) t) ∨
    (∃ y < helperInner e r, Own (W.inner.state y) (W.inner.state (y+1)) t) ∨ ∃ i b, Middle W e P i ∧ W.Seam e i b t := by
  have w := mainW hk
  have v := innerW hk
  have c1 := hk.cuts
  have c2 := hk.long
  rcases h with ⟨x, ⟨h1, h2⟩, h3, h4⟩ | ⟨y, h1, h3, h4⟩ | ⟨i, b, h1, h2, h3⟩
  · have := hb.io₂
    exact .inl ⟨x, h1, h2, (inl_flags (w.geo x (by omega))).1 h3, fun h => h4 ((inl_flags (w.geo (x+1) (by omega))).2 h)⟩
  · have := hb.helper2
    exact .inr (.inl ⟨y, h1, (inl_flags (v.geo y (by omega))).1 h3, fun h => h4 ((inl_flags (v.geo (y+1) (by omega))).2 h)⟩)
  · exact .inr (.inr ⟨i, b, ⟨h1, h2⟩, h3⟩)

theorem own_gap {x : ℕ} (h1 : W.base - innerCut e r ≤ x) (h2 : x < W.base + innerCut e r) {t : Flag n} (h : Own (W.main.state x) (W.main.state (x+1)) t) : W.Gap e r P t := by
  have w := mainW hk
  have c1 := hk.cuts
  have := hb.io₂
  exact .inl ⟨x, ⟨h1, h2⟩, (inl_flags (w.geo x (by omega))).2 h.1, fun h3 => h.2 ((inl_flags (w.geo (x+1) (by omega))).1 h3)⟩

theorem inner_gap {y : ℕ} (h1 : y < helperInner e r) {t : Flag n} (h : Own (W.inner.state y) (W.inner.state (y+1)) t) : W.Gap e r P t := by
  have w := innerW hk
  have c1 := hk.long
  have := hb.helper2
  exact .inr (.inl ⟨y, h1, (inl_flags (w.geo y (by omega))).2 h.1, fun h3 => h.2 ((inl_flags (w.geo (y+1) (by omega))).1 h3)⟩)
end One

section Two
variable {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} (hk' : W'.Ok e r P) (hb : Big e r P)
include hk' hb

/-- A flag which is not omitted far has one of the known places. -/
theorem not_out {t : Flag n'} (h : ¬ Out W W' e r P t) :
    (∃ x, W'.base - outerCut e r false ≤ x ∧ x < W'.base + outerCut e r true ∧ Own (W'.main.state x) (W'.main.state (x+1)) t) ∨
    (∃ y < helperOuterCut e r, Own (W'.inner.state y) (W'.inner.state (y+1)) t) ∨ ∃ i b, (Chunk W' e P i ∨ Middle W' e P i) ∧ W'.Seam e i b t := by
  have i1 := hb.io₁
  have i2 := hb.io₂
  have i3 := hb.helper2
  by_cases h1 : W'.Gap e r P t
  · rcases gap_own hk' hb h1 with ⟨x, h2, h3, h4⟩ | ⟨y, h2, h3⟩ | ⟨i, b, h2, h3⟩
    · exact .inl ⟨x, by omega, by omega, h4⟩
    · exact .inr (.inl ⟨y, by omega, h3⟩)
    · exact .inr (.inr ⟨i, b, .inr h2, h3⟩)
  · obtain ⟨u, a, -, h2⟩ : ∃ u, Rel W W' e r P u t := by by_contra h2; exact h ⟨h1, h2⟩
    rcases named_own hk' h2 with ⟨x, h2, h4⟩ | ⟨y, h1, h2, h3⟩ | ⟨i, b, h2, h3⟩
    · exact .inl ⟨x, by omega, by omega, h4⟩
    · exact .inr (.inl ⟨y, by omega, h3⟩)
    · exact .inr (.inr ⟨i, b, .inl h2, h3⟩)

theorem inner_seam {y : ℕ} (h1 : y < helperOuterCut e r) {t : Flag n'} (h : Own (W'.inner.state y) (W'.inner.state (y+1)) t) :
    t ∈ W'.seamFlags ∧ .inl t ∈ range W'.poly.dart ∧ .inl t ∈ range W'.used.dart := by
  have := inner_used hk' (y := y) (by have := hk'.long; omega) h.1
  exact ⟨used_seam hk' this.2, this⟩

/-- Far main steps. -/
theorem out_main {x : ℕ} (hx : x < W'.trace.steps.length) (hne : x ≠ W'.step) (h1 : x < W'.base - outerCut e r false ∨ W'.base + outerCut e r true ≤ x)
    {t : Flag n'} (h : Own (W'.main.state x) (W'.main.state (x+1)) t) : Out W W' e r P t := by
  by_contra ho
  have hs := own_not_seam hk' hx hne h
  have c := hk'.cuts
  rcases not_out hk' hb ho with ⟨y, h2, h3, h4⟩ | ⟨y, h2, h3⟩ | ⟨i, b, h2, h3⟩
  · have := (mainW hk').own_unique hx (by omega) h h4; omega
  · exact hs (inner_seam hk' hb h2 h3).1
  · exact hs (ring_seam hk' h3).1

theorem out_disk {t : Flag n'} (h : .inl t ∉ range W'.disk.dart) : Out W W' e r P t := by
  by_contra ho
  have w := mainW hk'
  have c := hk'.cuts
  rw [← main0 hk'] at h
  have key : t ∉ W'.seamFlags := by
    rw [seam_iff hk']
    rintro (⟨h1, h2⟩ | ⟨-, h2⟩)
    · exact h (w.nest (Nat.zero_le _) h1.le h2.1)
    · exact h (w.nest (Nat.zero_le _) le_rfl h2)
  rcases not_out hk' hb ho with ⟨y, h2, h3, h4⟩ | ⟨y, h2, h3⟩ | ⟨i, b, h2, h3⟩
  · exact h (w.nest (Nat.zero_le y) (by omega) h4.1)
  · exact key (inner_seam hk' hb h2 h3).1
  · exact key (ring_seam hk' h3).1

theorem out_last (hA : W'.step < W'.trace.steps.length) {t : Flag n'} (h : .inl t ∈ range (W'.main.state W'.trace.steps.length).dart) : Out W W' e r P t := by
  by_contra ho
  have w := mainW hk'
  have c := hk'.cuts
  have key : t ∉ W'.seamFlags := by
    rw [seam_iff hk']
    rintro (⟨h1, h2⟩ | ⟨h1, -⟩)
    · exact h2.2 (w.nest h1 le_rfl h)
    · omega
  rcases not_out hk' hb ho with ⟨y, h2, h3, h4⟩ | ⟨y, h2, h3⟩ | ⟨i, b, h2, h3⟩
  · exact h4.2 (w.nest (by omega) le_rfl h)
  · exact key (inner_seam hk' hb h2 h3).1
  · exact key (ring_seam hk' h3).1

/-- In the disk in use every main step and every ring place is excluded. -/
theorem out_used {t : Flag n'} (h : .inl t ∈ range W'.used.dart) (h1 : ∀ y < helperOuterCut e r, ¬ Own (W'.inner.state y) (W'.inner.state (y+1)) t) :
    Out W W' e r P t := by
  by_contra ho
  have c := hk'.cuts
  have hs := used_seam hk' h
  have hA := step_out hk'
  rcases not_out hk' hb ho with ⟨y, h2, h3, h4⟩ | ⟨y, h2, h3⟩ | ⟨i, b, h2, h3⟩
  · exact own_not_seam hk' (by omega) (by omega) h4 hs
  · exact h1 y h2 h3
  · exact (ring_seam hk' h3).2 h

theorem out_poly {t : Flag n'} (h : .inl t ∈ range W'.used.dart) (h1 : .inl t ∉ range W'.poly.dart) : Out W W' e r P t :=
  out_used hk' hb h fun _ h2 h3 => h1 (inner_seam hk' hb h2 h3).2.1

theorem out_inner {y : ℕ} (hy : helperOuterCut e r ≤ y) (hy2 : y ≤ W'.run.steps.length) {t : Flag n'} (h : .inl t ∈ range (W'.inner.state y).dart) : Out W W' e r P t :=
  out_used hk' hb (inner_used hk' hy2 h).2 fun _ h2 h3 => h3.2 ((innerW hk').nest (by omega) hy2 h)

theorem seam_place {i b i' b'} {t : Flag n'} (h : W'.Seam e i b t) (h' : W'.Seam e i' b' t) : i = i' ∧ b = b' := by
  obtain ⟨-, side, runs, h1, h2⟩ := h
  obtain ⟨-, side', runs', h1', h2'⟩ := h'
  rw [h1] at h1'; cases h1'
  have w := mainW hk'
  obtain ⟨h3, h4⟩ := stp_map h1
  have st := w.step _ h4
  rw [h3] at st
  exact ring_inj (w.geo _ h4.le) st h2 h2'

theorem out_ring {i b} {t : Flag n'} (h : W'.Seam e i b t) (h1 : ¬ Chunk W' e P i) (h2 : ¬ Middle W' e P i) : Out W W' e r P t := by
  by_contra ho
  have c := hk'.cuts
  have hs := ring_seam hk' h
  have hA := step_out hk'
  rcases not_out hk' hb ho with ⟨y, h2, h3, h4⟩ | ⟨y, h2, h3⟩ | ⟨i', b', h3, h4⟩
  · exact own_not_seam hk' (by omega) (by omega) h4 hs.1
  · exact hs.2 (inner_seam hk' hb h2 h3).2.2
  · rw [(seam_place hk' hb h h4).1] at h1 h2; exact h3.elim h1 h2
end Two

section Relation
variable {W : Stage M} {W' : Stage M'} {e : PassageCase} {r P : ℝ} (hk : W.Ok e r P) (hk' : W'.Ok e r P)
include hk hk'

/-- Named flags off the step of the aperture lie in one step of the two walks. -/
theorem rel_main (N : Nums W.trace W'.trace W.base W'.base (outerCut e r false) (outerCut e r true) (innerCut e r) (recordBound e P) (osc e P))
    {u : Flag n} {u' : Flag n'} (h : Rel W W' e r P u u') (hs : u ∉ W.seamFlags ∨ u' ∉ W'.seamFlags) :
    ∃ x x', Ret (W.base - outerCut e r false) (W'.base - outerCut e r false) (outerCut e r false - innerCut e r) (2*innerCut e r) (outerCut e r true - innerCut e r) x x' ∧
      StepRel (W.main.state x) (W.main.child x) (W'.main.state x') (W'.main.child x') (stp W.trace x) u u' := by
  have io₁ := N.io₁
  have io₂ := N.io₂
  have c1 := N.cut
  have c1' := N.cut'
  have in1 : ∀ {y} {n : ℕ+} {M : ST1.Decorated n} {W : Stage M}, W.Ok e r P → y < helperOuterCut e r → ∀ {t : Flag n}, Own (W.inner.state y) (W.inner.state (y+1)) t → t ∈ W.seamFlags :=
    fun {y n M W} hk hy t h => used_seam hk (inner_used hk (y := y) (by have := hk.long; omega) h.1).2
  obtain ⟨a, ha, ha'⟩ := h
  have big : ¬ ((∃ y, helperInner e r ≤ y ∧ y < helperOuterCut e r ∧ Own (W.inner.state y) (W.inner.state (y+1)) u) ∧ ∃ y, helperInner e r ≤ y ∧ y < helperOuterCut e r ∧ Own (W'.inner.state y) (W'.inner.state (y+1)) u') := by
    rintro ⟨⟨y, -, h1, h2⟩, z, -, h3, h4⟩
    exact hs.elim (fun h => h (in1 hk h1 h2)) fun h => h (in1 hk' h3 h4)
  have hret : ∀ {j : Fin 3} {k}, k < count e r j → j ≠ 2 → Ret (W.base - outerCut e r false) (W'.base - outerCut e r false) (outerCut e r false - innerCut e r) (2*innerCut e r) (outerCut e r true - innerCut e r)
      (W.first e r j + k) (W'.first e r j + k) ∧ W.drawn j = W.main ∧ W'.drawn j = W'.main := by
    intro j k hj h2
    fin_cases j
    · simp [Stage.first, count, Stage.drawn] at hj ⊢
      exact .inl ⟨k, hj, rfl, rfl⟩
    · simp [Stage.first, count, Stage.drawn] at hj ⊢
      exact .inr ⟨k, hj, by omega, by omega⟩
    · exact (h2 rfl).elim
  have two : ∀ {n : ℕ+} {M : ST1.Decorated n} {W : Stage M}, W.Ok e r P → ∀ {k}, k < count e r 2 → ∀ {t : Flag n}, Own (W.inner.state (helperInner e r + k)) (W.inner.state (helperInner e r + k + 1)) t →
      t ∈ W.seamFlags := fun {n M W} hk k hk2 t h => in1 hk (by simp [count] at hk2; omega) h
  rcases a with ⟨j, k, m⟩ | ⟨j, k, i, b⟩ | ⟨c, k, b⟩
  · obtain ⟨h1, h2⟩ := ha
    obtain ⟨-, h2'⟩ := ha'
    by_cases hj : j = 2
    · subst hj
      have ow : ∀ {n : ℕ+} {M : ST1.Decorated n} {W : Stage M}, W.Ok e r P → ∀ {t : Flag n}, ChildFlag ((W.drawn 2).child (W.first e r 2 + k)) m t → t ∈ W.seamFlags := by
        intro n M W hk t h
        have w' := walkOf (hk.drawn 2)
        have hx := hk.inside h1
        exact two hk h1 (child_own (w'.geo _ hx.le) (w'.step _ hx) (ChildFlag.mem h))
      exact (hs.elim (fun h => h (ow hk h2)) fun h => h (ow hk' h2')).elim
    · obtain ⟨h3, h4, h5⟩ := hret h1 hj
      rw [h4] at h2; rw [h5] at h2'
      exact ⟨_, _, h3, .inl ⟨m, h2, h2'⟩⟩
  · obtain ⟨h1, side, runs, h6, h2⟩ := ha
    obtain ⟨-, side', runs', h6', h2'⟩ := ha'
    by_cases hj : j = 2
    · subst hj
      have ow : ∀ {n : ℕ+} {M : ST1.Decorated n} {W : Stage M}, W.Ok e r P → ∀ {side runs} {t : Flag n}, (W.drawn 2).trace.steps[W.first e r 2 + k]?.map Prod.fst = some (.face side runs) →
          P1488.RingFlag ((W.drawn 2).state (W.first e r 2 + k)) ((W.drawn 2).child (W.first e r 2 + k)) side runs i b t → t ∈ W.seamFlags := by
        intro n M W hk side runs t h h'
        have w' := walkOf (hk.drawn 2)
        have hx := hk.inside h1
        have st := w'.step _ hx
        rw [(stp_map h).1] at st
        exact two hk h1 (ring_own (w'.geo _ hx.le) st h').1
      exact (hs.elim (fun h => h (ow hk h6 h2)) fun h => h (ow hk' h6' h2')).elim
    · obtain ⟨h3, h4, h5⟩ := hret h1 hj
      rw [h4] at h2 h6; rw [h5] at h2' h6'
      have e1 : W'.main.trace.steps[W'.first e r j + k]? = W.main.trace.steps[W.first e r j + k]? := by
        change W'.trace.steps[_]? = W.trace.steps[_]?
        rcases h3 with ⟨z, hz, e2, e3⟩ | ⟨z, hz, e2, e3⟩ <;> rw [e2, e3]
        · exact N.steps₁ z hz
        · have := N.steps₂ z hz
          rwa [show W'.base + innerCut e r + z = W'.base - outerCut e r false + (outerCut e r false - innerCut e r) + 2 * innerCut e r + z by omega,
            show W.base + innerCut e r + z = W.base - outerCut e r false + (outerCut e r false - innerCut e r) + 2 * innerCut e r + z by omega] at this
      rw [e1, h6] at h6'
      cases h6'
      exact ⟨_, _, h3, .inr ⟨side, runs, i, b, (stp_map h6).1, h2, h2'⟩⟩
  · exact (hs.elim (fun h => h (ring_seam hk ha.2).1) fun h => h (ring_seam hk' ha'.2).1).elim
end Relation
end CriticalFK.P1927
