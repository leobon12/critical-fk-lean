import CriticalFK.P432Pal

/-! P432, part 12 (chains of surfaces): `pal E y x` is the sum over the beads of the chain `x` of `E (y, beads before, bead, beads after)`; `jn (h, x)` is the chain
`x` with the bead `h` in front. Both are measurable. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open MoT.S05M5 (Occ ob eq_some)
open CriticalFK.S41 (len bank chainLen afterBead beforeBead)
open CriticalFK.P437 (Cod code2 measurable_code2)
open CriticalFK.P430 (keep_measurable)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

/-- Chains of surfaces. -/
abbrev Cn : Type := Chain (Bead 2)

variable {Y : Type} [MeasurableSpace Y]

def pick (E : Y × Cn × HField × Cn → ℝ≥0∞) (q : Y × RawChain HField) : ℝ≥0∞ :=
  ∑' n, (q.2 n).elim 0 fun p => E (q.1, plainBeads 2 (beforeBead q.2 n), p.2, plainBeads 2 (afterBead q.2 n))

theorem measurable_beforeB (n : ℕ) : Measurable fun r : RawChain HField => plainBeads 2 (beforeBead r n) :=
  (measurable_plainBeads 2).comp (keep_measurable (A := {x : RawChain HField × ℝ | x.2 < lab x.1 n})
    (measurableSet_lt measurable_snd ((S04C2E.measurable_lab n).comp measurable_fst)) measurable_id)
theorem measurable_afterB (n : ℕ) : Measurable fun r : RawChain HField => plainBeads 2 (afterBead r n) :=
  (measurable_plainBeads 2).comp (keep_measurable (A := {x : RawChain HField × ℝ | lab x.1 n < x.2})
    (measurableSet_lt ((S04C2E.measurable_lab n).comp measurable_fst) measurable_snd) measurable_id)

theorem elim_ite (E : Y × Cn × HField × Cn → ℝ≥0∞) (y : Y) (r : RawChain HField) (n : ℕ) :
    ((r n).elim 0 fun p => E (y, plainBeads 2 (beforeBead r n), p.2, plainBeads 2 (afterBead r n))) =
      if (r n).isSome then E (y, plainBeads 2 (beforeBead r n), fieldAt r n, plainBeads 2 (afterBead r n)) else 0 := by
  rcases h : r n with _ | p
  · simp
  · simp [fieldAt, h]

theorem measurable_pick {E : Y × Cn × HField × Cn → ℝ≥0∞} (hE : Measurable E) : Measurable (pick E) := by
  refine Measurable.tsum fun n => ?_
  simp only [elim_ite]
  refine Measurable.ite (measurable_snd (S04C2E.measurableSet_isSome n)) (hE.comp (measurable_fst.prodMk (Measurable.prodMk ?_
    (((S04C2E.measurable_fieldAt n).comp measurable_snd).prodMk ?_)))) measurable_const
  · exact (measurable_beforeB n).comp measurable_snd
  · exact (measurable_afterB n).comp measurable_snd

/-- The sum over the beads, as a function of the chain of surfaces. -/
def pal (E : Y × Cn × HField × Cn → ℝ≥0∞) (q : Y × Cn) : ℝ≥0∞ := pick E (q.1, code2 q.2)

theorem measurable_pal {E : Y × Cn × HField × Cn → ℝ≥0∞} (hE : Measurable E) : Measurable (pal E) :=
  (measurable_pick hE).comp (measurable_fst.prodMk (measurable_code2.comp measurable_snd))

/-- A function of the field which does not see dilations is a function of the surface. -/
theorem of_bead {X : Type} {f : HField → X} (hf : ∀ a : ℝ, 0 < a → ∀ h, f (chg 2 hWin (mulChart (a : ℂ)) h) = f h) {h h' : HField}
    (e : Bead.of 2 h = Bead.of 2 h') : f h = f h' :=
  congrArg (Quot.lift (fun p : Dec hWin 0 => f p.1) (by rintro p _ ⟨a, ha, rfl⟩; exact (hf a ha p.1).symm)) e

/-- `E` does not see dilations of the bead. -/
def DInv (E : Y × Cn × HField × Cn → ℝ≥0∞) : Prop :=
  ∀ y A B (a : ℝ), 0 < a → ∀ h, E (y, A, chg 2 hWin (mulChart (a : ℂ)) h, B) = E (y, A, h, B)

theorem pick_occ (E : Y × Cn × HField × Cn → ℝ≥0∞) (y : Y) (r : RawChain HField) :
    pick E (y, r) = ∑' j : Occ r, E (y, plainBeads 2 (beforeBead r j), ob r j, plainBeads 2 (afterBead r j)) := by
  unfold pick
  simp only [elim_ite]
  rw [← tsum_subtype_eq_of_support_subset (s := {n | (r n).isSome}) fun n hn => ?_]
  · refine tsum_congr fun j => ?_
    have hj : (r j).isSome := j.2
    rw [ite_eq_left hj]
    congr 3
    unfold fieldAt; rw [eq_some r j]; rfl
  · by_contra h
    exact hn (ite_eq_right h)

theorem pick_congr {E : Y × Cn × HField × Cn → ℝ≥0∞} (hE : DInv E) (y : Y) {r r' : RawChain HField} (h : plainBeads 2 r = plainBeads 2 r') :
    pick E (y, r) = pick E (y, r') := by
  obtain ⟨e, h1, h2⟩ := iso_of h
  rw [pick_occ, pick_occ, ← e.tsum_eq fun j : Occ r' => E (y, plainBeads 2 (beforeBead r' j), ob r' j, plainBeads 2 (afterBead r' j))]
  refine tsum_congr fun j => ?_
  rw [after_same e h1 h2 j, before_same e h1 h2 j]
  exact of_bead (f := fun h => E (y, _, h, _)) (fun a ha h => hE y _ _ a ha h) (h1 j)

theorem pal_eq {E : Y × Cn × HField × Cn → ℝ≥0∞} (hE : DInv E) (y : Y) {r : RawChain HField} (C : Cod (plainBeads 2 r)) :
    pal E (y, plainBeads 2 r) = pick E (y, r) := pick_congr hE y C.eq

/-- One term of the sum. -/
theorem pick_single {E : Y × Cn × HField × Cn → ℝ≥0∞} (y : Y) (r : RawChain HField) {n : ℕ} (hn : (r n).isSome)
    (h : ∀ j, (r j).isSome → j ≠ n → E (y, plainBeads 2 (beforeBead r j), fieldAt r j, plainBeads 2 (afterBead r j)) = 0) :
    pick E (y, r) = E (y, plainBeads 2 (beforeBead r n), fieldAt r n, plainBeads 2 (afterBead r n)) := by
  unfold pick
  simp only [elim_ite]
  rw [tsum_eq_single n fun j hj => ?_, ite_eq_left hn]
  split_ifs with h1
  exacts [h j h1 hj, rfl]

/-! ## A bead in front -/

def jn (q : HField × Cn) : Cn := plainBeads 2 (cons' q.1 (code2 q.2))

theorem measurable_cons' : Measurable fun q : HField × RawChain HField => cons' q.1 q.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  cases n with
  | zero => exact measurable_some.comp (measurable_const.prodMk measurable_fst)
  | succ n =>
    have hf : Measurable fun p : ℝ × HField => (Real.exp p.1, p.2) := (Real.measurable_exp.comp measurable_fst).prodMk measurable_snd
    exact (measurable_option_map hf).comp ((measurable_pi_apply _).comp measurable_snd)

theorem measurable_jn : Measurable jn :=
  (measurable_plainBeads 2).comp (measurable_cons'.comp (measurable_fst.prodMk (measurable_code2.comp measurable_snd)))

theorem jn_eq (h : HField) {r : RawChain HField} (C : Cod (plainBeads 2 r)) : jn (h, plainBeads 2 r) = plainBeads 2 (cons' h r) := by
  obtain ⟨e, h1, h2⟩ := iso_of C.eq
  exact cons_same e h1 h2 h

theorem jn_bead {h h' : HField} (x : Cn) (e : Bead.of 2 h = Bead.of 2 h') : jn (h, x) = jn (h', x) := by
  show Chain.mk ((cons' h (code2 x)).map (Bead.of 2)) = Chain.mk ((cons' h' (code2 x)).map (Bead.of 2))
  congr 1
  funext n
  cases n with
  | zero => show some (-1, Bead.of 2 h) = some (-1, Bead.of 2 h'); rw [e]
  | succ n => rfl

/-- For labels which are not negative this is `consBead`. -/
theorem cons_bead (h : HField) {r : RawChain HField} (hr : ∀ n, (r n).isSome → 0 ≤ lab r n) :
    plainBeads 2 (cons' h r) = plainBeads 2 (S41.consBead h r) := by
  have hs : ∀ n, (cons' h r n).isSome ↔ (S41.consBead h r n).isSome := fun n => by
    cases n with
    | zero => exact Iff.rfl
    | succ n => simp [cons', S41.consBead]
  have ho : ∀ j : Occ (cons' h r), ob (cons' h r) j = ob (S41.consBead h r) ⟨j, (hs j).1 j.2⟩ := fun j => by
    obtain ⟨n, hn⟩ := j
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (cons_some.1 hn)
      simp [ob, cons', S41.consBead, hp]
  have hl0 : lab (S41.consBead h r) 0 = -1 := rfl
  have hl : ∀ n, (r n).isSome → lab (S41.consBead h r) (n + 1) = lab r n := fun n hn => by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hn
    have : 0 ≤ p.1 := by have := hr n hn; simpa [lab, hp] using this
    simp [lab, S41.consBead, hp, abs_of_nonneg this]
  refine same_plain (fun j => ⟨j, (hs j).1 j.2⟩) (fun j j' e => Subtype.ext (congrArg (fun x => x.1) e)) (fun i => ⟨⟨i, (hs i).2 i.2⟩, rfl⟩)
    (fun j => congrArg _ (ho j)) fun i j => ?_
  obtain ⟨n, hn⟩ := i; obtain ⟨n', hn'⟩ := j
  show lab (cons' h r) n < lab (cons' h r) n' ↔ lab (S41.consBead h r) n < lab (S41.consBead h r) n'
  rcases n with _ | n <;> rcases n' with _ | n'
  · rfl
  · rw [lab_cons_zero, lab_cons_succ h (cons_some.1 hn'), hl0, hl _ (cons_some.1 hn')]
    have k1 := Real.exp_pos (lab r n'); have k2 := hr _ (cons_some.1 hn')
    exact ⟨fun _ => by linarith, fun _ => by linarith⟩
  · rw [lab_cons_zero, lab_cons_succ h (cons_some.1 hn), hl0, hl _ (cons_some.1 hn)]
    have k1 := Real.exp_pos (lab r n); have k2 := hr _ (cons_some.1 hn)
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  · rw [lab_cons_succ h (cons_some.1 hn), lab_cons_succ h (cons_some.1 hn'), hl _ (cons_some.1 hn), hl _ (cons_some.1 hn'), Real.exp_lt_exp]

end CriticalFK.P432
