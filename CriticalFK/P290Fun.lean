import CriticalFK.P290Bead
import CriticalFK.P285Main
import CriticalFK.P286Chain

/-! P290, 10: lengths and Laplace functionals as Borel functions of the ordered chain of surfaces. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P290
open CriticalFK.S41
open MoT.Sk15 (rawPre entry)
open MoT.S13V (sumOf)

/-! ## Sums of functions of the object and of its start -/

section Pos
variable {X : Type}

def posRaw (f : X → ℝ≥0∞) (e : ℝ≥0∞ × X → ℝ≥0∞) (r : RawChain X) : ℝ≥0∞ := ∑' n, (r n).elim 0 fun p => e (rawPre f r n, p.2)

theorem posRaw_sub (f : X → ℝ≥0∞) (e : ℝ≥0∞ × X → ℝ≥0∞) (r : RawChain X) :
    posRaw f e r = ∑' n : {n // (r n).isSome}, e (rawPre f r n.1, ((r n.1).get n.2).2) := by
  unfold posRaw
  rw [← tsum_subtype_eq_of_support_subset (s := {j | (r j).isSome})]
  · refine tsum_congr fun j => ?_
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 j.2
    simp [hp]
  · intro j hj
    by_contra h
    have h' : r j = none := Option.not_isSome_iff_eq_none.1 h
    exact hj (by simp only [h', Option.elim_none])

/-- The sum of `e (start, object)` over a chain. -/
def posSum (f : X → ℝ≥0∞) (e : ℝ≥0∞ × X → ℝ≥0∞) : Chain X → ℝ≥0∞ := Quotient.lift (posRaw f e) (by
  rintro r s ⟨g, h1, h2⟩
  rw [posRaw_sub, posRaw_sub, ← g.tsum_eq]
  exact tsum_congr fun n => by rw [Sk15.rawPre_same f g h1 h2, h1 n])

theorem measurable_posSum [MeasurableSpace X] {f : X → ℝ≥0∞} (hf : Measurable f) {e : ℝ≥0∞ × X → ℝ≥0∞} (he : Measurable e) : Measurable (posSum f e) := by
  refine measurable_from_quotient.2 (Measurable.tsum fun n => ?_)
  have h1 : Measurable fun r : RawChain X => ((r n, rawPre f r n) : Option (ℝ × X) × ℝ≥0∞) := (measurable_pi_apply n).prodMk (S15A4.meas_pre hf n)
  have h2 : Measurable fun q : (ℝ × X) × ℝ≥0∞ => e (q.2, q.1.2) := he.comp (measurable_snd.prodMk measurable_fst.snd)
  convert (S04J0.measurable_elim 0 h2).comp (S15O1.measurable_option_pair.comp h1) using 1
  funext r
  show _ = Option.elim (Option.map _ (r n)) 0 _
  cases r n <;> rfl
end Pos

/-! ## Good sets of beads -/

/-- A Borel set of good beads, invariant under dilations. -/
structure NSet (γ : ℝ) where
  N : Set HField
  meas : MeasurableSet N
  inv : Inv γ N
  reg : ∀ h ∈ N, Reg γ h
  le : γ ≤ 2

variable {γ : ℝ} (M : NSet γ)

/-- The length of a bank as a function of the surface. -/
def lenB (s : Side) : Bead γ → ℝ≥0∞ := bfun γ (onN M.N (len γ s) 0) (onN_inv M.inv (fun h hh _ ha => len_dil (M.reg h hh).1 ha s) 0)

theorem measurable_lenB (s : Side) : Measurable (lenB M s) := measurable_bfun _ (measurable_onN M.meas (P287.measurable_len γ s) 0)

theorem lenB_of (s : Side) {h : HField} (hh : h ∈ M.N) : lenB M s (Bead.of γ h) = len γ s h := by
  unfold lenB; rw [bfun_of]; exact ite_eq_left hh

/-- `⊤` for the beads which are not good. -/
def badB : Bead γ → ℝ≥0∞ := bfun γ (onN M.N (fun _ => 0) ⊤) (onN_inv M.inv (fun _ _ _ _ => rfl) ⊤)
theorem measurable_badB : Measurable (badB M) := measurable_bfun _ (measurable_onN M.meas measurable_const ⊤)
theorem badB_zero {h : HField} (H : badB M (Bead.of γ h) = 0) : h ∈ M.N := by
  by_contra k
  have : badB M (Bead.of γ h) = ⊤ := by unfold badB; rw [bfun_of]; exact ite_eq_right k
  rw [this] at H; exact ENNReal.top_ne_zero H
theorem badB_of {h : HField} (hh : h ∈ M.N) : badB M (Bead.of γ h) = 0 := by
  unfold badB; rw [bfun_of]; exact ite_eq_left hh

/-- A function of the state as a function of the surface, with the value `e` for the beads which are not good. -/
def stB (g : S04.DiskState → ℝ≥0∞) (e : ℝ≥0∞) : Bead γ → ℝ≥0∞ :=
  bfun γ (onN M.N (fun h => g (state γ h)) e) (onN_inv M.inv (fun h hh _ ha => by simp only [(M.reg h hh).state_dil M.le ha]) e)
theorem measurable_stB {g : S04.DiskState → ℝ≥0∞} (hg : Measurable g) (e : ℝ≥0∞) : Measurable (stB M g e) :=
  measurable_bfun _ (measurable_state_on M.meas M.reg hg e)
theorem stB_of (g : S04.DiskState → ℝ≥0∞) (e : ℝ≥0∞) {h : HField} (hh : h ∈ M.N) : stB M g e (Bead.of γ h) = g (state γ h) := by
  unfold stB; rw [bfun_of]; exact ite_eq_left hh

def zeroState : S04.DiskState := (0, 0, 0)

/-- The state itself. -/
def stateB : Bead γ → S04.DiskState := Quot.lift (fun p => if p.1 ∈ M.N then P285.st γ p.1 else zeroState) (by
  rintro p _ ⟨a, ha, rfl⟩
  show (if p.1 ∈ M.N then P285.st γ p.1 else zeroState) = if dil γ a p.1 ∈ M.N then P285.st γ (dil γ a p.1) else zeroState
  by_cases h : p.1 ∈ M.N
  · have h' := (M.inv a ha p.1).2 h
    rw [ite_eq_left h, ite_eq_left h', ← P285.state_eq_st (M.reg _ h).2, ← P285.state_eq_st (M.reg _ h').2, (M.reg _ h).state_dil M.le ha]
  · rw [ite_eq_right h, ite_eq_right fun k => h ((M.inv a ha p.1).1 k)])

theorem measurable_stateB : Measurable (stateB M) := fun _ hs =>
  ((Measurable.ite (p := fun h => h ∈ M.N) (g := fun _ => zeroState) M.meas (P285.measurable_st γ) measurable_const).comp measurable_fst) hs

theorem stateB_of {h : HField} (hh : h ∈ M.N) : stateB M (Bead.of γ h) = P285.st γ h := ite_eq_left hh

/-! ## Functions of the chain -/

/-- All beads are good. -/
def AllIn (r : RawChain HField) : Prop := ∀ n p, r n = some p → p.2 ∈ M.N

variable {M}

theorem AllIn.nic {r : RawChain HField} (H : AllIn M r) : P285.Nic γ r := fun n p h => (M.reg _ (H n p h)).2

theorem allIn_iff (r : RawChain HField) : AllIn M r ↔ sumOf (badB M) (plainBeads γ r) = 0 := by
  rw [S13V.sumOf_beads, ENNReal.tsum_eq_zero]
  refine ⟨fun H n => ?_, fun H n p h => ?_⟩
  · split_ifs with hn
    · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hn
      rw [P285.fieldAt_eq, hp]; exact badB_of M (H n p hp)
    · rfl
  · have := H n
    rw [P285.fieldAt_eq, h] at this
    exact badB_zero M (by simpa using this)

theorem sum_beads (f : Bead γ → ℝ≥0∞) (r : RawChain HField) : sumOf f (plainBeads γ r) = P287.tot (fun h => f (Bead.of γ h)) r := by
  rw [S13V.sumOf_beads]
  refine tsum_congr fun n => ?_
  rw [P285.fieldAt_eq]
  cases r n <;> simp

theorem sum_len {r : RawChain HField} (H : AllIn M r) (s : Side) : sumOf (lenB M s) (plainBeads γ r) = chainLen γ s r := by
  rw [sum_beads]
  refine tsum_congr fun n => ?_
  cases h : r n with
  | none => rfl
  | some p => exact lenB_of M s (H n p h)

theorem pre_len {r : RawChain HField} (H : AllIn M r) (s : Side) (n : ℕ) : rawPre (lenB M s) (r.map (Bead.of γ)) n = chainStart γ r s n := by
  unfold rawPre chainStart
  have hl : ∀ j, lab (r.map (Bead.of γ)) j = lab r j := fun j => by unfold lab RawChain.map; cases r j <;> rfl
  refine tsum_congr fun j => ?_
  rw [hl, hl]
  cases h : r j with
  | none => simp [RawChain.map, h]
  | some p =>
    have e1 : ((r.map (Bead.of γ)) j).isSome = true := by simp [RawChain.map, h]
    have e2 : entry (lenB M s) (r.map (Bead.of γ)) j = len γ s (fieldAt r j) := by
      rw [S15A4.entry_map (by rw [h]; rfl), P285.fieldAt_eq, h]; exact lenB_of M s (H j p h)
    rw [e2, e1]; rfl

variable (M)

/-- The Laplace functional of a chain of surfaces. -/
def lapB (s : Side) (g : BeadTest) (C : Chain (Bead γ)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(posSum (lenB M s) (fun q => ENNReal.ofReal (g.fn (q.1.toReal, stateB M q.2))) C).toReal))

theorem measurable_lapB (s : Side) (g : BeadTest) : Measurable (lapB M s g) := by
  have h : Measurable fun q : ℝ≥0∞ × Bead γ => ENNReal.ofReal (g.fn (q.1.toReal, stateB M q.2)) :=
    ((P285.measurable_test g).comp (measurable_fst.ennreal_toReal.prodMk ((measurable_stateB M).comp measurable_snd))).ennreal_ofReal
  exact (Real.measurable_exp.comp (measurable_posSum (measurable_lenB M s) h).ennreal_toReal.neg).ennreal_ofReal

variable {M}

theorem lapB_eq {r : RawChain HField} (H : AllIn M r) (s : Side) (g : BeadTest) : lapB M s g (plainBeads γ r) = ENNReal.ofReal (laplace γ s g r) := by
  rw [P285.laplace_eq H.nic]
  unfold lapB P285.lapl
  congr 5
  change posRaw (lenB M s) (fun q => ENNReal.ofReal (g.fn (q.1.toReal, stateB M q.2))) (r.map (Bead.of γ)) = _
  refine tsum_congr fun n => ?_
  rw [pre_len H]
  cases h : r n with
  | none => simp [RawChain.map, h]
  | some p => simp only [RawChain.map, h, Option.map_some, Option.elim_some, stateB_of M (H n p h)]

/-- Window of the length of the bank `t`, Laplace functional along `s`. -/
def winB (M : NSet γ) (φ : ℝ → ℝ) (t s : Side) (g : BeadTest) (C : Chain (Bead γ)) : ℝ≥0∞ :=
  ENNReal.ofReal (φ (sumOf (lenB M t) C).toReal) * lapB M s g C

theorem measurable_winB {φ : ℝ → ℝ} (hφ : Continuous φ) (t s : Side) (g : BeadTest) : Measurable (winB M φ t s g) :=
  (hφ.measurable.comp (S13V.meas_sumOf (measurable_lenB M t)).ennreal_toReal).ennreal_ofReal.mul (measurable_lapB M s g)

theorem winB_eq {φ : ℝ → ℝ} (h0 : ∀ x, 0 ≤ φ x) {r : RawChain HField} (H : AllIn M r) (t s : Side) (g : BeadTest) :
    winB M φ t s g (plainBeads γ r) = ENNReal.ofReal (φ (chainLen γ t r).toReal * laplace γ s g r) := by
  unfold winB; rw [sum_len H, lapB_eq H, ENNReal.ofReal_mul (h0 _)]

end CriticalFK.P290
