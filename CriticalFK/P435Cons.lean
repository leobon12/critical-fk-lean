import CriticalFK.P435Moved
import CriticalFK.P435LhsLim
import CriticalFK.P435Read

/-! P435, second cut, part 21: the readings of a chain with one bead added in front, and the right-hand side of `Q7_R`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open MoT.S05M5 (Occ ob)
open CriticalFK.S41 (len bank moveStart D2 D3 sideLens consBead chainBy chainLen viewInput viewCut)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P435

/-! ## Algebra -/

section
variable {X : Type} [MeasurableSpace X]

/-- One entry in front of the others. -/
def consX (x : X) (r : RawChain X) : RawChain X
  | 0 => some (-1, x)
  | n + 1 => (r n).map fun p => (|p.1|, p.2)

theorem rawFst_cons (F : X → ℝ≥0∞) (x : X) (r : RawChain X) : rawFst F (consX x r) = F x := by
  unfold rawFst
  rw [tsum_eq_single 0]
  · rw [ite_eq_right]
    · rfl
    · rintro ⟨m, h1, h2⟩
      cases m with
      | zero => exact lt_irrefl _ h2
      | succ m =>
        have h3 : lab (consX x r) (m + 1) < -1 := h2
        have h4 : 0 ≤ lab (consX x r) (m + 1) := by
          show 0 ≤ (((r m).map fun p : ℝ × X => (|p.1|, p.2)).map Prod.fst).getD 0
          cases r m with
          | none => exact le_rfl
          | some p => exact abs_nonneg _
        linarith
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    refine ite_eq_left ⟨0, rfl, ?_⟩
    show (-1 : ℝ) < (((r m).map fun p : ℝ × X => (|p.1|, p.2)).map Prod.fst).getD 0
    cases r m with
    | none => exact neg_one_lt_zero
    | some p => exact neg_one_lt_zero.trans_le (abs_nonneg _)

theorem len_cons (G : X → ℝ≥0∞) (x : X) (r : RawChain X) (n : ℕ) : S05M5.len G (consX x r) (n + 1) = S05M5.len G r n := by
  have h : consX x r (n + 1) = (r n).map fun p => (|p.1|, p.2) := rfl
  unfold S05M5.len
  rw [h]
  cases r n with
  | none => rfl
  | some p => rfl

theorem run_zero (L G : X → ℝ≥0∞) (r : RawChain X) : rawRun L 0 G r = ∑' n, S05M5.len G r n := by
  unfold rawRun
  refine tsum_congr fun n => ?_
  rw [Nat.cast_zero, zero_mul, POIA.nexp_zero, one_mul]

theorem rawRun_cons (L G : X → ℝ≥0∞) (x : X) (r : RawChain X) : rawRun L 0 G (consX x r) = G x + rawRun L 0 G r := by
  have h0 : S05M5.len G (consX x r) 0 = G x := rfl
  have h1 : ∑' n, S05M5.len G (consX x r) n = S05M5.len G (consX x r) 0 + ∑' n, S05M5.len G (consX x r) (n + 1) :=
    tsum_eq_zero_add' (f := fun n => S05M5.len G (consX x r) n) ENNReal.summable
  have h2 : ∑' n, S05M5.len G (consX x r) (n + 1) = ∑' n, S05M5.len G r n := tsum_congr fun n => len_cons G x r n
  exact (run_zero L G _).trans (h1.trans ((congrArg₂ (· + ·) h0 h2).trans (congrArg (G x + ·) (run_zero L G r).symm)))

end

theorem cons_map (g : HField) (r : RawChain HField) : (consBead g r).map (Bead.of 2) = consX (Bead.of 2 g) (r.map (Bead.of 2)) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    show ((r n).map fun p : ℝ × HField => (|p.1|, p.2)).map _ = ((r n).map _).map _
    cases r n <;> rfl

theorem aa_cons {g : HField} (A : Af g) (r : RawChain HField) (Θ : Tst) : aa Θ (plainBeads 2 (consBead g r)) = wr Θ.1 g := by
  show rawFst (cls (wr Θ.1)) ((consBead g r).map (Bead.of 2)) = _
  rw [cons_map, rawFst_cons, A.cls_wr Θ.2.meas]

theorem wr_one (g : HField) : wr one.1 g = at' g := by unfold wr one at'; simp

/-- The test on one bead. -/
def Ag (w : Win) (Ls : List Tst) (g : HField) : ℝ≥0∞ := pk w (at' g) (Ls.map fun Θ => wr Θ.1 g)

theorem measurable_Ag (w : Win) (Ls : List Tst) : Measurable (Ag w Ls) := measurable_pk w Ls measurable_at fun Θ _ => measurable_wr Θ.2.meas

theorem Ag_le (w : Win) (Ls : List Tst) (g : HField) : Ag w Ls g ≤ pb w Ls.length := by
  have := pk_le w (at' g) (Ls.map fun Θ => wr Θ.1 g); rwa [List.length_map] at this

theorem lf_cons {g : HField} (A : Af g) (r : RawChain HField) (w : Win) (Ls : List Tst) : lf w Ls (plainBeads 2 (consBead g r)) = Ag w Ls g := by
  unfold lf Ag
  rw [aa_cons A, wr_one, funext fun Θ : Tst => aa_cons A r Θ]

theorem lf_single {g : HField} (A : Af g) (w : Win) (Ls : List Tst) : lf w Ls (plainBeads 2 (RawChain.single g)) = Ag w Ls g := by
  have h : ∀ Θ : Tst, aa Θ (plainBeads 2 (RawChain.single g)) = wr Θ.1 g := fun Θ => by
    have hA : ∀ i : Occ (RawChain.single g), Af (ob (RawChain.single g) i) := fun i => by
      have e := S05M5.eq_some (RawChain.single g) i
      have e2 : g = ob (RawChain.single g) i := (S13C0.single_eq e).2
      rw [← e2]; exact A
    rw [aa_plain Θ hA]
    unfold rawFst
    rw [tsum_eq_single 0]
    · rw [ite_eq_right]
      · simp [S05M5.len, RawChain.single]
      · rintro ⟨m, h1, h2⟩
        by_cases hm : m = 0
        · subst hm; exact lt_irrefl _ h2
        · simp [RawChain.single, hm] at h1
    · intro n hn
      rw [len_none (by simp [RawChain.single, hn]), ite_self]
  unfold lf Ag
  rw [h, wr_one, funext h]

/-! ## Good chains -/

/-- All beads are good, the lengths are finite, the labels are different. -/
structure Gc (r : RawChain HField) : Prop where
  bd : ∀ i : Occ r, Bd (ob r i)
  fin : ∀ s, chainLen 2 s r < ⊤
  inj : ∀ m n, (r m).isSome → (r n).isSome → lab r m = lab r n → m = n

theorem ae_gc (s : Side) {T : ℝ} (hT : 0 < T) : ∀ᵐ r ∂chainBy 2 1 s T, Gc r ∧ chainLen 2 s r = ENNReal.ofReal T := by
  obtain ⟨G, g1, -, g3, g4⟩ := exists_bd
  have h1 := ((P434.q3_chain 2 P291.near_two).2.2.1 s T hT).2.2
  rw [P291.weight_two] at h1
  filter_upwards [h1, P291.trunk_one P434.q3_chain g1 g3 s T hT] with r k1 k2
  exact ⟨⟨fun i => g4 _ (k2.1 i (lab r i, ob r i) (S05M5.eq_some r i)), k1.1.2.1, k1.1.2.2⟩, k1.2⟩

theorem ae_gc_up : ∀ᵐ r ∂S41.chainUpTo 2 1, Gc r := by
  obtain ⟨G, g1, -, g3, g4⟩ := exists_bd
  have h1 := (P434.q3_chain 2 P291.near_two).1
  rw [P291.weight_two] at h1
  filter_upwards [h1, P291.upto_in P434.q3_chain g1 g3] with r k1 k2
  exact ⟨fun i => g4 _ (k2 i (lab r i, ob r i) (S05M5.eq_some r i)), k1.1.2.1, k1.1.2.2⟩

theorem tsum_len {r : RawChain HField} (s : Side) (F : HField → ℝ≥0∞) (h : ∀ i : Occ r, F (ob r i) = len 2 s (ob r i)) :
    ∑' n, S05M5.len F r n = chainLen 2 s r := by
  unfold S41.chainLen
  refine tsum_congr fun n => ?_
  by_cases hn : (r n).isSome
  · have e := S05M5.eq_some r ⟨n, hn⟩
    have h1 := h ⟨n, hn⟩
    show (r n).elim 0 _ = (r n).elim 0 _
    have e' : r n = some (lab r n, ob r ⟨n, hn⟩) := e
    rw [e']; exact h1
  · rw [Option.not_isSome_iff_eq_none] at hn
    show (r n).elim 0 _ = (r n).elim 0 _
    rw [hn]; rfl

theorem Gc.tk {r : RawChain HField} (C : Gc r) : tk (plainBeads 2 r) = chainLen 2 .left r := by
  rw [tk_plain fun i => ⟨1, one_pos, (((C.bd i).ry .left).rq 1).1⟩]
  exact tsum_len .left _ fun i => by rw [((C.bd i).ry .left).sk_eq, (C.bd i).et]

theorem Gc.total {r : RawChain HField} (C : Gc r) (s : Side) : bb s (0, one) (plainBeads 2 r) = chainLen 2 s r := by
  rw [bb_total s fun i => (C.bd i).ry s]
  exact tsum_len s _ fun i => (C.bd i).et s

theorem Gc.chn {r : RawChain HField} (C : Gc r) (s : Side) : Chn s r := ⟨fun i => (C.bd i).ry s, by
  rw [tsum_len s _ fun i => (C.bd i).et s]; exact C.fin s, fun i j e => Subtype.ext (C.inj i j i.2 j.2 e)⟩

theorem tk_cons {g : HField} (B : Bd g) {r : RawChain HField} (C : Gc r) : tk (plainBeads 2 (consBead g r)) = len 2 .left g + chainLen 2 .left r := by
  rw [← C.tk]
  show rawRun (cls (sk .left)) 0 (cls (sk .left)) ((consBead g r).map (Bead.of 2)) = _ + rawRun (cls (sk .left)) 0 (cls (sk .left)) (r.map (Bead.of 2))
  rw [cons_map, rawRun_cons, (B.ry .left).cls_sk, B.et]

end CriticalFK.P435
