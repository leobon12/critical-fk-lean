import CriticalFK.P766JP857Path

/-! Copy of `P857Sel` for the path `jumpReadout` (P766).
P857 (`P470.Gap6`), part 2: every pick is either behind the first passage or a jump of the frozen path with a known number. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J.P857
open CriticalFK.P470
open S05 P470
open P104 (ctest jInt)
open LQGMetric (CoordJ)

/-- `none`: the pick is behind the passage; `some m`: it is the `m`-th jump of the frozen path (and not one with a smaller number). -/
def Slot (a : Bool) (r : ℝ) (v : LengthPath) (p : ℝ≥0 × Bool) : Option ℕ → Prop
  | none => hit a r v < p.1
  | some m => (p.1 : ℝ≥0∞) ≤ hit a r v ∧ nth (fr a r v) m = p ∧ ∀ k < m, nth (fr a r v) k ≠ p

variable {a : Bool} {r : ℝ}

theorem slot_uniq {v : LengthPath} {p : ℝ≥0 × Bool} : ∀ {c c' : Option ℕ}, Slot a r v p c → Slot a r v p c' → c = c'
  | none, none, _, _ => rfl
  | none, some _, h, h' => absurd h (not_lt.2 h'.1)
  | some _, none, h, h' => absurd h' (not_lt.2 h.1)
  | some m, some m', h, h' => by
    rcases lt_trichotomy m m' with k | k | k
    · exact absurd h.2.1 (h'.2.2 m k)
    · rw [k]
    · exact absurd h'.2.1 (h.2.2 m' k)

theorem slot_ex {v : LengthPath} {p : ℝ≥0 × Bool} (h : (p.1 : ℝ≥0∞) ≤ hit a r v → ∃ m, nth (fr a r v) m = p) : ∃ c, Slot a r v p c := by
  rcases lt_or_ge (hit a r v) p.1 with k | k
  · exact ⟨none, k⟩
  · exact ⟨some (Nat.find (h k)), k, Nat.find_spec (h k), fun j hj => Nat.find_min (h k) hj⟩

theorem measurableSet_slot {p : LengthPath → ℝ≥0 × Bool} (hp : Measurable p) : ∀ c, MeasurableSet {v | Slot a r v (p v) c}
  | none => measurableSet_lt (measurable_hit a r) hp.fst.coe_nnreal_ennreal
  | some m => by
    have h1 : ∀ k, MeasurableSet {v | nth (fr a r v) k = p v} := fun k => measurableSet_eq_fun ((measurable_nth k).comp (measurable_fr a r)) hp
    have e : {v | Slot a r v (p v) (some m)} = {v | ((p v).1 : ℝ≥0∞) ≤ hit a r v} ∩ ({v | nth (fr a r v) m = p v} ∩
        ⋂ k, ⋂ (_ : k < m), {v | nth (fr a r v) k = p v}ᶜ) := by
      ext v; simp only [Slot, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, ne_eq]
    rw [e]
    exact (measurableSet_le hp.fst.coe_nnreal_ennreal (measurable_hit a r)).inter ((h1 m).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (h1 k).compl))

variable {n : ℕ}

def Sel (a : Bool) (r : ℝ) (τ : Tst n) (c : Fin n → Option ℕ) (v : LengthPath) : Prop := ∀ i, Slot a r v (τ.p v i) (c i)

theorem measurableSet_sel (τ : Tst n) (c : Fin n → Option ℕ) : MeasurableSet {v | Sel a r τ c v} := by
  have e : {v | Sel a r τ c v} = ⋂ i, {v | Slot a r v (τ.p v i) (c i)} := by ext v; simp only [Sel, mem_ofPred_eq, mem_iInter]
  rw [e]
  exact MeasurableSet.iInter fun i => measurableSet_slot ((measurable_pi_apply i).comp τ.mp) _

/-- The test on the paths with the selection `c`. -/
def cut (a : Bool) (r : ℝ) (τ : Tst n) (c : Fin n → Option ℕ) : Tst n where
  θ v := if Sel a r τ c v then τ.θ v else 0
  p := τ.p
  G := τ.G
  mθ := Measurable.ite (measurableSet_sel τ c) τ.mθ measurable_const
  mp := τ.mp
  mG := τ.mG
  iG := τ.iG
  lθ v := by split_ifs; exacts [τ.lθ v, zero_le]
  lG := τ.lG

theorem cut_ne {τ : Tst n} {c : Fin n → Option ℕ} {v : LengthPath} (h : (cut a r τ c).θ v ≠ 0) : Sel a r τ c v ∧ τ.θ v ≠ 0 := by
  change (if Sel a r τ c v then τ.θ v else 0) ≠ 0 at h
  split_ifs at h with k
  · exact ⟨k, h⟩
  · exact absurd rfl h

/-- What a finite value of the longer word says. -/
theorem wt_split {ρ : Frac} {w : P470.Word} {v : LengthPath} {t : ℝ≥0} (h : wt ((a, ρ) :: w) v = t) :
    ∃ e s : ℝ≥0, hit a (ρ.1 : ℝ) v = e ∧ wt w (shiftL v e) = s ∧ e + s = t := by
  obtain ⟨e, s, h1, h2, h3⟩ := wt_cons.1 h
  exact ⟨e, s, hit_eq.2 h1, h2, h3⟩

section Cut
variable {ρ : Frac} {w : P470.Word} {τ : Tst n} (c : Fin n → Option ℕ)

theorem cut_closed (h : τ.Closed (wt ((a, ρ) :: w))) : (cut a (ρ.1 : ℝ) τ c).Closed (wt ((a, ρ) :: w)) := fun v v' t h1 h2 => by
  obtain ⟨k1, k2⟩ := h v v' t h1 h2
  obtain ⟨e, s, h3, -, h5⟩ := wt_split h1
  have h6 : Agree e v v' := h2.mono (h5 ▸ le_self_add)
  have h7 : Sel a (ρ.1 : ℝ) τ c v' ↔ Sel a (ρ.1 : ℝ) τ c v := by
    refine forall_congr' fun i => ?_
    rw [k2]
    cases c i <;> simp only [Slot, h3, hit_agree h3 h6, fr_congr h3 h6]
  refine ⟨?_, k2⟩
  show (if _ then _ else _) = if _ then _ else _
  simp only [h7, k1]

theorem cut_ok {σ : LengthPath → ℝ≥0∞} (h : τ.Ok σ) : (cut a r τ c).Ok σ := fun v hv => h v (cut_ne hv).2
theorem cut_before {σ : LengthPath → ℝ≥0∞} (h : τ.Before σ) : (cut a r τ c).Before σ := fun v hv => h v (cut_ne hv).2

/-- Every path with a positive weight has exactly one selection. -/
theorem W_sum (h : τ.Ok (wt ((a, ρ) :: w))) (E : S05.E) : τ.W E = ∑' c, (cut a (ρ.1 : ℝ) τ c).W E := by
  have e1 : ∀ c, (cut a (ρ.1 : ℝ) τ c).W E = (if Sel a (ρ.1 : ℝ) τ c E.lengths then τ.θ E.lengths else 0) * ∏ i, jumpPayload E (τ.p E.lengths i) (τ.G i) :=
    fun _ => rfl
  simp only [e1]
  rw [ENNReal.tsum_mul_right]
  show τ.θ _ * _ = _
  congr 1
  by_cases h0 : τ.θ E.lengths = 0
  · simp only [h0, ite_self, tsum_zero]
  obtain ⟨t, h1, -, -, h2⟩ := h _ h0
  obtain ⟨e, s, h3, -, -⟩ := wt_split h1
  have h4 : ∀ i, ∃ c, Slot a (ρ.1 : ℝ) E.lengths (τ.p E.lengths i) c := fun i => slot_ex fun k => by
    rw [h3, ENNReal.coe_le_coe] at k
    refine exists_nth (h2 i).1 ?_
    rw [← (agree_fr h3).jump k]; exact (h2 i).2.2
  choose c hc using h4
  rw [tsum_eq_single c fun c' h' => ite_eq_right fun k => h' (funext fun i => slot_uniq (k i) (hc i))]
  exact (ite_eq_left (show Sel a (ρ.1 : ℝ) τ c E.lengths from hc)).symm

theorem aem_jInt (H : Hyp) {z : ℝ × ℝ} (T : Typ z) {t : LengthPath → ℝ≥0} (ht : Measurable t) (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) :
    AEMeasurable (fun x => jInt 2 (ctest 2 Φ) ((Ln x).val (t (Ln x)))) (sL z) :=
  ((measurable_jInt Φ).comp (P104.measurable_eval measurable_id ht)).comp_aemeasurable (H.aem_ln T)

/-- It is enough to prove the law for each selection. -/
theorem law_of_cuts (H : Hyp) {z : ℝ × ℝ} (T : Typ z) (h : τ.Ok (wt ((a, ρ) :: w)))
    (hc : ∀ c, LawAt z (wt ((a, ρ) :: w)) (cut a (ρ.1 : ℝ) τ c)) : LawAt z (wt ((a, ρ) :: w)) τ := fun Φ => by
  have hm := (measurable_wt ((a, ρ) :: w)).ennreal_toNNReal
  simp only [W_sum h, ← ENNReal.tsum_mul_right]
  have m1 : ∀ c, AEMeasurable (fun x => (cut a (ρ.1 : ℝ) τ c).W (ex x) * postValue (ex x) (wt ((a, ρ) :: w) (Ln x)).toNNReal (ctest 2 Φ)) (sL z) :=
    fun c => ((cut a (ρ.1 : ℝ) τ c).aemW T.meas).mul (H.aem_post T hm Φ)
  have m2 : ∀ c, AEMeasurable (fun x => (cut a (ρ.1 : ℝ) τ c).W (ex x) * jInt 2 (ctest 2 Φ) ((Ln x).val (wt ((a, ρ) :: w) (Ln x)).toNNReal)) (sL z) :=
    fun c => ((cut a (ρ.1 : ℝ) τ c).aemW T.meas).mul (aem_jInt H T hm Φ)
  rw [lintegral_tsum m1, lintegral_tsum m2]
  exact tsum_congr fun c => hc c Φ

end Cut
end CriticalFK.P766.J.P857
