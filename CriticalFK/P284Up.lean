import CriticalFK.P284BD
import MoT.S04J0B
import MoT.S04J1
import MoT.Sk04JoinC

/-! P284: lists of beads up to a label `u`: measurability, lengths, constants added to all beads, and what holds almost surely for the Poisson
list with the intensity `du ⊗ ν` for all `u` at once. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
open CriticalFK.S41

namespace CriticalFK.P284

variable {γ : ℝ}

/-- The Poisson list. -/
abbrev PP (ν : Measure HField) [SFinite ν] : Measure (RawChain HField) := poissonSeq (S04J0.labelled ν)

/-- The list with the constant `a` added to every bead. -/
def allShift (a : ℝ) (r : RawChain HField) : RawChain HField := r.map fun h => IGBlueprint.shift h a

theorem setChainLen_eq (s : Side) (l : ℝ) (r : RawChain HField) :
    setChainLen γ s l r = allShift (2 / γ * Real.log (l / (chainLen γ s r).toReal)) r := rfl

/-! ## Entries -/

theorem upTo_some {r : RawChain HField} {u : ℝ} {n : ℕ} {p : ℝ × HField} : upTo u r n = some p ↔ r n = some p ∧ p.1 ≤ u := by
  unfold upTo
  cases h : r n with
  | none => simp
  | some q =>
    rw [show lab r n = q.1 by simp [lab, h]]
    by_cases h' : q.1 ≤ u
    · simp only [h', ite_true, Option.some.injEq]
      exact ⟨fun e => ⟨e, e ▸ h'⟩, fun e => e.1⟩
    · simp only [h', ite_false, Option.some.injEq]
      exact ⟨fun e => (nomatch e), fun e => absurd (e.1 ▸ e.2) h'⟩

theorem allShift_some {r : RawChain HField} {a : ℝ} {n : ℕ} {p : ℝ × HField} :
    allShift a r n = some p ↔ ∃ q, r n = some q ∧ p = (q.1, IGBlueprint.shift q.2 a) := by
  unfold allShift RawChain.map
  cases h : r n with
  | none => simp
  | some q => simp [eq_comm]

/-- Length of the beads with label at most `u`, as an integral of the point measure. -/
def lam (γ : ℝ) (s : Side) (u : ℝ) (N : Measure (ℝ × HField)) : ℝ≥0∞ := ∫⁻ q, (if q.1 ≤ u then len γ s q.2 else 0) ∂N

theorem measurable_term (γ : ℝ) (s : Side) (u : ℝ) : Measurable fun q : ℝ × HField => if q.1 ≤ u then len γ s q.2 else 0 :=
  Measurable.ite (measurableSet_le measurable_fst measurable_const) ((P285.measurable_len γ s).comp measurable_snd) measurable_const

theorem measurable_lam (γ : ℝ) (s : Side) (u : ℝ) : Measurable (lam γ s u) := Measure.measurable_lintegral (measurable_term γ s u)

theorem chainLen_upTo (γ : ℝ) (s : Side) (u : ℝ) (r : RawChain HField) :
    chainLen γ s (upTo u r) = ∑' n, (r n).elim 0 fun q => if q.1 ≤ u then len γ s q.2 else 0 := by
  unfold chainLen upTo
  refine tsum_congr fun n => ?_
  cases h : r n with
  | none => simp
  | some q =>
    rw [show lab r n = q.1 by simp [lab, h]]
    by_cases h' : q.1 ≤ u <;> simp [h']

theorem chainLen_lam (γ : ℝ) (s : Side) (u : ℝ) (r : RawChain HField) : chainLen γ s (upTo u r) = lam γ s u (pointMeasure r) := by
  rw [chainLen_upTo, lam, S04J0.lintegral_pointMeasure _ (measurable_term γ s u)]

theorem chainLen_allShift (γ : ℝ) (s : Side) (a : ℝ) (r : RawChain HField) :
    chainLen γ s (allShift a r) = ENNReal.ofReal (Real.exp (γ / 2 * a)) * chainLen γ s r := by
  unfold chainLen
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold allShift RawChain.map
  cases r n with
  | none => simp
  | some q => simp [P285.len_shift]

/-! ## Measurability -/

theorem measurable_lab (n : ℕ) : Measurable fun r : RawChain HField => lab r n := by
  have e : (fun r : RawChain HField => lab r n) = fun r => (r n).elim 0 Prod.fst := by
    funext r; unfold lab; cases r n <;> simp
  rw [e]
  exact (S04J0.measurable_elim 0 measurable_fst).comp (measurable_pi_apply n)

theorem measurable_upTo : Measurable fun p : ℝ × RawChain HField => upTo p.1 p.2 :=
  measurable_pi_iff.2 fun n => Measurable.ite (measurableSet_le ((measurable_lab n).comp measurable_snd) measurable_fst)
    ((measurable_pi_apply n).comp measurable_snd) measurable_const

theorem measurable_upTo' (u : ℝ) : Measurable (upTo u : RawChain HField → RawChain HField) := measurable_upTo.comp measurable_prodMk_left

theorem measurable_chainLen (γ : ℝ) (s : Side) : Measurable (chainLen γ s) :=
  Measurable.tsum fun n => (S04J0.measurable_elim 0 ((P285.measurable_len γ s).comp measurable_snd)).comp (measurable_pi_apply n)

theorem measurable_chainLens (γ : ℝ) : Measurable (chainLens γ) :=
  (measurable_chainLen γ .left).ennreal_toReal.prodMk (measurable_chainLen γ .right).ennreal_toReal

theorem measurable_allShift : Measurable fun p : ℝ × RawChain HField => allShift p.1 p.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  let g : ℝ × Option (ℝ × HField) → Option (ℝ × HField) := fun q =>
    if q.2.elim false (fun _ => true) = true then some ((q.2.elim 0 Prod.fst), IGBlueprint.shift (q.2.elim 0 Prod.snd) q.1) else none
  have hg : Measurable g := by
    have m1 : Measurable fun q : ℝ × Option (ℝ × HField) => q.2.elim false (fun _ => true) :=
      (S04J0.measurable_elim false measurable_const).comp measurable_snd
    refine Measurable.ite (m1 (measurableSet_singleton true)) (measurable_some.comp ?_) measurable_const
    exact ((S04J0.measurable_elim 0 measurable_fst).comp measurable_snd).prodMk
      (S04C3.meas_shift ((S04J0.measurable_elim 0 measurable_snd).comp measurable_snd) measurable_fst)
  have e : (fun p : ℝ × RawChain HField => allShift p.1 p.2 n) = fun p => g (p.1, p.2 n) := by
    funext p
    unfold allShift RawChain.map
    show _ = g (p.1, p.2 n)
    cases h : p.2 n with
    | none => simp [g]
    | some q => simp [g]
  rw [e]
  exact hg.comp (measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd))

theorem measurable_setChainLen (γ : ℝ) (s : Side) (l : ℝ) : Measurable (setChainLen γ s l) :=
  measurable_allShift.comp (((Real.measurable_log.comp ((measurable_chainLen γ s).ennreal_toReal.const_div l)).const_mul (2 / γ)).prodMk measurable_id)

/-! ## Almost surely, for all labels -/

/-- What holds almost surely. -/
structure Full (γ : ℝ) (r : RawChain HField) : Prop where
  mark : ∀ n t h, r n = some (t, h) → 0 < t ∧ Ok γ h
  ne : ∀ n m t x y, r n = some (t, x) → r m = some (t, y) → n = m
  sum : ∀ s, ∀ T : ℝ, ∑' n, (r n).elim 0 (fun q => if q.1 ≤ T then len γ s q.2 else 0) < ⊤
  dense : ∀ a b : ℝ, 0 ≤ a → a < b → ∃ n t h, r n = some (t, h) ∧ t ∈ Ioo a b

theorem BD.tail' {b : ℝ} {ν : Measure HField} (B : BD γ b ν) (s : Side) : ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧
    ∀ z : ℝ, 0 < z → ν {h | ENNReal.ofReal z < len γ s h} = K * ENNReal.ofReal (z ^ (-b)) := by
  obtain ⟨K, h1, h2⟩ := B.tail s
  exact ⟨ENNReal.ofReal K, ENNReal.ofReal_pos.2 h1, ENNReal.ofReal_lt_top, fun z hz => by rw [h2 z hz, ENNReal.ofReal_mul h1.le]⟩

theorem ae_full {b : ℝ} {ν : Measure HField} [SigmaFinite ν] (B : BD γ b ν) : ∀ᵐ r ∂PP ν, Full γ r := by
  have hs : ∀ s, ∀ᵐ r ∂PP ν, ∀ T : ℝ, ∑' n, (r n).elim 0 (fun q => if q.1 ≤ T then len γ s q.2 else 0) < ⊤ := fun s => by
    obtain ⟨K, -, h2, h3⟩ := B.tail' s
    exact S04J0.ae_sum_lt_top ν (P285.measurable_len γ s) (B.ok.mono fun h H => (H.1 s).2)
      (S04J0.lintegral_min_lt_top (P285.measurable_len γ s) h2 B.blt h3)
  have hd : ν univ = ⊤ := by
    obtain ⟨K, h1, -, h3⟩ := B.tail' .left
    exact S04J0.univ_eq_top h1 B.bpos h3
  filter_upwards [S04J0.ae_mark ν B.ok, S04J0.ae_labels_ne ν, S04J0.ae_dense ν hd, hs .left, hs .right] with r h1 h2 h3 h4 h5
  exact ⟨h1, h2, fun s => by cases s <;> assumption, h3⟩

theorem Full.len_lt {r : RawChain HField} (H : Full γ r) (s : Side) (u : ℝ) : chainLen γ s (upTo u r) < ⊤ := by
  rw [chainLen_upTo]; exact H.sum s u

theorem Full.len_pos {r : RawChain HField} (H : Full γ r) (s : Side) {u : ℝ} (hu : 0 < u) : 0 < chainLen γ s (upTo u r) := by
  obtain ⟨n, t, h, hn, ht⟩ := H.dense 0 u le_rfl hu
  rw [chainLen_upTo]
  refine lt_of_lt_of_le ?_ (ENNReal.le_tsum n)
  simp only [hn, Option.elim_some, ht.2.le, ite_true]
  exact ((H.mark n t h hn).2.1 s).1

theorem Full.infinite {r : RawChain HField} (H : Full γ r) {u : ℝ} (hu : 0 < u) : {n | (upTo u r n).isSome}.Infinite := by
  intro hf
  obtain ⟨n₀, t₀, h₀, e₀, ht₀⟩ := H.dense 0 u le_rfl hu
  have m₀ : n₀ ∈ {n | (upTo u r n).isSome} := by
    show (upTo u r n₀).isSome
    rw [upTo_some.2 ⟨e₀, ht₀.2.le⟩]; rfl
  obtain ⟨n₁, m₁, hmin⟩ := exists_min_image _ (fun n => lab r n) hf ⟨n₀, m₀⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 (show (upTo u r n₁).isSome from m₁)
  obtain ⟨e₁, hu₁⟩ := upTo_some.1 hp
  have hp0 := (H.mark n₁ p.1 p.2 e₁).1
  obtain ⟨n₂, t₂, h₂, e₂, ht₂⟩ := H.dense 0 p.1 le_rfl hp0
  have h3 := hmin n₂ (by
    show (upTo u r n₂).isSome
    rw [upTo_some.2 ⟨e₂, ht₂.2.le.trans hu₁⟩]; rfl)
  rw [show lab r n₁ = p.1 by simp [lab, e₁], show lab r n₂ = t₂ by simp [lab, e₂]] at h3
  exact absurd ht₂.2 (not_lt.2 h3)

/-- The tests see the chain up to `u`, whatever constant is added. -/
theorem Full.seen {r : RawChain HField} (H : Full γ r) (u a : ℝ) : Seen γ (allShift a (upTo u r)) := by
  refine ⟨fun n p hp => ?_, fun s => ?_, fun m n hm hn e => ?_⟩
  · obtain ⟨q, hq, rfl⟩ := allShift_some.1 hp
    exact ok_seen ((H.mark n q.1 q.2 (upTo_some.1 hq).1).2.shift a)
  · rw [chainLen_allShift]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (H.len_lt s u)
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.1 hn
    rw [show lab _ m = p.1 by simp [lab, hp], show lab _ n = p'.1 by simp [lab, hp']] at e
    obtain ⟨q, hq, rfl⟩ := allShift_some.1 hp
    obtain ⟨q', hq', rfl⟩ := allShift_some.1 hp'
    have e' : q.1 = q'.1 := e
    refine H.ne m n q.1 q.2 q'.2 (upTo_some.1 hq).1 ?_
    rw [e']; exact (upTo_some.1 hq').1

theorem allShift_zero (r : RawChain HField) : allShift 0 r = r := by
  funext n
  unfold allShift RawChain.map
  cases r n <;> simp [shift_zero']

/-- A property which need not be measurable passes to an image. -/
theorem ae_push' {Ω F : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace F] [StandardBorelSpace F]
    {P : Measure Ω} [SFinite P] {D : Ω → F} (hD : Measurable D) {p : F → Prop} (h : ∀ᵐ ω ∂P, p (D ω)) : ∀ᵐ x ∂P.map D, p x := by
  by_cases h0 : P = 0
  · subst h0; simp
  have : NeZero P := ⟨h0⟩
  have : Nonempty Ω := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact h0 (Measure.eq_zero_of_isEmpty P)
  have h1 : ∀ᵐ ω ∂P.toFinite, p (D ω) := (toFinite_absolutelyContinuous P).ae_le h
  exact ((absolutelyContinuous_toFinite P).map hD).ae_le (P131.ae_push hD h1)

end CriticalFK.P284
