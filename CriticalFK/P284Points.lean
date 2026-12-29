import CriticalFK.P284Tests
import CriticalFK.P284Factor

/-! P284: two seen chains with the same values of the countable family of tests are the same chain of surfaces. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical unitInterval
open CriticalFK.S41

namespace CriticalFK.P284

variable {γ : ℝ}

/-- The point of the bead `m`. -/
def pt (γ : ℝ) (s : Side) (r : RawChain HField) (m : ℕ) (p : ℝ × HField) : ℝ × S04.DiskState := ((chainStart γ r s m).toReal, state γ p.2)

/-- The point measure of the coordinates, with the weights `cutoff n`. -/
def pm (γ : ℝ) (s : Side) (n : ℕ) (r : RawChain HField) : Measure (Co → I) :=
  Measure.sum fun m => (r m).elim 0 fun p => ENNReal.ofReal (cutoff n (mass (state γ p.2))) • Measure.dirac (coord (pt γ s r m p))

theorem pm_finite {r : RawChain HField} (h : Seen γ r) (s : Side) (n : ℕ) : IsFiniteMeasure (pm γ s n r) := by
  constructor
  rw [pm, Measure.sum_apply _ MeasurableSet.univ]
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun m => ENNReal.ofReal ((n : ℝ) + 1) *
    (r m).elim 0 (fun p => ENNReal.ofReal (mass (state γ p.2)))) fun m => ?_) ?_
  · cases r m with
    | none => simp
    | some p =>
      simp only [Option.elim_some, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (cutoff_le n (mass_nonneg _))
  · rw [ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (seen_sum h)

/-- The moments are the sums of the tests. -/
theorem pm_moment {r : RawChain HField} (h : Seen γ r) (s : Side) (n : ℕ) (l : List Co) :
    ∫ x, (l.map fun i => (x i : ℝ)).prod ∂pm γ s n r = ∑' m, term γ s (test (n, l)) r m := by
  have := pm_finite h s n
  have hc : Continuous fun x : Co → I => (l.map fun i => (x i : ℝ)).prod := continuous_list_prod _ fun i _ => by fun_prop
  have hi : Integrable (fun x : Co → I => (l.map fun i => (x i : ℝ)).prod) (pm γ s n r) :=
    (BoundedContinuousFunction.mkOfCompact ⟨_, hc⟩).integrable _
  rw [pm] at hi ⊢
  rw [integral_sum_measure hi]
  refine tsum_congr fun m => ?_
  unfold term
  cases r m with
  | none => simp
  | some p =>
    simp only [Option.elim_some, integral_smul_measure, integral_dirac, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (cutoff_nonneg _ _)]
    rfl

/-- **The points are read.** -/
theorem points_of_tests {r r' : RawChain HField} (s : Side) (h : Seen γ r) (h' : Seen γ r')
    (e : ∀ j, laplace γ s (test j) r = laplace γ s (test j) r') {m : ℕ} {p : ℝ × HField} (hp : r m = some p) :
    ∃ m' p', r' m' = some p' ∧ (chainStart γ r' s m').toReal = (chainStart γ r s m).toReal ∧ (state γ p'.2).1 = (state γ p.2).1 := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < cutoff n (mass (state γ p.2)) := by
    have h0 := seen_mass_pos h hp
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / mass (state γ p.2))
    refine ⟨n, lt_min one_pos (lt_max_of_lt_right ?_)⟩
    rw [div_lt_iff₀ h0] at hn
    nlinarith
  have := pm_finite h s n
  have := pm_finite h' s n
  have e1 : pm γ s n r = pm γ s n r' := cube_ext fun l => by
    rw [pm_moment h, pm_moment h']
    have := e (n, l)
    rw [laplace_eq, laplace_eq] at this
    exact neg_injective (Real.exp_injective this)
  have e2 : pm γ s n r {coord (pt γ s r m p)} ≠ 0 := by
    rw [pm, Measure.sum_apply _ (measurableSet_singleton _)]
    intro h0
    have := ENNReal.tsum_eq_zero.1 h0 m
    rw [hp] at this
    simp [hn] at this
    exact absurd this (not_le.2 hn)
  rw [e1, pm, Measure.sum_apply _ (measurableSet_singleton _), Ne, ENNReal.tsum_eq_zero, not_forall] at e2
  obtain ⟨m', hm'⟩ := e2
  cases hp' : r' m' with
  | none => rw [hp'] at hm'; exact absurd rfl hm'
  | some p' =>
    rw [hp'] at hm'
    have h3 : coord (pt γ s r' m' p') = coord (pt γ s r m p) := by
      by_contra hne
      refine hm' ?_
      simp [hne]
    obtain ⟨a, b⟩ := coord_inj h3
    exact ⟨m', p', hp', a, b⟩

/-! ## The starts are ordered as the labels -/

theorem lab_some {r : RawChain HField} {m : ℕ} {p : ℝ × HField} (hp : r m = some p) : lab r m = p.1 := by simp [lab, hp]
theorem field_some {r : RawChain HField} {m : ℕ} {p : ℝ × HField} (hp : r m = some p) : fieldAt r m = p.2 := by simp [fieldAt, hp]

theorem start_le_len (r : RawChain HField) (s : Side) (m : ℕ) : chainStart γ r s m ≤ chainLen γ s r := by
  refine ENNReal.tsum_le_tsum fun j => ?_
  rw [← elim_len]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd h1.1 h2
  · exact zero_le
  · exact le_rfl

theorem start_lt {r : RawChain HField} (h : Seen γ r) (s : Side) {m m' : ℕ} {p p' : ℝ × HField} (hp : r m = some p) (hp' : r m' = some p')
    (hl : p.1 < p'.1) : (chainStart γ r s m).toReal < (chainStart γ r s m').toReal := by
  have hf : ∀ k, chainStart γ r s k < ⊤ := fun k => (start_le_len r s k).trans_lt (h.2.1 s)
  refine (ENNReal.toReal_lt_toReal (hf m).ne (hf m').ne).2 ?_
  have h1 : chainStart γ r s m + len γ s p.2 ≤ chainStart γ r s m' := by
    have e : len γ s p.2 = ∑' j, if j = m then len γ s p.2 else 0 := (tsum_ite_eq m fun _ => len γ s p.2).symm
    rw [e]
    unfold chainStart
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun j => ?_
    rw [lab_some hp, lab_some hp']
    by_cases hj : j = m
    · subst hj
      rw [lab_some hp, field_some hp]
      simp [hp, hl]
    · simp only [hj, ite_false, add_zero]
      split_ifs with a b b
      · exact le_rfl
      · exact absurd ⟨a.1, a.2.trans hl⟩ b
      · exact zero_le
      · exact le_rfl
  exact (ENNReal.lt_add_right (hf m).ne ((h.1 m p hp).1 s).ne').trans_le h1

theorem start_iff {r : RawChain HField} (h : Seen γ r) (s : Side) {m m' : ℕ} {p p' : ℝ × HField} (hp : r m = some p) (hp' : r m' = some p') :
    (chainStart γ r s m).toReal < (chainStart γ r s m').toReal ↔ p.1 < p'.1 := by
  refine ⟨fun hs => ?_, start_lt h s hp hp'⟩
  by_contra hl
  rcases (not_lt.1 hl).lt_or_eq with h1 | h1
  · exact absurd (start_lt h s hp' hp h1) hs.asymm
  · have := h.2.2 m m' (by simp [hp]) (by simp [hp']) (by rw [lab_some hp, lab_some hp', h1])
    subst this
    exact lt_irrefl _ hs

theorem start_inj {r : RawChain HField} (h : Seen γ r) (s : Side) {m m' : ℕ} {p p' : ℝ × HField} (hp : r m = some p) (hp' : r m' = some p')
    (e : (chainStart γ r s m).toReal = (chainStart γ r s m').toReal) : m = m' := by
  refine h.2.2 m m' (by simp [hp]) (by simp [hp']) ?_
  rw [lab_some hp, lab_some hp']
  exact le_antisymm (not_lt.1 fun hl => (start_lt h s hp' hp hl).ne' e) (not_lt.1 fun hl => (start_lt h s hp hp' hl).ne e)

/-- The surface is a function of the field of the state. -/
theorem bead_eq {r r' : RawChain HField} (h : Seen γ r) (h' : Seen γ r') {m m' : ℕ} {p p' : ℝ × HField} (hp : r m = some p) (hp' : r' m' = some p')
    (e : (state γ p'.2).1 = (state γ p.2).1) : Bead.of γ p'.2 = Bead.of γ p.2 := by
  obtain ⟨-, a, b, -⟩ := h.1 m p hp
  obtain ⟨-, a', b', -⟩ := h'.1 m' p' hp'
  rw [← a, ← a', ← b, ← b', e]

/-- **Two seen chains with the same tests are the same chain.** -/
theorem plain_eq {r r' : RawChain HField} (s : Side) (h : Seen γ r) (h' : Seen γ r')
    (e : ∀ j, laplace γ s (test j) r = laplace γ s (test j) r') : plainBeads γ r = plainBeads γ r' := by
  have P : ∀ n : {n // ((r.map (Bead.of γ)) n).isSome}, ∃ p, r n = some p := fun n => by
    have := n.2
    rw [RawChain.map, Option.isSome_map] at this
    exact Option.isSome_iff_exists.1 this
  have P' : ∀ n : {n // ((r'.map (Bead.of γ)) n).isSome}, ∃ p, r' n = some p := fun n => by
    have := n.2
    rw [RawChain.map, Option.isSome_map] at this
    exact Option.isSome_iff_exists.1 this
  choose p hp using P
  choose p' hp' using P'
  have Q := fun n => points_of_tests s h h' e (hp n)
  choose f q hq hs hb using Q
  let F : {n // ((r.map (Bead.of γ)) n).isSome} → {n // ((r'.map (Bead.of γ)) n).isSome} := fun n =>
    ⟨f n, by rw [RawChain.map, Option.isSome_map, hq n]; rfl⟩
  have hF : Function.Bijective F := by
    refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · have h1 : f a = f b := congrArg Subtype.val hab
      refine Subtype.ext (start_inj h s (hp a) (hp b) ?_)
      rw [← hs a, ← hs b, h1]
    · obtain ⟨m, q', h1, h2, h3⟩ := points_of_tests s h' h (fun j => (e j).symm) (hp' b)
      refine ⟨⟨m, by rw [RawChain.map, Option.isSome_map, h1]; rfl⟩, Subtype.ext ?_⟩
      exact start_inj h' s (hq _) (hp' b) ((hs _).trans h2)
  have g : ∀ n : {n // ((r.map (Bead.of γ)) n).isSome}, ((r.map (Bead.of γ)) n).get n.2 = ((p n).1, Bead.of γ (p n).2) := fun n => by simp [RawChain.map, hp n]
  have g' : ∀ n : {n // ((r.map (Bead.of γ)) n).isSome}, ((r'.map (Bead.of γ)) (F n)).get (F n).2 = ((q n).1, Bead.of γ (q n).2) := fun n => by
    have : r' (F n) = some (q n) := hq n
    simp [RawChain.map, this]
  refine Quotient.sound ⟨Equiv.ofBijective F hF, fun n => ?_, fun n m => ?_⟩
  · exact (congrArg Prod.snd (g n)).trans ((bead_eq h h' (hp n) (hq n) (hb n)).symm.trans (congrArg Prod.snd (g' n)).symm)
  · have e1 : ∀ k, (((r.map (Bead.of γ)) k.1).get k.2).1 = (p k).1 := fun k => congrArg Prod.fst (g k)
    have e2 : ∀ k, (((r'.map (Bead.of γ)) (F k)).get (F k).2).1 = (q k).1 := fun k => congrArg Prod.fst (g' k)
    show (((r.map (Bead.of γ)) n.1).get n.2).1 < (((r.map (Bead.of γ)) m.1).get m.2).1 ↔
      (((r'.map (Bead.of γ)) (F n)).get (F n).2).1 < (((r'.map (Bead.of γ)) (F m)).get (F m).2).1
    rw [e1, e1, e2, e2, ← start_iff h s (hp n) (hp m), ← start_iff h' s (hq n) (hq m), hs n, hs m]

end CriticalFK.P284
