import CriticalFK.S42Statements
import MoT.S04J1
import MoT.S04J0B
import MoT.S04C2BA

/-! P452, part 1: ordered chains. Measurability, what does not see the enumeration and the labels, and the image of a Poisson sequence. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P452

abbrev L := ℝ × ℝ

section
variable {X Y : Type}

/-! ## `SameChain` -/

theorem lab_some {r : RawChain X} {n : ℕ} {p : ℝ × X} (h : r n = some p) : lab r n = p.1 := by simp [lab, h]

theorem same_iff {r s : RawChain X} (h : SameChain r s) : ∃ φ : ℕ → ℕ,
    (∀ n p, r n = some p → ∃ q, s (φ n) = some q ∧ q.2 = p.2) ∧
    (∀ n m p p' q q', r n = some p → r m = some p' → s (φ n) = some q → s (φ m) = some q' → (p.1 < p'.1 ↔ q.1 < q'.1)) ∧
    ∀ n m p p', r n = some p → r m = some p' → φ n = φ m → n = m := by
  obtain ⟨e, h1, h2⟩ := h
  have hφ : ∀ (n : ℕ) (hn : (r n).isSome), (if hn : (r n).isSome then (e ⟨n, hn⟩).1 else 0) = (e ⟨n, hn⟩).1 := fun n hn => by rw [dite_eq_left hn]
  refine ⟨fun n => if hn : (r n).isSome then (e ⟨n, hn⟩).1 else 0, fun n p hp => ?_, fun n m p p' q q' hp hp' hq hq' => ?_, fun n m p p' hp hp' h => ?_⟩
  · have hn : (r n).isSome := by rw [hp]; rfl
    refine ⟨(s (e ⟨n, hn⟩).1).get (e ⟨n, hn⟩).2, ?_, ?_⟩
    · simp only [hφ n hn, Option.some_get]
    · rw [← h1 ⟨n, hn⟩]; simp only [hp, Option.get_some]
  · have hn : (r n).isSome := by rw [hp]; rfl
    have hm : (r m).isSome := by rw [hp']; rfl
    have h3 := h2 ⟨n, hn⟩ ⟨m, hm⟩
    simp only [hφ n hn] at hq
    simp only [hφ m hm] at hq'
    simpa only [hp, hp', hq, hq', Option.get_some] using h3
  · have hn : (r n).isSome := by rw [hp]; rfl
    have hm : (r m).isSome := by rw [hp']; rfl
    simp only [hφ n hn, hφ m hm] at h
    exact congrArg Subtype.val (e.injective (Subtype.ext h))

theorem same_of_index {r s : RawChain X} (h : ∀ n, (r n).map Prod.snd = (s n).map Prod.snd)
    (h2 : ∀ n m p p' q q', r n = some p → r m = some p' → s n = some q → s m = some q' → (p.1 < p'.1 ↔ q.1 < q'.1)) : SameChain r s := by
  have i : ∀ n, (r n).isSome ↔ (s n).isSome := fun n => by
    have := congrArg Option.isSome (h n)
    simp only [Option.isSome_map] at this
    rw [this]
  refine ⟨⟨fun n => ⟨n.1, (i _).1 n.2⟩, fun n => ⟨n.1, (i _).2 n.2⟩, fun _ => rfl, fun _ => rfl⟩, fun n => ?_, fun n m => ?_⟩
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 n.2
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ((i _).1 n.2)
    have := h n.1
    simp only [hp, hq, Option.map_some, Option.some.injEq] at this
    simpa only [Equiv.coe_fn_mk, hp, hq, Option.get_some] using this
  · obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 n.2
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 ((i _).1 n.2)
    obtain ⟨p', hp'⟩ := Option.isSome_iff_exists.1 m.2
    obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.1 ((i _).1 m.2)
    simpa only [Equiv.coe_fn_mk, hp, hq, hp', hq', Option.get_some] using h2 _ _ _ _ _ _ hp hp' hq hq'

theorem mk_eq {r s : RawChain X} : Chain.mk r = Chain.mk s ↔ SameChain r s :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem mk_same {r s : RawChain X} (h : Sk04.SamePoints r s) : Chain.mk r = Chain.mk s := by
  obtain ⟨e, he⟩ := h
  exact mk_eq.2 ⟨e, fun n => by rw [he], fun n m => by rw [he, he]⟩

/-- Sums over the beads do not see the enumeration and the labels. -/
theorem sum_le_of_same {r s : RawChain X} (h : SameChain r s) (f : X → ℝ≥0∞) :
    ∑' n, (r n).elim 0 (fun p => f p.2) ≤ ∑' n, (s n).elim 0 (fun p => f p.2) := by
  obtain ⟨φ, h1, -, h3⟩ := same_iff h
  let A := {n | (r n).isSome}
  have e1 : ∑' n, (r n).elim 0 (fun p => f p.2) = ∑' n : A, (r n).elim 0 (fun p => f p.2) := by
    refine (tsum_subtype_eq_of_support_subset ?_).symm
    intro n hn
    by_contra h'
    have : r n = none := by simpa [A] using h'
    exact hn (by simp [this])
  have e2 : ∀ n : A, (r n).elim 0 (fun p => f p.2) = (s (φ n)).elim 0 (fun p => f p.2) := fun n => by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 n.2
    obtain ⟨q, hq, hq2⟩ := h1 _ _ hp
    simp [hp, hq, hq2]
  rw [e1, tsum_congr e2]
  refine ENNReal.tsum_comp_le_tsum_of_injective (f := fun n : A => φ n) (fun n m hnm => ?_) fun k => (s k).elim 0 (fun p => f p.2)
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 n.2
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 m.2
  exact Subtype.ext (h3 _ _ _ _ hp hq hnm)

theorem sum_same {r s : RawChain X} (h : SameChain r s) (f : X → ℝ≥0∞) :
    ∑' n, (r n).elim 0 (fun p => f p.2) = ∑' n, (s n).elim 0 (fun p => f p.2) :=
  le_antisymm (sum_le_of_same h f) (sum_le_of_same h.symm f)

theorem lens_same {r s : S42.LChain} (h : SameChain r s) : S42.lens r = S42.lens s := by
  unfold S42.lens S42.outer S42.trunk
  rw [sum_same h fun x : L => ENNReal.ofReal x.1, sum_same h fun x : L => ENNReal.ofReal x.2]

/-! ## Beads up to a label -/

theorem upTo_some {r : RawChain X} {u : ℝ} {n : ℕ} {p : ℝ × X} : S41.upTo u r n = some p ↔ r n = some p ∧ p.1 ≤ u := by
  unfold S41.upTo
  cases h : r n with
  | none => simp
  | some q =>
    rw [lab_some h]
    by_cases h' : q.1 ≤ u
    · simp only [h', ite_true, Option.some.injEq]
      exact ⟨fun e => ⟨e, e ▸ h'⟩, fun e => e.1⟩
    · simp only [h', ite_false, Option.some.injEq]
      exact ⟨fun e => (nomatch e), fun e => absurd (e.1 ▸ e.2) h'⟩

theorem upTo_elim (u : ℝ) (r : RawChain X) (f : X → ℝ≥0∞) (n : ℕ) :
    (S41.upTo u r n).elim 0 (fun p => f p.2) = (r n).elim 0 fun p => if p.1 ≤ u then f p.2 else 0 := by
  unfold S41.upTo
  cases h : r n with
  | none => simp
  | some q =>
    rw [lab_some h]
    by_cases h' : q.1 ≤ u <;> simp [h']

theorem upTo_map (u : ℝ) (r : RawChain X) (f : X → Y) : S41.upTo u (r.map f) = (S41.upTo u r).map f := by
  funext n
  unfold S41.upTo RawChain.map
  cases h : r n with
  | none => simp [h]
  | some q => simp only [lab, h, Option.map_some, Option.getD_some]; split_ifs <;> rfl

/-- The labels multiplied by `k`. -/
def rel (k : ℝ) (p : ℝ × X) : ℝ × X := (k * p.1, p.2)

theorem mk_rel {k : ℝ} (hk : 0 < k) (u : ℝ) (r : RawChain X) :
    Chain.mk (S41.upTo (k * u) fun n => (r n).map (rel k)) = Chain.mk (S41.upTo u r) := by
  have key : ∀ n, S41.upTo (k * u) (fun n => (r n).map (rel k)) n = (S41.upTo u r n).map (rel k) := fun n => by
    unfold S41.upTo
    cases h : r n with
    | none => simp [h]
    | some q =>
      simp only [lab, h, Option.map_some, Option.getD_some, rel, mul_le_mul_iff_right₀ hk]
      split_ifs <;> simp [rel]
  refine mk_eq.2 (same_of_index (fun n => ?_) fun n m p p' q q' hp hp' hq hq' => ?_)
  · rw [key]; cases S41.upTo u r n <;> simp [rel]
  · rw [key, hq, Option.map_some, Option.some.injEq] at hp
    rw [key, hq', Option.map_some, Option.some.injEq] at hp'
    subst hp hp'
    exact mul_lt_mul_iff_right₀ hk

end

/-! ## Measurability -/

section
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem measurable_lab (n : ℕ) : Measurable fun r : RawChain X => lab r n := by
  have e : (fun r : RawChain X => lab r n) = fun r => (r n).elim 0 Prod.fst := by
    funext r; unfold lab; cases r n <;> simp
  rw [e]
  exact (S04J0.measurable_elim 0 measurable_fst).comp (measurable_pi_apply n)

theorem measurable_upTo : Measurable fun p : ℝ × RawChain X => S41.upTo p.1 p.2 :=
  measurable_pi_iff.2 fun n => Measurable.ite (measurableSet_le ((measurable_lab n).comp measurable_snd) measurable_fst)
    ((measurable_pi_apply n).comp measurable_snd) measurable_const

theorem measurable_upTo' (u : ℝ) : Measurable (S41.upTo u : RawChain X → RawChain X) := measurable_upTo.comp measurable_prodMk_left

theorem measurable_rel (k : ℝ) : Measurable (rel k : ℝ × X → ℝ × X) := (measurable_fst.const_mul k).prodMk measurable_snd

theorem measurable_outer : Measurable S42.outer :=
  Measurable.tsum fun n => (S04J0.measurable_elim 0 (measurable_snd.fst.ennreal_ofReal)).comp (measurable_pi_apply n)
theorem measurable_trunk : Measurable S42.trunk :=
  Measurable.tsum fun n => (S04J0.measurable_elim 0 (measurable_snd.snd.ennreal_ofReal)).comp (measurable_pi_apply n)
theorem measurable_lens : Measurable S42.lens := measurable_outer.ennreal_toReal.prodMk measurable_trunk.ennreal_toReal

/-! ## The enumeration does not matter -/

theorem pointMeasure_same {r r' : ℕ → Option X} (h : Sk04.SamePoints r r') : pointMeasure r = pointMeasure r' := by
  obtain ⟨e, he⟩ := h
  refine Measure.ext fun A hA => ?_
  rw [S04J0.pointMeasure_apply _ hA, S04J0.pointMeasure_apply _ hA]
  have key : ∀ r : ℕ → Option X, ∑' n, (r n).elim 0 (A.indicator (1 : X → ℝ≥0∞)) =
      ∑' n : {n // (r n).isSome}, A.indicator (1 : X → ℝ≥0∞) ((r n).get n.2) := fun r => by
    rw [← tsum_subtype_eq_of_support_subset (s := {n | (r n).isSome})]
    · refine tsum_congr fun n => ?_
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 n.2
      simp only [hx, Option.elim_some, Option.get_some]
    · intro n hn
      by_contra hn'
      have : r n = none := by simpa using hn'
      exact hn (by simp [this])
  rw [key, key, ← e.tsum_eq]
  exact tsum_congr fun n => by rw [he]

theorem pointMeasure_upTo (u : ℝ) (r : RawChain X) : pointMeasure (S41.upTo u r) = (pointMeasure r).restrict {q | q.1 ≤ u} := by
  have m0 : MeasurableSet {q : ℝ × X | q.1 ≤ u} := measurableSet_le measurable_fst measurable_const
  refine Measure.ext fun A hA => ?_
  rw [Measure.restrict_apply hA, S04J0.pointMeasure_apply _ hA, S04J0.pointMeasure_apply _ (hA.inter m0)]
  refine tsum_congr fun n => ?_
  unfold S41.upTo
  cases h : r n with
  | none => simp
  | some q =>
    rw [lab_some h]
    by_cases h' : q.1 ≤ u
    · by_cases hq : q ∈ A <;> simp [indicator, hq, h']
    · simp [indicator, h']

theorem same_upTo [MeasurableSingletonClass X] (u : ℝ) {r r' : RawChain X} (h : Sk04.SamePoints r r') : Sk04.SamePoints (S41.upTo u r) (S41.upTo u r') :=
  S04J1.samePoints_of_pointMeasure (by rw [pointMeasure_upTo, pointMeasure_upTo, pointMeasure_same h])

/-- **Image of a Poisson sequence**, for functions which do not see the enumeration. -/
theorem poisson_image [Inhabited X] [Inhabited Y] [StandardBorelSpace Y] (μ : Measure X) [SigmaFinite μ] (ν : Measure Y) [SigmaFinite ν] {f : X → Y}
    (hf : Measurable f) (h : μ.map f = ν) {F : (ℕ → Option Y) → ℝ≥0∞} (hF : Measurable F) (hinv : ∀ r s, Sk04.SamePoints r s → F r = F s) :
    ∫⁻ r, F (fun n => (r n).map f) ∂poissonSeq μ = ∫⁻ r, F r ∂poissonSeq ν := by
  have h1 : Lev.IsPoisson (fun r : ℕ → Option X => pointMeasure fun n => (r n).map f) ν (poissonSeq μ) := by
    have h2 := POIA.isPoisson_map (S04J0.isPoisson_poissonSeq μ) hf
    rw [h] at h2
    have e : (fun r : ℕ → Option X => pointMeasure fun n => (r n).map f) = fun r => (pointMeasure r).map f :=
      funext fun r => S04C2B.pointMeasure_map r hf
    rw [e]; exact h2
  have mr : Measurable fun (r : ℕ → Option X) n => (r n).map f := measurable_pi_iff.2 fun n => (measurable_option_map hf).comp (measurable_pi_apply n)
  have h3 := (S04J1.law_of_samePoints mr.aemeasurable h1 hF hinv).2
  have h4 := congrArg (fun m : Measure ℝ≥0∞ => ∫⁻ x, x ∂m) h3
  exact (lintegral_map (f := fun x => x) measurable_id (hF.comp mr)).symm.trans (h4.trans (lintegral_map (f := fun x => x) measurable_id hF))

end

end CriticalFK.P452
