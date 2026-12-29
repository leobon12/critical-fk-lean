import CriticalFK.P485Tree
import CriticalFK.P157Large

/-! P485: power sums of the lengths over all addresses with negative pieces only (p. 66). -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P485
open S48 S07

variable {Ω : Type} [MeasurableSpace Ω] (T : TreeSpace Ω) {ω : Ω} {p : ℝ}

/-- The length of the cell at an address. -/
def len : List ℕ → Ω → ℝ
  | [], _ => 1
  | n :: a, ω => jumpSize (T.path ω) n * len a (T.shift n ω)

/-- The contribution of one negative jump. -/
def wt (p : ℝ) (n : ℕ) (v : CornerPath) : ℝ≥0∞ := if negativeJump v n then ENNReal.ofReal (jumpSize v n ^ p) else 0

lemma measurable_wt (p : ℝ) (n : ℕ) : Measurable (wt p n) :=
  Measurable.ite (P156.measurableSet_negative n) ((P156.measurable_jumpSize n).pow_const p).ennreal_ofReal measurable_const

lemma sum_wt (p : ℝ) : ∑' n, ∫⁻ v, wt p n v ∂uniformSplitLaw 1 = negativeMean p := by
  rw [← lintegral_tsum fun n => (measurable_wt p n).aemeasurable]
  refine lintegral_congr fun v => tsum_congr fun n => ?_
  simp only [wt, Bool.false_eq_true, ite_false]
  rfl

/-- A function of the sample at an address, weighted with the powers of the lengths. -/
def Ph (p : ℝ) (g : Ω → ℝ≥0∞) : List ℕ → Ω → ℝ≥0∞
  | [], ω => g ω
  | n :: a, ω => wt p n (T.path ω) * Ph p g a (T.shift n ω)

variable {T}

lemma measurable_sh (hT : IsDiskTree T) (a : List ℕ) : Measurable (sh T a) := by
  induction a with
  | nil => exact measurable_id
  | cons n a ih => exact ih.comp (hT.2.2.2.1 n)

lemma measurable_per (hT : IsDiskTree T) (n : ℕ) : Measurable fun ω => jumpSize (T.path ω) n :=
  (P156.measurable_jumpSize n).comp hT.2.2.1

lemma measurable_len (hT : IsDiskTree T) (a : List ℕ) : Measurable (len T a) := by
  induction a with
  | nil => exact measurable_const
  | cons n a ih => exact (measurable_per hT n).mul (ih.comp (hT.2.2.2.1 n))

lemma measurable_Ph (hT : IsDiskTree T) {g : Ω → ℝ≥0∞} (mg : Measurable g) (a : List ℕ) : Measurable (Ph T p g a) := by
  induction a with
  | nil => exact mg
  | cons n a ih => exact ((measurable_wt p n).comp hT.2.2.1).mul (ih.comp (hT.2.2.2.1 n))

/-- An almost sure property holds at all addresses. -/
lemma ae_sh (hT : IsDiskTree T) {P : Ω → Prop} (h : ∀ᵐ ω ∂T.law, P ω) : ∀ᵐ ω ∂T.law, ∀ a, P (sh T a ω) := by
  refine ae_all_iff.2 fun a => ?_
  have e : T.law.map (sh T a) = T.law := by
    induction a with
    | nil => exact Measure.map_id
    | cons n a ih =>
      change T.law.map (sh T a ∘ T.shift n) = _
      rw [← Measure.map_map (measurable_sh hT a) (hT.2.2.2.1 n), shift_law hT n, ih]
  exact ae_of_ae_map (measurable_sh hT a).aemeasurable (by rwa [e])

lemma split_prob (hT : IsDiskTree T) : IsProbabilityMeasure (uniformSplitLaw 1) := by
  obtain ⟨h1, -, h3, h4, -, -, h7, -⟩ := hT
  have hm : Measurable fun ω => (T.path ω, fun n => T.shift n ω) := h3.prodMk (Measurable.of_eval h4)
  have hs : IsProbabilityMeasure ((uniformSplitLaw 1).prod (Measure.infinitePi fun _ : ℕ => T.law)) := by
    rw [← h7]; exact (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).2 h1
  refine ⟨?_⟩
  have h := hs.measure_univ
  rw [← univ_prod_univ, Measure.prod_prod, measure_univ (μ := Measure.infinitePi fun _ : ℕ => T.law), mul_one] at h
  exact h

lemma lint_Ph (hT : IsDiskTree T) {g : Ω → ℝ≥0∞} (mg : Measurable g) (n : ℕ) (a : List ℕ) :
    ∫⁻ ω, Ph T p g (n :: a) ω ∂T.law = (∫⁻ v, wt p n v ∂uniformSplitLaw 1) * ∫⁻ ω, Ph T p g a ω ∂T.law := by
  have hp := split_prob hT
  have h1 : IsProbabilityMeasure T.law := hT.1
  have mP := measurable_Ph (p := p) hT mg a
  have hm : Measurable fun ω => (T.path ω, fun n => T.shift n ω) := hT.2.2.1.prodMk (Measurable.of_eval hT.2.2.2.1)
  have m1 : Measurable fun u : ℕ → Ω => Ph T p g a (u n) := mP.comp (measurable_pi_apply n)
  have mF : Measurable fun z : CornerPath × (ℕ → Ω) => wt p n z.1 * Ph T p g a (z.2 n) :=
    ((measurable_wt p n).comp measurable_fst).mul (m1.comp measurable_snd)
  have e1 : ∫⁻ ω, Ph T p g (n :: a) ω ∂T.law =
      ∫⁻ z, wt p n z.1 * Ph T p g a (z.2 n) ∂T.law.map (fun ω => (T.path ω, fun n => T.shift n ω)) :=
    (lintegral_map mF hm).symm
  rw [e1, hT.2.2.2.2.2.2.1, lintegral_prod_mul (measurable_wt p n).aemeasurable m1.aemeasurable]
  congr 1
  have e2 := lintegral_map (μ := Measure.infinitePi fun _ : ℕ => T.law) mP (measurable_pi_apply n)
  rw [Measure.infinitePi_map_eval] at e2
  exact e2.symm

/-- One generation costs the factor `negativeMean p`. -/
lemma gen_Ph (hT : IsDiskTree T) {g : Ω → ℝ≥0∞} (mg : Measurable g) (d : ℕ) :
    ∑' a : {a : List ℕ // a.length = d}, ∫⁻ ω, Ph T p g a.1 ω ∂T.law ≤ negativeMean p ^ d * ∫⁻ ω, g ω ∂T.law := by
  induction d with
  | zero =>
    rw [tsum_eq_single (⟨[], rfl⟩ : {a : List ℕ // a.length = 0}) fun b hb =>
      absurd (Subtype.ext (List.length_eq_zero_iff.1 b.2)) hb, pow_zero, one_mul]
    exact le_rfl
  | succ d ih =>
    let f : {a : List ℕ // a.length = d + 1} → ℕ × {a : List ℕ // a.length = d} := fun a =>
      match a with
      | ⟨n :: b, h⟩ => (n, ⟨b, Nat.succ_injective h⟩)
    have hinj : Function.Injective f := by
      rintro ⟨_ | ⟨n, a⟩, ha⟩ ⟨_ | ⟨m, b⟩, hb⟩ h
      · rfl
      · simp at ha
      · simp at hb
      · obtain ⟨h1, h2⟩ := Prod.mk.inj h
        have h3 : a = b := congrArg Subtype.val h2
        subst h1; subst h3; rfl
    let G : ℕ × {a : List ℕ // a.length = d} → ℝ≥0∞ := fun q =>
      (∫⁻ v, wt p q.1 v ∂uniformSplitLaw 1) * ∫⁻ ω, Ph T p g q.2.1 ω ∂T.law
    calc ∑' a : {a : List ℕ // a.length = d + 1}, ∫⁻ ω, Ph T p g a.1 ω ∂T.law
        = ∑' a, G (f a) := by
          refine tsum_congr fun a => ?_
          obtain ⟨_ | ⟨n, a⟩, ha⟩ := a
          · simp at ha
          · exact lint_Ph hT mg n a
      _ ≤ ∑' q, G q := ENNReal.tsum_comp_le_tsum_of_injective hinj G
      _ = ∑' n, ∑' a : {a : List ℕ // a.length = d}, (∫⁻ v, wt p n v ∂uniformSplitLaw 1) * ∫⁻ ω, Ph T p g a.1 ω ∂T.law :=
          ENNReal.tsum_prod (f := fun n (a : {a : List ℕ // a.length = d}) =>
            (∫⁻ v, wt p n v ∂uniformSplitLaw 1) * ∫⁻ ω, Ph T p g a.1 ω ∂T.law)
      _ = negativeMean p * ∑' a : {a : List ℕ // a.length = d}, ∫⁻ ω, Ph T p g a.1 ω ∂T.law := by
          simp_rw [ENNReal.tsum_mul_left]
          rw [ENNReal.tsum_mul_right, sum_wt]
      _ ≤ negativeMean p * (negativeMean p ^ d * ∫⁻ ω, g ω ∂T.law) := by gcongr
      _ = negativeMean p ^ (d + 1) * ∫⁻ ω, g ω ∂T.law := by rw [pow_succ', mul_assoc]

/-- **Almost surely the weighted sum over all addresses is finite.** -/
theorem finite_Ph (hT : IsDiskTree T) {g : Ω → ℝ≥0∞} (mg : Measurable g) (hg : ∫⁻ ω, g ω ∂T.law ≠ ⊤)
    (hn : negativeMean p < 1) : ∀ᵐ ω ∂T.law, ∀ c : ℝ≥0∞, c ≠ 0 → {a | c ≤ Ph T p g a ω}.Finite := by
  have hs : ∑' a : List ℕ, ∫⁻ ω, Ph T p g a ω ∂T.law ≠ ⊤ := by
    have e : ∑' a : List ℕ, ∫⁻ ω, Ph T p g a ω ∂T.law =
        ∑' d, ∑' a : {a : List ℕ // a.length = d}, ∫⁻ ω, Ph T p g a.1 ω ∂T.law := by
      rw [← (Equiv.sigmaFiberEquiv (List.length : List ℕ → ℕ)).tsum_eq, ENNReal.tsum_sigma']
      rfl
    rw [e]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun d => gen_Ph hT mg d)
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hn).ne') hg
  rw [← lintegral_tsum fun a => (measurable_Ph hT mg a).aemeasurable] at hs
  have := ae_lt_top (Measurable.tsum fun a => measurable_Ph (p := p) hT mg a) hs
  filter_upwards [this] with ω hω c hc
  exact ENNReal.finite_const_le_of_tsum_ne_top hω.ne hc

/-! ### The jumps of the path are the pieces -/

lemma piece_jump (h : StepGeometry (T.step ω)) {n : ℕ} {c : S05.PinchDisk S05.D} (hc : T.piece ω n = some c) :
    c.perimeter = jumpSize (T.path ω) n ∧ (c.positive = false → negativeJump (T.path ω) n) := by
  have hM := step_matched h
  change (match jumpEnumeration (T.path ω) n with
    | none => none
    | some j => jumpComponent (T.branch ω) j.1 j.2) = some c at hc
  cases hj : jumpEnumeration (T.path ω) n with
  | none => rw [hj] at hc; exact absurd hc (by simp)
  | some j =>
    rw [hj] at hc
    change jumpComponent (T.branch ω) j.1 j.2 = some c at hc
    unfold jumpComponent at hc
    split_ifs at hc with hx
    obtain ⟨c', h1, h2, h3⟩ := Nat.find_spec hx
    rw [h1] at hc
    obtain rfl := Option.some.inj hc
    obtain ⟨a, ha, h4, h5, h6⟩ := hM.1 _ _ h1
    have e : a = j.2 := by
      rw [h3] at ha
      cases a <;> cases hj2 : j.2 <;> rw [hj2] at ha <;> first | rfl | exact absurd ha (by simp [S07.toBool])
    subst e
    rw [h2] at h4 h5 h6
    refine ⟨?_, fun hp => ⟨j, rfl.trans hj, ?_⟩⟩
    · rw [h5]; unfold jumpSize; rw [hj]; rfl
    · refine lt_of_le_of_ne (not_lt.1 fun h7 => ?_) h4.2.2
      rw [h6.2 h7] at hp; exact absurd hp (by simp)

lemma per_pos (h : StepGeometry (T.step ω)) {n : ℕ} (hn : (T.piece ω n).isSome) : 0 < jumpSize (T.path ω) n := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
  rw [← (piece_jump h hc).1]; exact piece_perimeter_pos h hc

lemma len_pos (h : Fine T ω) {a : List ℕ} (ha : Pr T a ω) : 0 < len T a ω := by
  induction a generalizing ω with
  | nil => exact one_pos
  | cons n a ih => exact mul_pos (per_pos (h []) ha.1) (ih (h.shift n) ha.2)

lemma Ph_eq (h : Fine T ω) {a : List ℕ} (ha : Ng T a ω) (g : Ω → ℝ≥0∞) :
    Ph T p g a ω = ENNReal.ofReal (len T a ω ^ p) * g (sh T a ω) := by
  induction a generalizing ω with
  | nil => simp [Ph, len, sh]
  | cons n a ih =>
    obtain ⟨⟨c, hc, hp⟩, h2⟩ := ha
    have h' : StepGeometry (T.step ω) := h []
    have h0 : 0 < jumpSize (T.path ω) n := per_pos h' (by rw [hc]; rfl)
    change wt p n (T.path ω) * Ph T p g a (T.shift n ω) = ENNReal.ofReal ((jumpSize (T.path ω) n * len T a (T.shift n ω)) ^ p) * _
    rw [ih (h.shift n) h2, wt, ite_eq_left ((piece_jump h' hc).2 hp),
      Real.mul_rpow h0.le (len_pos (h.shift n) h2.pr).le, ENNReal.ofReal_mul (Real.rpow_nonneg h0.le _), mul_assoc]
    rfl

end CriticalFK.P485
