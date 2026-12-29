import CriticalFK.S41DefsLaws
import MoT.S04J1
import MoT.S04C2BA
import MoT.S04C2EC
import MoT.Sk04JoinC
import MoT.POIA
import MoT.S08LA
import MoT.SRO3B

/-! P430, part B: a Poisson chain with labels of intensity `du ⊗ ν`, cut at a label. `keep S r`: the entries of `r` with label in `S`.
The parts before and after a label are independent, and the second part is a chain of the same law (`cut_law`). -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace CriticalFK.P430
open MoT MoT.Sk04

/-- The entries with label in `S`. -/
def keep (S : Set ℝ) (r : RawChain HField) : RawChain HField := fun n => if lab r n ∈ S then r n else none

section Keep
variable {S T : Set ℝ} {r s : RawChain HField} {n : ℕ} {p : ℝ × HField}

theorem lab_some (h : r n = some p) : lab r n = p.1 := by simp [lab, h]

theorem keep_none (h : r n = none) : keep S r n = none := by simp [keep, h]

theorem keep_some (h : r n = some p) : keep S r n = if p.1 ∈ S then some p else none := by simp [keep, lab_some h, h]

theorem keep_keep : keep S (keep T r) = keep (S ∩ T) r := by
  funext n
  rcases h : r n with _ | p
  · rw [keep_none (keep_none h), keep_none h]
  · rw [keep_some h]
    by_cases hT : p.1 ∈ T
    · rw [keep_some (p := p) (by rw [keep_some h, ite_eq_left hT])]
      simp [hT]
    · rw [keep_none (by rw [keep_some h, ite_eq_right hT])]
      simp [hT]

theorem upTo_eq (u : ℝ) (r : RawChain HField) : S41.upTo u r = keep (Iic u) r := rfl
theorem before_eq (r : RawChain HField) (n : ℕ) : S41.beforeBead r n = keep (Iio (lab r n)) r := rfl
theorem after_eq (r : RawChain HField) (n : ℕ) : S41.afterBead r n = keep (Ioi (lab r n)) r := rfl

theorem keep_bind (S : Set ℝ) (r : RawChain HField) :
    keep S r = fun n => (r n).bind fun x => if x ∈ {q : ℝ × HField | q.1 ∈ S} then some x else none := by
  funext n
  rcases h : r n with _ | p
  · rw [keep_none h]; rfl
  · rw [keep_some h]; rfl

theorem keep_measurable {Ω : Type} [MeasurableSpace Ω] {A : Set (Ω × ℝ)} (hA : MeasurableSet A) {r : Ω → RawChain HField}
    (hr : Measurable r) : Measurable fun ω => keep {x | (ω, x) ∈ A} (r ω) := by
  refine measurable_pi_iff.2 fun n => Measurable.ite ?_ ((measurable_pi_apply n).comp hr) measurable_const
  exact (measurable_id.prodMk ((S04C2E.measurable_lab n).comp hr)) hA

theorem pointMeasure_same {X : Type} [MeasurableSpace X] {r s : ℕ → Option X} (h : SamePoints r s) : pointMeasure r = pointMeasure s := by
  have key : ∀ (t : ℕ → Option X) (g : X → ℝ≥0∞), ∑' n, (t n).elim 0 g = ∑' n : {n // (t n).isSome}, g ((t n).get n.2) := fun t g => by
    refine (tsum_subtype_eq_of_support_subset (s := {n | (t n).isSome}) fun n hn => ?_).symm.trans (tsum_congr fun n => ?_)
    · by_contra h0
      have h1 : t n = none := by simpa using h0
      exact hn (by simp [h1])
    · obtain ⟨n, hn⟩ := n
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hn
      simp [hx]
  obtain ⟨e, he⟩ := h
  ext A hA
  rw [S04J0.pointMeasure_apply _ hA, S04J0.pointMeasure_apply _ hA, key, key, ← e.tsum_eq]
  exact tsum_congr fun n => by rw [he]

theorem hstd : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin

theorem plain_keep_same (hS : MeasurableSet S) (h : SamePoints r s) : plainBeads 2 (keep S r) = plainBeads 2 (keep S s) := by
  have := hstd
  have hA : MeasurableSet {q : ℝ × HField | q.1 ∈ S} := measurable_fst hS
  refine plainBeads_inv 2 _ _ (S04J1.samePoints_of_pointMeasure ?_)
  rw [keep_bind, keep_bind, S04C2B.pointMeasure_filter _ hA, S04C2B.pointMeasure_filter _ hA, pointMeasure_same h]

/-- The same chain at other places of the list, the labels moved by a constant. -/
theorem plain_of_inj {f : ℕ → ℕ} (hf : Function.Injective f) (c : ℝ) (h1 : ∀ n, s (f n) = (r n).map fun p => (p.1 + c, p.2))
    (h2 : ∀ m, m ∉ range f → s m = none) : plainBeads 2 r = plainBeads 2 s := by
  have hs : ∀ n, (r n).isSome → (s (f n)).isSome := fun n hn => by rw [h1]; simpa using hn
  let g : {n // (r n).isSome} → {n // (s n).isSome} := fun n => ⟨f n, hs n n.2⟩
  have hg : Function.Bijective g := by
    refine ⟨fun a b h => Subtype.ext (hf (congrArg Subtype.val h)), fun ⟨m, hm⟩ => ?_⟩
    by_cases hr : m ∈ range f
    · obtain ⟨n, rfl⟩ := hr
      exact ⟨⟨n, by rw [h1] at hm; simpa using hm⟩, rfl⟩
    · rw [h2 m hr] at hm; simp at hm
  have hget : ∀ n : {n // (r n).isSome}, (s (g n)).get (g n).2 = (((r n).get n.2).1 + c, ((r n).get n.2).2) := fun n => by
    refine Option.some.inj ?_
    rw [Option.some_get]
    show s (f n) = _
    rw [h1]
    obtain ⟨n, hn⟩ := n
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hn
    simp [hx]
  refine Quotient.sound (sameChain_map _ ⟨Equiv.ofBijective g hg, fun n => ?_, fun n m => ?_⟩)
  · exact (congrArg Prod.snd (hget n)).symm
  · show _ ↔ ((s (g n)).get (g n).2).1 < ((s (g m)).get (g m).2).1
    rw [hget, hget]; simp

end Keep

/-! ## The Poisson chain -/

section Poisson
variable (ν : Measure HField) [SigmaFinite ν]

abbrev inten : Measure (ℝ × HField) := (volume.restrict (Ioi (0 : ℝ))).prod ν

theorem measurable_putAfter (T : ℝ) : Measurable fun q : RawChain HField × RawChain HField => putAfter T q.1 q.2 := by
  have e : ∀ q : RawChain HField × RawChain HField, putAfter T q.1 q.2 =
      fun n => if n % 2 = 0 then keep (Iic T) q.1 (n / 2) else (q.2 (n / 2)).map fun p => (p.1 + T, p.2) := fun q => by
    funext n
    unfold putAfter
    split_ifs
    · rw [keep_bind]; rfl
    · rfl
  simp only [e]
  refine measurable_pi_iff.2 fun n => ?_
  split_ifs
  · exact measurable_pi_iff.1 (keep_measurable (Ω := RawChain HField × RawChain HField) (A := {x | x.2 ≤ T})
      (measurableSet_le measurable_snd measurable_const) measurable_fst) (n / 2)
  · exact (measurable_option_map (S04C2B.measurable_move T)).comp ((measurable_pi_apply _).comp measurable_snd)

/-- One chain up to `T`, then another one: the same Poisson process. -/
theorem poisson_putAfter {T : ℝ} (hT : 0 ≤ T) : Lev.IsPoisson (fun q : RawChain HField × RawChain HField => pointMeasure (putAfter T q.1 q.2))
    (inten ν) ((poissonSeq (inten ν)).prod (poissonSeq (inten ν))) := by
  have hm := S04C2B.measurable_pointMeasure (X := ℝ × HField)
  have hP := S04J0.isPoisson_poissonSeq (inten ν)
  have hgt := S04C2B.measurableSet_gt' (X := HField) T
  have hle := S04C2B.measurableSet_le' (X := HField) T
  have hmv (u : ℝ) := S04C2B.measurable_move (X := HField) u
  have e1 : (inten ν).restrict {p | T < p.1} = (volume.restrict (Ioi T)).prod ν := by
    refine (S04C2B.restrict_intensity _ (B := Ioi T) measurableSet_Ioi).trans ?_
    rw [inter_eq_right.2 (Ioi_subset_Ioi hT)]
  simp only [S04C2B.pointMeasure_putAfter, S04C2B.pointMeasure_upTo]
  have m1 : Measurable fun q : RawChain HField × RawChain HField => (pointMeasure q.1).restrict {p | p.1 ≤ T} :=
    (POIA.measurable_restr hle).comp (hm.comp measurable_fst)
  have m2 : Measurable fun q : RawChain HField × RawChain HField => (pointMeasure q.2).map fun p => (p.1 + T, p.2) :=
    (Measure.measurable_map _ (hmv T)).comp (hm.comp measurable_snd)
  have p1 : Lev.IsPoisson (fun q : RawChain HField × RawChain HField => pointMeasure q.1) (inten ν)
      ((poissonSeq (inten ν)).prod (poissonSeq (inten ν))) :=
    POIA.isPoisson_of_identDistrib hP ⟨hm.aemeasurable, (hm.comp measurable_fst).aemeasurable, by
      have h := Measure.map_map (μ := (poissonSeq (inten ν)).prod (poissonSeq (inten ν))) hm measurable_fst
      rw [Measure.map_fst_prod, measure_univ, one_smul] at h
      exact h⟩
  have p2 : Lev.IsPoisson (fun q : RawChain HField × RawChain HField => pointMeasure q.2) (inten ν)
      ((poissonSeq (inten ν)).prod (poissonSeq (inten ν))) :=
    POIA.isPoisson_of_identDistrib hP ⟨hm.aemeasurable, (hm.comp measurable_snd).aemeasurable, by
      have h := Measure.map_map (μ := (poissonSeq (inten ν)).prod (poissonSeq (inten ν))) hm measurable_snd
      rw [Measure.map_snd_prod, measure_univ, one_smul] at h
      exact h⟩
  have hi : IndepFun (fun q : RawChain HField × RawChain HField => (pointMeasure q.1).restrict {p | p.1 ≤ T})
      (fun q => (pointMeasure q.2).map fun p => (p.1 + T, p.2)) ((poissonSeq (inten ν)).prod (poissonSeq (inten ν))) :=
    indepFun_prod ((POIA.measurable_restr hle).comp hm) ((Measure.measurable_map _ (hmv T)).comp hm)
  have h2 := POIA.isPoisson_map p2 (hmv T)
  have e2 : (inten ν).map (fun p => (p.1 + T, p.2)) = (inten ν).restrict {p | T < p.1} := by
    rw [e1]; unfold inten; rw [S04C2B.map_move_intensity, zero_add]
  rw [e2] at h2
  have h := POIA.isPoisson_add (POIA.isPoisson_restrict p1 hle) h2 m1.aemeasurable m2.aemeasurable hi
  have e3 : (inten ν).restrict {p | p.1 ≤ T} + (inten ν).restrict {p | T < p.1} = inten ν := by
    have : {p : ℝ × HField | T < p.1} = {p | p.1 ≤ T}ᶜ := by ext p; simp
    rw [this, Measure.restrict_add_restrict_compl hle]
  rwa [e3] at h

theorem ae_label (t : ℝ) : ∀ᵐ r ∂poissonSeq (inten ν), ∀ n p, r n = some p → 0 < p.1 ∧ p.1 ≠ t := by
  have h : ∀ᵐ x ∂volume.restrict (Ioi (0 : ℝ)), 0 < x ∧ x ≠ t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, Measure.ae_ne (volume.restrict (Ioi (0 : ℝ))) t] with x h1 h2 using ⟨h1, h2⟩
  have h' : ∀ᵐ p ∂inten ν, 0 < p.1 ∧ p.1 ≠ t :=
    (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioi (0 : ℝ))) (ν := ν)).ae h
  exact S08L.ae_poissonSeq h'

theorem keep_before {t : ℝ} {r s : RawChain HField} (hr : ∀ n p, r n = some p → 0 < p.1 ∧ p.1 ≠ t)
    (hs : ∀ n p, s n = some p → 0 < p.1 ∧ p.1 ≠ t) : plainBeads 2 (S41.upTo t r) = plainBeads 2 (keep (Iio t) (putAfter t r s)) := by
  refine plain_of_inj (f := fun n => 2 * n) (fun a b h => by simpa using h) 0 (fun n => ?_) fun m hm => ?_
  · have e : putAfter t r s (2 * n) = Sk04.upTo t r n := by simp [putAfter]
    rcases h : r n with _ | p
    · rw [upTo_eq, keep_none h, keep_none (by rw [e]; simp [Sk04.upTo, h])]; rfl
    · rw [upTo_eq, keep_some h]
      by_cases hp : p.1 ≤ t
      · rw [keep_some (p := p) (by rw [e]; simp [Sk04.upTo, h, hp]), ite_eq_left (show p.1 ∈ Iio t from lt_of_le_of_ne hp (hr n p h).2),
          ite_eq_left (show p.1 ∈ Iic t from hp)]
        simp
      · rw [keep_none (by rw [e]; simp [Sk04.upTo, h, hp]), ite_eq_right (show p.1 ∉ Iic t from hp)]; rfl
  · have h1 : m % 2 ≠ 0 := fun h => hm ⟨m / 2, by show 2 * (m / 2) = m; omega⟩
    have e : putAfter t r s m = (s (m / 2)).map fun p => (p.1 + t, p.2) := by simp only [putAfter, ite_eq_right h1]
    rcases h : s (m / 2) with _ | p
    · exact keep_none (by rw [e, h]; rfl)
    · rw [keep_some (p := (p.1 + t, p.2)) (by rw [e, h]; rfl)]
      exact ite_eq_right fun h2 => by have h3 : p.1 + t < t := h2; linarith [(hs _ p h).1]

theorem keep_after {t u : ℝ} {r s : RawChain HField} (hs : ∀ n p, s n = some p → 0 < p.1 ∧ p.1 ≠ t) :
    plainBeads 2 (S41.upTo (u - t) s) = plainBeads 2 (keep (Ioc t u) (putAfter t r s)) := by
  refine plain_of_inj (f := fun n => 2 * n + 1) (fun a b h => by simpa using h) t (fun n => ?_) fun m hm => ?_
  · have h1 : (2 * n + 1) % 2 ≠ 0 := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    have e : putAfter t r s (2 * n + 1) = (s n).map fun p => (p.1 + t, p.2) := by simp only [putAfter, ite_eq_right h1, h2]
    rcases h : s n with _ | p
    · rw [upTo_eq, keep_none h, keep_none (by rw [e, h]; rfl)]; rfl
    · rw [upTo_eq, keep_some h, keep_some (p := (p.1 + t, p.2)) (by rw [e, h]; rfl)]
      have h3 : p.1 + t ∈ Ioc t u ↔ p.1 ∈ Iic (u - t) := by
        simp only [mem_Ioc, mem_Iic]
        exact ⟨fun h4 => by linarith [h4.2], fun h4 => ⟨by linarith [(hs n p h).1], by linarith⟩⟩
      by_cases h4 : p.1 ∈ Iic (u - t)
      · rw [ite_eq_left h4, ite_eq_left (h3.2 h4)]; rfl
      · rw [ite_eq_right h4, ite_eq_right fun h5 => h4 (h3.1 h5)]; rfl
  · have h1 : m % 2 = 0 := by
      by_contra h
      exact hm ⟨m / 2, by show 2 * (m / 2) + 1 = m; omega⟩
    have e : putAfter t r s m = Sk04.upTo t r (m / 2) := by simp only [putAfter, ite_eq_left h1]
    rcases h : r (m / 2) with _ | p
    · exact keep_none (by rw [e]; simp [Sk04.upTo, h])
    · by_cases hp : p.1 ≤ t
      · rw [keep_some (p := p) (by rw [e]; simp [Sk04.upTo, h, hp])]
        exact ite_eq_right fun h2 => absurd h2.1 (not_lt.2 hp)
      · exact keep_none (by rw [e]; simp [Sk04.upTo, h, hp])

/-- **The parts before and after the label `t`** are independent chains up to `t` and up to `u - t`. -/
theorem cut_law {t u : ℝ} (ht : 0 ≤ t) {F : Chain (Bead 2) × Chain (Bead 2) → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ r, F (plainBeads 2 (keep (Iio t) r), plainBeads 2 (keep (Ioc t u) r)) ∂poissonSeq (inten ν) =
      ∫⁻ r, ∫⁻ s, F (plainBeads 2 (S41.upTo t r), plainBeads 2 (S41.upTo (u - t) s)) ∂poissonSeq (inten ν) ∂poissonSeq (inten ν) := by
  have := hstd
  have mk : ∀ S : Set ℝ, MeasurableSet S → Measurable fun r : RawChain HField => plainBeads 2 (keep S r) := fun S hS =>
    (measurable_plainBeads 2).comp (keep_measurable (A := {x | x.2 ∈ S}) (measurable_snd hS) measurable_id)
  let Q : RawChain HField → ℝ≥0∞ := fun r => F (plainBeads 2 (keep (Iio t) r), plainBeads 2 (keep (Ioc t u) r))
  have hQ : Measurable Q := hF.comp ((mk _ measurableSet_Iio).prodMk (mk _ measurableSet_Ioc))
  have h := S04J1.law_of_samePoints (measurable_putAfter t).aemeasurable (poisson_putAfter ν ht) hQ fun r s hrs => by
    show F _ = F _
    rw [plain_keep_same measurableSet_Iio hrs, plain_keep_same measurableSet_Ioc hrs]
  have h1 : ∫⁻ r, Q r ∂poissonSeq (inten ν) =
      ∫⁻ q, Q (putAfter t q.1 q.2) ∂(poissonSeq (inten ν)).prod (poissonSeq (inten ν)) := by
    have h2 := congrArg (fun m : Measure ℝ≥0∞ => ∫⁻ x, x ∂m) h.2
    rw [lintegral_map (f := fun x : ℝ≥0∞ => x) measurable_id hQ,
      lintegral_map (f := fun x : ℝ≥0∞ => x) (g := fun q : RawChain HField × RawChain HField => Q (putAfter t q.1 q.2)) measurable_id
        (hQ.comp (measurable_putAfter t))] at h2
    exact h2.symm
  refine h1.trans ((lintegral_prod _ (hQ.comp (measurable_putAfter t)).aemeasurable).trans ?_)
  refine lintegral_congr_ae ?_
  filter_upwards [ae_label ν t] with r hr
  refine lintegral_congr_ae ?_
  filter_upwards [ae_label ν t] with s hs
  show F _ = F _
  rw [keep_before hr hs, keep_after (r := r) hs]

end Poisson

end CriticalFK.P430
