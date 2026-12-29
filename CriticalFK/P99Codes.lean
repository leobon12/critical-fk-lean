import CriticalFK.P99Weak
import CriticalFK.S04DefsLimits
import LQGMetric.Field.RandomDistComplete
import LQGMetric.Field.StandardBorelDistOn

/-! P99: continuous functions on the state space of a disk (weak distributions, two finite measures)
are measurable for the product of the evaluation sigma algebras. The space is not metrizable; every point
is the limit of points of a countable set, chosen by countably many measurable readings with integer values. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction Distributions

namespace CriticalFK.P99

/-- Countably many measurable integer readings decide the convergence of sequences. -/
def Coded (E : Type) [TopologicalSpace E] [MeasurableSpace E] : Prop :=
  ∃ (ι : Type) (_ : Countable ι) (c : ι → E → ℤ), (∀ i, Measurable (c i)) ∧
    ∀ (x : E) (y : ℕ → E), (∀ i, ∀ᶠ n in atTop, c i (y n) = c i x) → Tendsto y atTop (𝓝 x)

theorem Coded.measurable {E : Type} [TopologicalSpace E] [MeasurableSpace E] (h : Coded E)
    {f : E → ℝ} (hf : Continuous f) : Measurable f := by
  classical
  obtain ⟨ι, hι, c, hc, H⟩ := h
  cases isEmpty_or_nonempty E with
  | inl hE => exact measurable_of_empty f
  | inr hE =>
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    have hall : ∀ x y : E, f x = f y := fun x y =>
      tendsto_nhds_unique ((hf.tendsto x).comp (H x (fun _ => y) fun i => isEmptyElim i)) tendsto_const_nhds |>.symm ▸ rfl
    have : f = fun _ => f hE.some := funext fun x => hall _ _
    rw [this]; exact measurable_const
  | inr hi =>
    obtain ⟨e, he⟩ := exists_surjective_nat ι
    let d : (n : ℕ) → E → (Fin n → ℤ) := fun n x k => c (e k) x
    have hd : ∀ n, Measurable (d n) := fun n => measurable_pi_iff.2 fun k => hc _
    let r : (n : ℕ) → (Fin n → ℤ) → E := fun n v => if h : ∃ x, d n x = v then h.choose else hE.some
    have hr : ∀ n x, d n (r n (d n x)) = d n x := fun n x => by
      have h : ∃ y, d n y = d n x := ⟨x, rfl⟩
      simp only [r, dite_eq_left h]
      exact h.choose_spec
    have hm : ∀ n, Measurable fun x => f (r n (d n x)) := fun n =>
      (measurable_of_countable (fun v : Fin n → ℤ => f (r n v))).comp (hd n)
    refine measurable_of_tendsto_metrizable hm (tendsto_pi_nhds.2 fun x => (hf.tendsto x).comp (H x _ fun i => ?_))
    obtain ⟨k, rfl⟩ := he i
    filter_upwards [eventually_gt_atTop k] with n hn
    exact congrFun (hr n x) ⟨k, hn⟩

theorem Coded.prod {E F : Type} [TopologicalSpace E] [MeasurableSpace E] [TopologicalSpace F]
    [MeasurableSpace F] (h : Coded E) (h' : Coded F) : Coded (E × F) := by
  obtain ⟨ι, hι, c, hc, H⟩ := h
  obtain ⟨κ, hκ, d, hd, H'⟩ := h'
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim (fun i p => c i p.1) (fun i p => d i p.2), ?_, fun x y hy => ?_⟩
  · rintro (i | i)
    · exact (hc i).comp measurable_fst
    · exact (hd i).comp measurable_snd
  · exact (H _ _ fun i => hy (Sum.inl i)).prodMk_nhds (H' _ _ fun i => hy (Sum.inr i))

/-- Integer parts of the multiples of a real reading. -/
theorem tendsto_of_floor {a : ℝ} {b : ℕ → ℝ}
    (h : ∀ k : ℕ, ∀ᶠ n in atTop, ⌊((k : ℝ) + 1) * b n⌋ = ⌊((k : ℝ) + 1) * a⌋) : Tendsto b atTop (𝓝 a) := by
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h k)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (hN n hn.le)
  have h0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  rw [← mul_sub, abs_mul, abs_of_pos h0] at h1
  rw [Real.dist_eq]
  refine lt_of_lt_of_le ?_ hk.le
  rw [lt_div_iff₀ h0]
  linarith

theorem coded_finiteMeasure : Coded (FiniteMeasure ℂ) := by
  refine ⟨TestIndex ℂ × ℕ, inferInstance,
    fun i μ => ⌊((i.2 : ℝ) + 1) * (∫⁻ x, testFamily i.1 x ∂(μ : Measure ℂ)).toReal⌋, fun i => ?_, fun μ m H => ?_⟩
  · refine Int.measurable_floor.comp (Measurable.const_mul (Measurable.ennreal_toReal ?_) _)
    exact (Measure.measurable_lintegral ((testFamily i.1).continuous.measurable.coe_nnreal_ennreal)).comp measurable_subtype_coe
  · refine tendsto_of_testFamily fun i => ?_
    have hfin : ∀ ν : FiniteMeasure ℂ, ∫⁻ x, testFamily i x ∂(ν : Measure ℂ) ≠ ⊤ := fun ν =>
      (BoundedContinuousFunction.lintegral_lt_top_of_nnreal (ν : Measure ℂ) (testFamily i)).ne
    exact (ENNReal.tendsto_toReal_iff (fun n => hfin _) (hfin μ)).1 (tendsto_of_floor fun k => H (i, k))

/-! ## Distributions -/

open LQGMetric

variable (U : Opens ℂ)

/-- The seminorm of order `N` on tests supported in the compact set `K_n`. -/
abbrev sn (n N : ℕ) : Seminorm ℝ 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ) :=
  ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK U n) N

theorem continuous_sn (n N : ℕ) : Continuous (sn U n N) :=
  (ContDiffMapSupportedIn.withSeminorms' ℝ ℂ ℝ ⊤ (exhaustK U n)).continuous_seminorm N

/-- Distributions of order `N` with constant `C` on `K_n`, read on the dense sequence. -/
def Bdd (n : ℕ) (p : ℕ × ℕ) : Set (DistOn U) :=
  {h | ∀ j, |h (iotaK U n (denseSeqK U n j))| ≤ p.1 * sn U n p.2 (denseSeqK U n j)}

theorem bdd_all {n : ℕ} {p : ℕ × ℕ} {h : DistOn U} (H : h ∈ Bdd U n p) (ψ : 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ)) :
    |h (iotaK U n ψ)| ≤ p.1 * sn U n p.2 ψ := by
  have hc : IsClosed {ψ : 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ) | |h (iotaK U n ψ)| ≤ p.1 * sn U n p.2 ψ} :=
    isClosed_le ((map_continuous h).comp (iotaK U n).continuous).abs (continuous_const.mul (continuous_sn U n p.2))
  exact (denseRange_denseSeqK U n).induction_on ψ hc H

theorem exists_bdd (n : ℕ) (h : DistOn U) : ∃ p, h ∈ Bdd U n p := by
  let L : 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ) →L[ℝ] ℝ := (h : TestOn U →L[ℝ] ℝ).comp (iotaK U n)
  let q : Seminorm ℝ 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ) := (normSeminorm ℝ ℝ).comp L.toLinearMap
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms' ℝ ℂ ℝ ⊤ (exhaustK U n)) q (continuous_norm.comp L.continuous)
  refine ⟨(⌈(C : ℝ)⌉₊, s.sup id), fun j => ?_⟩
  set x := denseSeqK U n j
  have h2 : q x ≤ C * (s.sup (ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK U n))) x := hC x
  have h3 : (s.sup (ContDiffMapSupportedIn.supSeminorm ℝ ℂ ℝ ⊤ (exhaustK U n))) x ≤ sn U n (s.sup id) x :=
    (Finset.sup_le fun i hi => supSeminorm_mono _ (Finset.le_sup (f := id) hi)) x
  have h4 : 0 ≤ sn U n (s.sup id) x := apply_nonneg _ _
  calc |h (iotaK U n x)| = q x := rfl
    _ ≤ C * _ := h2.trans (mul_le_mul_of_nonneg_left h3 C.2)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) h4

theorem measurable_eval (φ : TestOn U) : Measurable fun h : DistOn U => h φ := measurable_distOn_apply φ

theorem measurableSet_bdd (n : ℕ) (p : ℕ × ℕ) : MeasurableSet (Bdd U n p) := by
  have e : Bdd U n p = ⋂ j, {h : DistOn U | |h (iotaK U n (denseSeqK U n j))| ≤ p.1 * sn U n p.2 (denseSeqK U n j)} := by
    ext h; simp only [Bdd, mem_ofPred_eq, mem_iInter]
  rw [e]
  exact MeasurableSet.iInter fun j => measurableSet_le (measurable_eval U _).abs measurable_const

/-- Bounded on one compact set and convergent on the dense sequence: convergent on the compact set. -/
theorem tendsto_of_bdd {n : ℕ} {p : ℕ × ℕ} {h : DistOn U} {y : ℕ → DistOn U} (H : h ∈ Bdd U n p)
    (Hy : ∀ᶠ k in atTop, y k ∈ Bdd U n p)
    (Hj : ∀ j, Tendsto (fun k => y k (iotaK U n (denseSeqK U n j))) atTop (𝓝 (h (iotaK U n (denseSeqK U n j)))))
    (ψ : 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ)) : Tendsto (fun k => y k (iotaK U n ψ)) atTop (𝓝 (h (iotaK U n ψ))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ho : IsOpen {χ : 𝓓^{⊤}_{exhaustK U n}(ℂ, ℝ) | (p.1 : ℝ) * sn U n p.2 (ψ - χ) < ε / 3} :=
    isOpen_lt (continuous_const.mul ((continuous_sn U n p.2).comp (continuous_const.sub continuous_id))) continuous_const
  obtain ⟨j, hj⟩ := (denseRange_denseSeqK U n).exists_mem_open ho ⟨ψ, by simp [hε]⟩
  have hd : ∀ g : DistOn U, g ∈ Bdd U n p → |g (iotaK U n ψ) - g (iotaK U n (denseSeqK U n j))| < ε / 3 := fun g hg => by
    rw [← map_sub, ← map_sub]
    exact (bdd_all U hg _).trans_lt hj
  filter_upwards [Hy, Metric.tendsto_nhds.1 (Hj j) (ε / 3) (by linarith)] with k h1 h2
  have a1 := abs_lt.1 (hd _ h1)
  have a2 := abs_lt.1 (hd _ H)
  rw [Real.dist_eq] at h2 ⊢
  have a3 := abs_lt.1 h2
  rw [abs_lt]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

theorem test_eq_iota (φ : TestOn U) : ∃ n ψ, iotaK U n ψ = φ := by
  obtain ⟨n, hn⟩ := exists_exhaustK_superset U φ.hasCompactSupport.isCompact φ.tsupport_subset
  exact ⟨n, mkT U φ hn, by ext; rfl⟩

theorem tendsto_dist_iff {T : Type} {l : Filter T} {y : T → DistOn U} {h : DistOn U} :
    @Tendsto _ _ y l (@nhds _ (weakStarTop U) h) ↔ ∀ φ, Tendsto (fun t => y t φ) l (𝓝 (h φ)) := by
  let := weakStarTop U
  have hi : IsInducing (fun (h : DistOn U) (φ : TestOn U) => h φ) := ⟨rfl⟩
  rw [hi.tendsto_nhds_iff, tendsto_pi_nhds]
  rfl

theorem coded_dist : @Coded (DistOn U) (weakStarTop U) _ := by
  classical
  let := weakStarTop U
  have hex : ∀ n h, ∃ k : ℕ, h ∈ Bdd U n (Nat.unpair k) := fun n h => by
    obtain ⟨p, hp⟩ := exists_bdd U n h
    exact ⟨Nat.pair p.1 p.2, by rwa [Nat.unpair_pair]⟩
  let c : ℕ ⊕ ((ℕ × ℕ) × ℕ) → DistOn U → ℤ := Sum.elim (fun n h => (Nat.find (hex n h) : ℤ))
    (fun i h => ⌊((i.2 : ℝ) + 1) * h (iotaK U i.1.1 (denseSeqK U i.1.1 i.1.2))⌋)
  refine ⟨ℕ ⊕ ((ℕ × ℕ) × ℕ), inferInstance, c, ?_, fun h y H => ?_⟩
  · rintro (n | i)
    · exact (measurable_of_countable (fun k : ℕ => (k : ℤ))).comp
        (measurable_find (hex n) fun k => measurableSet_bdd U n _)
    · exact Int.measurable_floor.comp ((measurable_eval U _).const_mul _)
  · refine (tendsto_dist_iff U).2 fun φ => ?_
    obtain ⟨n, ψ, rfl⟩ := test_eq_iota U φ
    refine tendsto_of_bdd U (Nat.find_spec (hex n h)) ?_
      (fun j => tendsto_of_floor fun k => H (Sum.inr ((n, j), k))) ψ
    filter_upwards [H (Sum.inl n)] with k hk
    have hk' : Nat.find (hex n (y k)) = Nat.find (hex n h) := Int.ofNat_inj.1 hk
    exact hk' ▸ Nat.find_spec (hex n (y k))

/-- **Continuous functions of the state are measurable.** -/
theorem measurable_state {f : S04.DiskState → ℝ} (hf : Continuous f) : Measurable f :=
  ((coded_dist IGBlueprint.quantumStrip).prod (coded_finiteMeasure.prod coded_finiteMeasure)).measurable hf

end CriticalFK.P99
