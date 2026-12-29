import CriticalFK.P1395Depth
import CriticalFK.P575Plan

/-! P1395: both source depths of the first interfering run are infinite in every joint limit
(p. 184). The finite inequality `source_ge` holds for every sample, so it passes to the limit by
open sets; the scalar dichotomy makes the seed distance and all earlier consumption distances
infinite. The named statements in the text of `Gap7` are not used. -/
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1395

/-- An open set without mass before the limit has no mass in the limit. -/
theorem open_zero {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [HasOuterApproxClosed X] {μ : ℕ → Measure X} {ν : Measure X} (h : S03.WeakLimit μ ν)
    {U : Set X} (hU : IsOpen U) (h0 : ∀ n, μ n U = 0) : ν U = 0 := by
  have := h.2.1
  have hC : IsClosed Uᶜ := hU.isClosed_compl
  let f := hC.apprSeq
  have hone : ∀ m, ∀ x ∉ U, f m x = 1 := fun m x hx =>
    HasOuterApproxClosed.apprSeq_apply_eq_one hC m hx
  have hle : ∀ m x, (f m x : ℝ) ≤ 1 := fun m x => by
    exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hC m x
  let g : ℕ → BoundedContinuousFunction X ℝ := fun m =>
    BoundedContinuousFunction.ofNormedAddCommGroup (fun x => 1 - (f m x : ℝ))
      (continuous_const.sub (NNReal.continuous_coe.comp (f m).continuous)) 1 fun x => by
        have h1 := hle m x
        have h2 := (f m x).2
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
  have hgν : ∀ m, ∀ᵐ x ∂ν, (f m x : ℝ) = 1 := by
    intro m
    have h1 : ∀ n, ∫ x, g m x ∂μ n = 0 := fun n => by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 (h0 n)] with x hx
      simp [g, hone m x hx]
    have h2 : ∫ x, g m x ∂ν = 0 := by
      refine tendsto_nhds_unique (h.2.2 (g m)) ?_
      simp only [h1, tendsto_const_nhds]
    have hnn : 0 ≤ᵐ[ν] fun x => g m x := Eventually.of_forall fun x => by
      have := hle m x
      change (0:ℝ) ≤ 1 - (f m x : ℝ)
      linarith
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hnn ((g m).integrable ν)).1 h2] with x hx
    have hx' : 1 - (f m x : ℝ) = 0 := hx
    linarith
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_all_iff.2 hgν] with x hx hxU
  have ht := (tendsto_pi_nhds.1 (HasOuterApproxClosed.tendsto_apprSeq hC)) x
  rw [indicator_of_notMem (by simpa using hxU)] at ht
  have h1 : ∀ m, f m x = 1 := fun m => by exact_mod_cast hx m
  have h2 := tendsto_nhds_unique ht
    ((tendsto_const_nhds (x := (1 : ℝ≥0))).congr fun m => (h1 m).symm)
  exact zero_ne_one h2

section
variable {d : ℕ}

/-- The open set of readings which violate the finite inequality at the level `M`. -/
def Violation (a : Fin d) (i : Fin 2) (past : Bool) (k : Fin (2*d)) (e : Fin 2) (M : ℕ) :
    Set (I01.PassageArray d) :=
  {w | (∀ m : Fin (2*d), m < k → (M : ℝ≥0∞) < (((w 0 a).aperture i past).helper m).consumption) ∧
    (M : ℝ≥0∞) < (((w 0 a).aperture i past).helper k).seedDistance ∧
    (((w 0 a).aperture i past).helper k).source e < M}

theorem isOpen_violation (a : Fin d) (i : Fin 2) (past : Bool) (k : Fin (2*d)) (e : Fin 2)
    (M : ℕ) : IsOpen (Violation a i past k e M) := by
  have hh : ∀ m : Fin (2*d), Continuous fun w : I01.PassageArray d =>
      (((w 0 a).aperture i past).helper m).tuple := fun m =>
    P574.helperHomeo.continuous.comp ((continuous_apply m).comp (continuous_snd.comp
      (continuous_snd.comp (continuous_snd.comp ((P574.apertureHomeo d).continuous.comp
        ((continuous_apply past).comp ((continuous_apply i).comp (continuous_snd.comp
          ((P574.baseHomeo d).continuous.comp
            ((continuous_apply a).comp (continuous_apply 0)))))))))))
  have hc : ∀ m : Fin (2*d), Continuous fun w : I01.PassageArray d =>
      (((w 0 a).aperture i past).helper m).consumption := fun m =>
    (hh m).snd.snd.snd.snd.snd.snd.fst
  have hs : Continuous fun w : I01.PassageArray d =>
      (((w 0 a).aperture i past).helper k).seedDistance := (hh k).snd.snd.snd.snd.snd.fst
  have he : Continuous fun w : I01.PassageArray d =>
      (((w 0 a).aperture i past).helper k).source e :=
    (continuous_apply e).comp (hh k).snd.snd.snd.snd.snd.snd.snd.fst
  have h1 : IsOpen {w : I01.PassageArray d | ∀ m : Fin (2*d), m < k →
      (M : ℝ≥0∞) < (((w 0 a).aperture i past).helper m).consumption} := by
    rw [ofPred_forall]
    refine isOpen_iInter_of_finite fun m => ?_
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const (hc m)
  exact h1.inter ((isOpen_lt continuous_const hs).inter (isOpen_lt he continuous_const))

/-- No finite sample violates the inequality. -/
theorem reading_not_mem (c : S20.ScaleParameters) (s : S20.LargeParameters)
    (x : (I01.HelperSample × (Fin c.moment → ℤ)) × ℤ) (a : Fin c.moment) (i : Fin 2)
    (past : Bool) (k : Fin (2*c.moment)) (e : Fin 2) (M : ℕ) :
    I01.passageReading c s x ∉ Violation a i past k e M := by
  rintro ⟨h1,h2,h3⟩
  exact absurd h3 (not_lt.2 (source_ge e
    (fun m hm => h1 ⟨m,hm.trans k.2⟩ hm) h2))

/-- Before the first interference both other scalars are infinite, by the dichotomy. -/
theorem infinite_before {g : I01.ApertureReading d} (hd : P575.HelperDichotomy g)
    {k : Fin (2*d)} (hk : I01.interferingHelper g = some k) :
    (∀ m : Fin (2*d), m < k → (g.helper m).consumption = ∞) ∧ (g.helper k).seedDistance = ∞ := by
  unfold I01.interferingHelper at hk
  split_ifs at hk with h
  have hv : Nat.find h = k.val := congrArg Fin.val (Option.some.inj hk)
  obtain ⟨-,-,j,hj,hkj⟩ := Nat.find_spec h
  rw [hv] at hkj
  constructor
  · intro m hm
    refine (hd m).2.resolve_left fun h0 => ?_
    exact Nat.find_min h (hv ▸ hm) ⟨m.2,h0,j,hj,(show m.val < k.val from hm).trans hkj⟩
  · refine (hd k).1.resolve_left fun h0 => ?_
    unfold I01.nearHelper at hj
    split_ifs at hj with h'
    have hj' : Nat.find h' = j.val := congrArg Fin.val (Option.some.inj hj)
    exact Nat.find_min h' (hj' ▸ hkj) ⟨k.2,h0⟩

end

/-- Along every extraction, without any earlier statement and without the guard. -/
theorem source_infinite (c : S20.ScaleParameters) (buffers : S19.Buffers)
    (s : ℕ → S20.LargeParameters) (interval φ : ℕ → ℕ) (ν : Measure (I01.PassageArray c.moment))
    (h : I01.IsPassageExtraction c buffers s interval φ ν) (a : Fin c.moment) :
    ∀ᵐ w ∂ν, ∀ (i : Fin 2) (past : Bool), P575.HelperDichotomy ((w 0 a).aperture i past) →
      ∀ k, I01.interferingHelper ((w 0 a).aperture i past) = some k →
        ∀ e, (((w 0 a).aperture i past).helper k).source e = ∞ := by
  have h0 : ∀ i past k e M, ∀ᵐ w ∂ν, w ∉ Violation a i past k e M := by
    intro i past k e M
    have hO := isOpen_violation a i past k e M
    refine measure_eq_zero_iff_ae_notMem.1 (open_zero h.2.2 hO fun n => ?_)
    unfold I01.passageArrayLaw
    rw [Measure.map_apply (measurable_of_countable _) hO.measurableSet]
    exact measure_mono_null (fun x hx => reading_not_mem c _ x a i past k e M hx) measure_empty
  have h1 := ae_all_iff.2 fun i => ae_all_iff.2 fun past => ae_all_iff.2 fun k =>
    ae_all_iff.2 fun e => ae_all_iff.2 (h0 i past k e)
  filter_upwards [h1] with w hw i past hd k hk e
  obtain ⟨g1,g2⟩ := infinite_before hd hk
  by_contra hne
  obtain ⟨M,hM⟩ := ENNReal.exists_nat_gt hne
  exact hw i past k e M ⟨fun m hm => by rw [g1 m hm]; exact ENNReal.natCast_lt_top M,
    by rw [g2]; exact ENNReal.natCast_lt_top M, hM⟩

theorem Gap7_of : P575.Gap7 := by
  intro _ _ _ _ _ _ c buffers s interval _ _ _ φ ν hx a
  filter_upwards [source_infinite c buffers s interval φ ν hx a] with w hw _ hd k hk e
  exact hw _ _ hd k hk e

end CriticalFK.P1395
