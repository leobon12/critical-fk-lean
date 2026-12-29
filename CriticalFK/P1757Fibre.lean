import CriticalFK.P1757First
import CriticalFK.P883Ratio
import CriticalFK.P1428Algebra

/-! P1757: the Gaussian completion fibre of one block, scaled by 1/P, converges as soon as the
readings of the first stage converge and the chunk discrepancies vanish at scale P. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal BoundedContinuousFunction Classical BigOperators
namespace CriticalFK.P1757
open I01 P1298 P1428

/-! ### Scaled fibre law -/

theorem limit_moving {r d : ℕ} (L : (Fin r → ℝ) →ₗ[ℝ] (Fin d → ℝ)) (hL : Function.Injective L)
    (a : ℕ → Fin d → ℝ) (a₀ : Fin d → ℝ) (ha : Tendsto a atTop (𝓝 a₀)) :
    S03.WeakLimit (fun j => S13.affineGaussianLimit L (a j) 0 1) (S13.affineGaussianLimit L a₀ 0 1) := by
  have := fun j => P310.limit_prob L (a j) 0 1
  have := P310.limit_prob L a₀ 0 1
  refine ⟨fun j => inferInstance, inferInstance, fun f => ?_⟩
  simp only [P310.integral_limit L hL _ _ one_pos]
  refine Tendsto.div ?_ (P310.normalizer_tendsto L hL one_pos ha tendsto_const_nhds
    tendsto_const_nhds) (P310.normalizer_pos L hL a₀ 0 one_pos).ne'
  exact (P310.core L hL one_pos ha tendsto_const_nhds tendsto_const_nhds f.continuous
    (C := ‖f‖) (fun x => f.norm_coe_le_norm x) (y := fun _ t => t) (fun _ => measurable_id)
    (by simp) (fun _ => tendsto_const_nhds)).2

theorem fibre_scaled {d : ℕ} (Λ : Submodule ℤ (Fin d → ℤ)) {P : ℝ} (hP : 0 < P)
    (F : Set (Fin d → ℤ)) (o : Fin d → ℤ) (hF : ∀ o', o' ∈ F ↔ o' - o ∈ Λ) :
    (S13.fiberLaw F P 1 0).map (fun o' i => (o' i : ℝ) / P) =
      S13.scaledAffineGaussian (P883.latticeMap Λ) P (fun i => (o i : ℝ) / P) 0 1 := by
  let e : (Fin (Module.finrank ℤ Λ) → ℤ) → Fin d → ℤ := fun k =>
    o + (((Module.finBasis ℤ Λ).equivFun.symm k : Λ) : Fin d → ℤ)
  have he : Function.Injective e := fun k k' h =>
    (Module.finBasis ℤ Λ).equivFun.symm.injective (Subtype.ext (add_left_cancel h))
  have heF : ∀ k, e k ∈ F := fun k => (hF _).2 (by
    simp only [e, add_sub_cancel_left]; exact Subtype.property _)
  have hr : ∀ o' ∈ F, ∃ k, e k = o' := fun o' h1 =>
    ⟨(Module.finBasis ℤ Λ).equivFun ⟨o' - o, (hF o').1 h1⟩, by
      simp only [e, LinearEquiv.symm_apply_apply]; abel⟩
  have hem : Measurable e := measurable_of_countable _
  let w : (Fin (Module.finrank ℤ Λ) → ℤ) → ℝ≥0∞ := fun k => ENNReal.ofReal (S13.gaussian 0 1
    ((fun i => (o i : ℝ) / P) + P883.latticeMap Λ fun i => (k i : ℝ) / P))
  have hpt : ∀ k, (fun i => (e k i : ℝ) / P) =
      (fun i => (o i : ℝ) / P) + P883.latticeMap Λ fun i => (k i : ℝ) / P := by
    intro k; funext l
    rw [Pi.add_apply, P883.latticeMap_int]
    simp only [e, Pi.add_apply]; push_cast; ring
  have hw : ∀ k, S13.fiberMass F P 1 0 (e k) = w k := fun k => by
    rw [S13.fiberMass, ite_eq_left (heF k), P883.weight_eq, hpt]
  have hmap : S13.atomicLaw (S13.fiberMass F P 1 0) = (S13.atomicLaw w).map e := by
    refine Measure.ext_of_singleton fun o' => ?_
    rw [Measure.map_apply hem (measurableSet_singleton _), P1402.atomic_apply (w := w),
      show S13.atomicLaw (S13.fiberMass F P 1 0) {o'} = S13.fiberMass F P 1 0 o' from
        Measure.sum_smul_dirac_singleton]
    by_cases ho : o' ∈ F
    · obtain ⟨k, rfl⟩ := hr o' ho
      refine Eq.trans ?_ (tsum_eq_single k fun k' hk' => ite_eq_right fun h => hk' (he h)).symm
      exact (hw k).trans (if_pos rfl).symm
    · rw [S13.fiberMass_outside _ _ _ _ _ ho]
      refine (ENNReal.tsum_eq_zero.2 fun k => ite_eq_right fun h => ho ?_).symm
      have : e k = o' := h
      rw [← this]; exact heF k
  have h0 := (P309.fiberMass_total_pos F ⟨o, (hF o).2 (by simp)⟩ P 1 0).ne'
  have h1 := (P309.fiberMass_total_lt_top F P 1 hP one_pos 0).ne
  have hu : S13.atomicLaw (S13.fiberMass F P 1 0) univ = S13.atomicLaw w univ := by
    rw [hmap, Measure.map_apply hem .univ, preimage_univ]
  have h0' := h0
  have h1' := h1
  rw [hu] at h0' h1'
  rw [S13.fiberLaw, S13.normalizeOr, ite_eq_right (not_or.2 ⟨h0, h1⟩), S13.scaledAffineGaussian]
  change _ = (S13.normalizeOr 0 (S13.atomicLaw w)).map _
  rw [S13.normalizeOr, ite_eq_right (not_or.2 ⟨h0', h1'⟩), hu, hmap,
    Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    Measure.map_smul _ (measurable_of_countable _).aemeasurable,
    Measure.map_map (measurable_of_countable _) hem]
  congr 2
  funext k
  exact hpt k

/-! ### A convergent base point -/

variable (c : FiniteChartCode) (b : Fin c.blocks)

/-- Scaled value of a retained row, read from the first stage; 0 for the other rows. -/
def rowRead {n : ℕ} (l : ReferenceLayout n) (y : FirstRead l.sweeps.length l.chunks.length) :
    S12.LocalRowKind → ℝ
  | .outerSize j => (((List.finRange l.chunks.length).find? (fun i => l.chunks[i].val = j)).map
      fun i => y.2 i).getD 0
  | .sweepLeft j => (((List.finRange l.sweeps.length).find? (fun i => l.sweeps[i] = j)).map
      fun i => (y.1 i).2.1.1).getD 0
  | .sweepRight j => (((List.finRange l.sweeps.length).find? (fun i => l.sweeps[i] = j)).map
      fun i => (y.1 i).2.1.2).getD 0
  | _ => 0

theorem option_continuous {ι Y : Type} [TopologicalSpace Y] (x : Option ι) (f : ι → Y → ℝ)
    (hf : ∀ i, Continuous (f i)) : Continuous fun y => (x.map fun i => f i y).getD 0 := by
  cases x with
  | none => exact continuous_const
  | some i => exact hf i

theorem option_scaled {ι : Type} (x : Option ι) (f : ι → ℝ) (g : ι → ℤ) (P : ℝ)
    (h : ∀ i, f i = (g i : ℝ) / P) : (x.map f).getD 0 = (((x.map g).getD 0 : ℤ) : ℝ) / P := by
  cases x with
  | none => simp
  | some i => exact h i

theorem rowRead_continuous {n : ℕ} (l : ReferenceLayout n) (q : S12.LocalRowKind) :
    Continuous fun y => rowRead l y q := by
  cases q with
  | outerSize j =>
    exact option_continuous _ (fun i (y : FirstRead l.sweeps.length l.chunks.length) => y.2 i)
      fun i => by fun_prop
  | sweepLeft j =>
    exact option_continuous _ (fun i (y : FirstRead l.sweeps.length l.chunks.length) =>
      (y.1 i).2.1.1) fun i => by fun_prop
  | sweepRight j =>
    exact option_continuous _ (fun i (y : FirstRead l.sweeps.length l.chunks.length) =>
      (y.1 i).2.1.2) fun i => by fun_prop
  | terminalSize _ => exact continuous_const
  | translation _ _ => exact continuous_const
  | threshold _ _ => exact continuous_const

theorem rowRead_exact (P : ℝ) (a : RawOf c b) (q : S12.LocalRowKind) :
    rowRead (compiledLayout c b) (firstRead c b P a) q =
      (((localRetainedRow (compiledLayout c b) a q).getD 0 : ℤ) : ℝ) / P := by
  have he : ∀ i, wordEndpoint (P1405.rawWord a i) = rawEndpoint a i := fun i =>
    P1297.wordEndpoint_ofFn _
  cases q with
  | outerSize j => exact option_scaled _ _ (fun i => (a.2.1 i : ℤ)) P fun i => by simp [firstRead]
  | sweepLeft j => exact option_scaled _ _ (fun i => (rawEndpoint a i).1) P fun i => (by
      rw [← he]; rfl)
  | sweepRight j => exact option_scaled _ _ (fun i => (rawEndpoint a i).2) P fun i => (by
      rw [← he]; rfl)
  | terminalSize _ => simp [rowRead, localRetainedRow]
  | translation _ _ => simp [rowRead, localRetainedRow]
  | threshold _ _ => simp [rowRead, localRetainedRow]

/-- Total chunk discrepancy of one block at scale P. -/
def discOf (P : ℝ) (a : RawOf c b) : ℝ := ∑ i, |(rawDiscrepancy a i : ℝ)| / |P|

theorem local_disc_le (P : ℝ) (a : RawOf c b) (j : Fin c.key.schema.chunks) :
    |(localDiscrepancy (compiledLayout c b) a j : ℝ) / P| ≤ discOf c b P a := by
  rw [abs_div, discOf, ← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  unfold localDiscrepancy
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  split_ifs
  · exact le_rfl
  · simp

/-- Which rows of the block are prescribed by the first stage. -/
def isRet (i : Fin (c.dim b)) : Prop :=
  (localRetainedRow (compiledLayout c b) (referenceCemetery _ _)
    ((compiledProgram c).compile.rowKind b i)).isSome = true

/-- Retained rows only, over any ring of numbers. -/
def onRet (R : Type) [CommRing R] : (Fin (c.dim b) → R) →ₗ[R] (Fin (c.dim b) → R) :=
  LinearMap.pi fun i => if isRet c b i then LinearMap.proj i else 0

theorem onRet_apply (R : Type) [CommRing R] (x : Fin (c.dim b) → R) (i : Fin (c.dim b)) :
    onRet c b R x i = if isRet c b i then x i else 0 := by
  simp only [onRet, LinearMap.pi_apply]; split_ifs <;> rfl

/-- **A point of the fibre whose scaled position follows the first stage.** -/
theorem base_point (hc : c.Separable) :
    ∃ (base : RawOf c b → Fin (c.dim b) → ℤ)
      (G : FirstRead (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length →
        Fin (c.dim b) → ℝ), Continuous G ∧ (∀ a, base a ∈ P883.fibre c b a) ∧
      ∀ (P : ℕ → ℝ) (a : ℕ → RawOf c b)
        (y : FirstRead (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length),
        Tendsto P atTop atTop → Tendsto (fun k => discOf c b (P k) (a k)) atTop (𝓝 0) →
        Tendsto (fun k => firstRead c b (P k) (a k)) atTop (𝓝 y) →
        Tendsto (fun k i => (base (a k) i : ℝ) / P k) atTop (𝓝 (G y)) := by
  let p := (compiledProgram c).compile
  let N : (Fin c.firsts → ℤ) →ₗ[ℤ] (Fin (c.dim b) → ℤ) := F07.patchMap p.M b
  let C : (Fin c.key.schema.chunks → ℤ) →ₗ[ℤ] (Fin (c.dim b) → ℤ) := F07.patchMap p.C b
  let v : RawOf c b → Fin (c.dim b) → ℤ := fun a => C (localDiscrepancy (compiledLayout c b) a) + p.c b
  let z : RawOf c b → Fin (c.dim b) → ℤ := fun a i =>
    (localRetainedRow (compiledLayout c b) a (p.rowKind b i)).getD 0
  let τ : RawOf c b → Fin (c.dim b) → ℤ := fun a => onRet c b ℤ (z a - v a)
  obtain ⟨A, L, s, β, -, -, hb, hs, hs'⟩ := splitting (onRet c b ℤ ∘ₗ N)
  have hβ : β 0 = 0 := by
    have h1 := hb 0
    have h2 : ∀ r : ℕ, ic (0 : Fin r → ℤ) = (0 : Fin r → ℝ) := fun r => by funext i; simp [ic]
    rw [h2, map_zero] at h1
    funext i
    have := congrFun h1 i
    simpa [ic] using this
  have hret : ∀ (a : RawOf c b) i, isRet c b i ↔
      (localRetainedRow (compiledLayout c b) a (p.rowKind b i)).isSome = true := fun a i => by
    unfold isRet; rw [P883.row_isSome _ _ a]
  have hrange : ∀ a, τ a ∈ LinearMap.range (onRet c b ℤ ∘ₗ N) := by
    intro a
    obtain ⟨o, h1, h2⟩ := local_fibre_nonempty c hc b a
    obtain ⟨Y, hY⟩ := h1
    refine ⟨Y, ?_⟩
    have hY' : N Y = o - v a := hY
    funext i
    rw [LinearMap.comp_apply, hY', onRet_apply]
    change _ = onRet c b ℤ (z a - v a) i
    rw [onRet_apply]
    by_cases hi : isRet c b i
    · rw [ite_eq_left hi, ite_eq_left hi]
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((hret a i).1 hi)
      have : z a i = x := by change (localRetainedRow _ a (p.rowKind b i)).getD 0 = x; rw [hx]; rfl
      rw [Pi.sub_apply, Pi.sub_apply, h2 i x hx, this]
    · rw [ite_eq_right hi, ite_eq_right hi]
  let NR : (Fin c.firsts → ℝ) →ₗ[ℝ] (Fin (c.dim b) → ℝ) := ext (icL _ ∘ₗ N)
  let CR : (Fin c.key.schema.chunks → ℝ) →ₗ[ℝ] (Fin (c.dim b) → ℝ) := ext (icL _ ∘ₗ C)
  have hNR : ∀ x, NR (ic x) = ic (N x) := fun x => ext_ic _ x
  have hCR : ∀ x, CR (ic x) = ic (C x) := fun x => ext_ic _ x
  let G : FirstRead (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length →
      Fin (c.dim b) → ℝ := fun y => NR (A (onRet c b ℝ fun i => rowRead (compiledLayout c b) y (p.rowKind b i)))
  have hNc : Continuous NR := NR.continuous_of_finiteDimensional
  have hCc : Continuous CR := CR.continuous_of_finiteDimensional
  have hAc : Continuous A := A.continuous_of_finiteDimensional
  have hRc : Continuous (onRet c b ℝ) := (onRet c b ℝ).continuous_of_finiteDimensional
  refine ⟨fun a => v a + N (s (τ a)), G, ?_, fun a => ?_, fun P a y hP hd hy => ?_⟩
  · exact hNc.comp (hAc.comp (hRc.comp (continuous_pi fun i => rowRead_continuous _ _)))
  · refine ⟨⟨s (τ a), ?_⟩, fun i x hx => ?_⟩
    · change N (s (τ a)) = v a + N (s (τ a)) - v a
      abel
    · have h1 : (onRet c b ℤ ∘ₗ N) (s (τ a)) = τ a :=
        (hs' _ (hrange a) _).2 ⟨0, by rw [hβ, add_zero]⟩
      have h2 := congrFun h1 i
      have hi : isRet c b i := (hret a i).2 (by rw [hx]; rfl)
      rw [LinearMap.comp_apply, onRet_apply, ite_eq_left hi] at h2
      change _ = onRet c b ℤ (z a - v a) i at h2
      rw [onRet_apply, ite_eq_left hi, Pi.sub_apply] at h2
      have : z a i = x := by change (localRetainedRow _ a (p.rowKind b i)).getD 0 = x; rw [hx]; rfl
      change v a i + N (s (τ a)) i = x
      rw [h2, this]; ring
  · have hv : Tendsto (fun k => (P k)⁻¹ • ic (v (a k))) atTop (𝓝 0) := by
      have e : ∀ k, (P k)⁻¹ • ic (v (a k)) =
          CR ((P k)⁻¹ • ic (localDiscrepancy (compiledLayout c b) (a k))) + (P k)⁻¹ • ic (p.c b) := by
        intro k
        rw [map_smul, hCR, ← smul_add, ← ic_add]
      have h1 : Tendsto (fun k => (P k)⁻¹ • ic (localDiscrepancy (compiledLayout c b) (a k))) atTop
          (𝓝 0) := by
        refine tendsto_pi_nhds.2 fun j => squeeze_zero_norm (fun k => ?_) hd
        have := local_disc_le c b (P k) (a k) j
        rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, mul_comm, ← div_eq_mul_inv]
        exact this
      have h2 := (hCc.tendsto 0).comp h1
      rw [map_zero] at h2
      have h3 : Tendsto (fun k => (P k)⁻¹ • ic (p.c b)) atTop (𝓝 0) := by
        simpa using (tendsto_inv_atTop_zero.comp hP).smul_const (ic (p.c b))
      have h4 := h2.add h3
      rw [add_zero] at h4
      exact h4.congr fun k => (e k).symm
    have hz : Tendsto (fun k => (P k)⁻¹ • ic (z (a k))) atTop
        (𝓝 fun i => rowRead (compiledLayout c b) y (p.rowKind b i)) := by
      refine tendsto_pi_nhds.2 fun i => ?_
      refine (((rowRead_continuous _ (p.rowKind b i)).tendsto y).comp hy).congr fun k => ?_
      change rowRead _ (firstRead c b (P k) (a k)) _ = _
      rw [rowRead_exact, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]; rfl
    have hτ : ∀ k, (P k)⁻¹ • ic (τ (a k)) = onRet c b ℝ ((P k)⁻¹ • ic (z (a k)) - (P k)⁻¹ • ic (v (a k))) := by
      intro k; funext i
      rw [onRet_apply, Pi.smul_apply]
      change _ • ((onRet c b ℤ (z (a k) - v (a k)) i : ℤ) : ℝ) = _
      rw [onRet_apply]
      by_cases hi : isRet c b i
      · rw [ite_eq_left hi, ite_eq_left hi]
        simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ic]; push_cast; ring
      · rw [ite_eq_right hi, ite_eq_right hi]; simp
    have hl := hv.add ((hNc.comp (hAc.comp hRc)).tendsto _ |>.comp (hz.sub hv))
    rw [zero_add, sub_zero] at hl
    refine hl.congr fun k => ?_
    simp only [Function.comp_apply]
    rw [← hτ, map_smul, map_smul, ← hs _ (hrange (a k)), hNR, ← smul_add, ← ic_add]
    funext i
    rw [Pi.smul_apply, smul_eq_mul, mul_comm, ← div_eq_mul_inv]; rfl

/-- **Limit of the scaled completion law of one block.** -/
theorem fibre_limit (hc : c.Separable) :
    ∃ κ : FirstRead (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length →
        Measure (Fin (c.dim b) → ℝ), (∀ y, IsProbabilityMeasure (κ y)) ∧
      (∀ u u₀, Tendsto u atTop (𝓝 u₀) → S03.WeakLimit (fun j : ℕ => κ (u j)) (κ u₀)) ∧
      ∀ (P : ℕ → ℝ) (a : ℕ → RawOf c b)
        (y : FirstRead (compiledLayout c b).sweeps.length (compiledLayout c b).chunks.length),
        (∀ k, 0 < P k) → Tendsto P atTop atTop →
        Tendsto (fun k => discOf c b (P k) (a k)) atTop (𝓝 0) →
        Tendsto (fun k => firstRead c b (P k) (a k)) atTop (𝓝 y) →
        S03.WeakLimit (fun k => (S13.completionLaw (chartReferenceRecipe c b) (P k) (a k)).map
          fun o i => (o i : ℝ) / P k) (κ y) := by
  obtain ⟨base, G, hG, hbase, hlim⟩ := base_point c b hc
  let Λ := P883.fibreLattice c b
  have hL := P883.latticeMap_injective Λ
  refine ⟨fun y => S13.affineGaussianLimit (P883.latticeMap Λ) (G y) 0 1,
    fun y => P310.limit_prob _ _ _ _, fun u u₀ hu =>
      limit_moving _ hL _ _ ((hG.tendsto u₀).comp hu), fun P a y hP0 hP hd hy => ?_⟩
  have e : ∀ k, (S13.completionLaw (chartReferenceRecipe c b) (P k) (a k)).map
      (fun o i => (o i : ℝ) / P k) = S13.scaledAffineGaussian (P883.latticeMap Λ) (P k)
        (fun i => (base (a k) i : ℝ) / P k) 0 1 := fun k =>
    fibre_scaled Λ (hP0 k) (P883.fibre c b (a k)) (base (a k)) (P883.fibre_iff c b _ (hbase _))
  simp only [e]
  exact P310.weak _ hL hP one_pos (hlim P a y hP hd hy) tendsto_const_nhds tendsto_const_nhds

end CriticalFK.P1757
