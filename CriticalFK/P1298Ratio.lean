import CriticalFK.P1298Scaled
import CriticalFK.P1298Moving

/-! The local limit of the scaled completion mass gives continuity of the localized kernel. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators BoundedContinuousFunction
namespace CriticalFK.P1298
open I01

/-- Block and position of a retained sweep. -/
def slotOf (c : FiniteChartCode) (i : ℕ) : Option (Fin c.blocks × ℕ) :=
  if h : c.sweepRetained i then some (h.choose, (compiledLayout c h.choose).sweeps.idxOf i)
  else none

/-- (S,Z) from the block parameters and the nuisance record. -/
def joinMacro (c : FiniteChartCode) (x : Fin c.blocks → BlockParameter)
    (n : NuisanceRecord c) : Macro :=
  ((fun i => if h : i < c.firsts then n.2.1 ⟨i,h⟩ else 0,
    fun i => if h : i < c.key.schema.sweeps then
      (match slotOf c i with
        | some s => (x s.1).1 (c.dim s.1 + s.2)
        | none => (n.2.2 ⟨i,h⟩).1) else 0,
    fun i => match slotOf c i with
      | some s => (x s.1).2 s.2
      | none => if h : i < c.key.schema.sweeps then (n.2.2 ⟨i,h⟩).2 else stepWordPath 0 []),
    fun j => if h : j < c.key.schema.chunks then n.1 ⟨j,h⟩ else 0)

theorem joinMacro_continuous (c : FiniteChartCode) :
    Continuous fun z : (Fin c.blocks → BlockParameter) × NuisanceRecord c =>
      joinMacro c z.1 z.2 := by
  refine Continuous.prodMk (Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)) ?_
  · refine continuous_pi fun i => ?_
    by_cases h : i < c.firsts
    · simp only [h, dite_true]
      exact (continuous_apply _).comp continuous_snd.snd.fst
    · simp only [h, dite_false]; exact continuous_const
  · refine continuous_pi fun i => ?_
    by_cases h : i < c.key.schema.sweeps
    · simp only [h, dite_true]
      cases slotOf c i with
      | none => exact ((continuous_apply _).comp continuous_snd.snd.snd).fst
      | some s => exact (continuous_apply _).comp ((continuous_apply s.1).comp continuous_fst).fst
    · simp only [h, dite_false]; exact continuous_const
  · refine continuous_pi fun i => ?_
    cases slotOf c i with
    | none =>
      by_cases h : i < c.key.schema.sweeps
      · simp only [h, dite_true]
        exact ((continuous_apply _).comp continuous_snd.snd.snd).snd
      · simp only [h, dite_false]; exact continuous_const
    | some s => exact (continuous_apply _).comp ((continuous_apply s.1).comp continuous_fst).snd
  · refine continuous_pi fun i => ?_
    by_cases h : i < c.key.schema.chunks
    · simp only [h, dite_true]
      exact (continuous_apply _).comp continuous_snd.fst
    · simp only [h, dite_false]; exact continuous_const

theorem keyWord_free (c : FiniteChartCode) (k : RawChartKey c) (i : ℕ)
    (hi : ¬ c.sweepRetained i) :
    keyWord c k i = if h : i < c.key.schema.sweeps then k.2.2.2 ⟨i,h⟩ else [] := by
  unfold keyWord
  split
  next w hw =>
    obtain ⟨l, b, r, _, hb, _⟩ := List.findSome?_eq_some_iff.mp hw
    split at hb
    next h => exact (hi ⟨b, List.idxOf_lt_length_iff.mp h⟩).elim
    next h => simp at hb
  next hw => rfl

theorem stepWordPath_nil (P P' : ℝ) : stepWordPath P [] = stepWordPath P' [] :=
  stepPath_const _ _ _ _ 0 (fun k => by ext i; fin_cases i <;> simp)
    (fun k => by ext i; fin_cases i <;> simp)

/-- The duration entry of a block parameter. -/
theorem parameter_duration (c : FiniteChartCode) (P : ℝ) (b : Fin c.blocks) (a : BlockAtom c b)
    (s : ℕ) (hs : s < (compiledLayout c b).sweeps.length) :
    (blockParameter a P).1 (c.dim b + s) = (a.1.1.1.1 ⟨s,hs⟩ : ℝ) / F05.peelingTime P := by
  simp only [blockParameter]
  rw [List.append_assoc, List.getElem?_append_right (by simp), List.length_ofFn,
    Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa using hs)]
  simp [hs]

theorem parameter_row (c : FiniteChartCode) (P : ℝ) (b : Fin c.blocks) (a : BlockAtom c b)
    (i : Fin (c.dim b)) : (blockParameter a P).1 i.val = (a.1.2 i : ℝ) / P := by
  simp only [blockParameter]
  rw [List.append_assoc, List.getElem?_append_left (by simp)]
  simp

theorem join_macro (c : FiniteChartCode) (hc : c.Separable) (P : ℝ) (a : BlockAtoms c)
    (n : NuisanceStage c) :
    macroOf c P (a,n) = joinMacro c (paramsOf c P a) (nuisanceRecord c P n) := by
  have hret : ∀ i, (h : c.sweepRetained i) → ∃ b s,
      slotOf c i = some (b,s) ∧ ∃ hs : s < (compiledLayout c b).sweeps.length,
        keyWord c (a,n) i = List.ofFn fun q => ((a b).1.1.1.2 ⟨s,hs⟩ q).1 := by
    intro i h
    have hs := List.idxOf_lt_length_iff.mpr h.choose_spec
    refine ⟨h.choose, (compiledLayout c h.choose).sweeps.idxOf i, ?_, hs, ?_⟩
    · simp only [slotOf, h, dite_true]
    · have := keyWord_retained c hc (a,n) h.choose _ hs
      rwa [List.getElem_idxOf hs] at this
  refine Prod.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) ?_
  · rfl
  · funext i
    change (if i < c.key.schema.sweeps then
      ((keyWord c (a,n) i).length : ℝ) / F05.peelingTime P else 0) = _
    by_cases h : i < c.key.schema.sweeps
    · by_cases hr : c.sweepRetained i
      · obtain ⟨b, s, h1, hs, h2⟩ := hret i hr
        simp only [joinMacro, h, ite_true, dite_true, h1, h2, List.length_ofFn]
        exact (parameter_duration c P b (a b) s hs).symm
      · have h1 : slotOf c i = none := by simp only [slotOf, hr, dite_false]
        rw [keyWord_free c _ i hr]
        simp only [joinMacro, h, ite_true, dite_true, h1, nuisanceRecord]
    · simp only [joinMacro, h, ite_false, dite_false]
  · funext i
    change stepWordPath P (keyWord c (a,n) i) = _
    by_cases hr : c.sweepRetained i
    · obtain ⟨b, s, h1, hs, h2⟩ := hret i hr
      simp only [joinMacro, h1, h2]
      change _ = blockSweepPath (a b) P s
      simp only [blockSweepPath, hs, dite_true]
      rfl
    · have h1 : slotOf c i = none := by simp only [slotOf, hr, dite_false]
      rw [keyWord_free c _ i hr]
      by_cases h : i < c.key.schema.sweeps
      · simp only [joinMacro, h1, h, dite_true, nuisanceRecord]
      · simp only [joinMacro, h1, h, dite_false]
        exact stepWordPath_nil P 0
  · rfl

theorem join_cut (c : FiniteChartCode) (m : ℕ) (x : Fin c.blocks → BlockParameter)
    (n : NuisanceRecord c) : durationCut c m (joinMacro c x n) = recordCut c m n := by
  unfold durationCut recordCut
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : c.sweepRetained i.val
  · simp only [h, ite_true]
  · have h1 : slotOf c i.val = none := by simp only [slotOf, h, dite_false]
    simp only [h, ite_false, joinMacro, i.isLt, dite_true, h1, Fin.eta]

theorem nuisance_total (c : FiniteChartCode) (hc : c.Separable) (P : ℝ) (hP : 1 < P)
    (a : BlockAtoms c) (ha : a ∈ supported c) :
    S13.atomicLaw (nuisanceMass c P a) univ ≠ 0 ∧ S13.atomicLaw (nuisanceMass c P a) univ ≠ ∞ ∧
      nuisanceLaw c P a = (S13.atomicLaw (nuisanceMass c P a) univ)⁻¹ •
        S13.atomicLaw (nuisanceMass c P a) := by
  obtain ⟨n, hn⟩ := nuisance_pos c hc P a ha
  have h1 := P562.nuisanceMass_total_lt_top raw_law c P hP a
  have h0 : S13.atomicLaw (nuisanceMass c P a) univ ≠ 0 := by
    rw [P309.atomicLaw_univ]
    exact fun h => hn (ENNReal.tsum_eq_zero.1 h n)
  refine ⟨h0, h1.ne, ?_⟩
  unfold nuisanceLaw S13.normalizeOr
  exact ite_eq_right (not_or.2 ⟨h0, h1.ne⟩)

/-- The localized kernel mean is a quotient of integrals of the scaled mass. -/
theorem ratio_scaled (c : FiniteChartCode) (hc : c.Separable) (m : ℕ) (P : ℝ) (hP : 1 < P)
    (a : BlockAtoms c) (ha : a ∈ supported c) (f : Macro →ᵇ ℝ) :
    kernelMean c P a (fun s => f s * durationCut c m s) / kernelMean c P a (durationCut c m) =
      (∫ n, f (joinMacro c (paramsOf c P a) n) ∂scaledNuisance c m P a) /
        ∫ _n, (1:ℝ) ∂scaledNuisance c m P a := by
  obtain ⟨h0, h1, h2⟩ := nuisance_total c hc P hP a ha
  have hf : Measurable fun n : NuisanceRecord c => f (joinMacro c (paramsOf c P a) n) :=
    (f.continuous.comp ((joinMacro_continuous c).comp
      (Continuous.prodMk_right (paramsOf c P a)))).measurable
  have hs : (completionScale c P).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨completionScale_ne_zero c hP, ENNReal.ofReal_ne_top⟩
  have ht : ((S13.atomicLaw (nuisanceMass c P a) univ)⁻¹).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨ENNReal.inv_ne_zero.2 h1, ENNReal.inv_ne_top.2 h0⟩
  rw [scaled_integral c m P a _ hf, scaled_integral c m P a _ measurable_const,
    mul_div_mul_left _ _ hs]
  unfold kernelMean
  rw [h2, integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ ht]
  simp only [join_macro c hc, join_cut, mul_one, mul_comm (f _)]

def rowsFrom (c : FiniteChartCode) (x : Fin c.blocks → BlockParameter) : RowNumbers c :=
  fun b i => (x b).1 i.val

theorem rowsFrom_continuous (c : FiniteChartCode) : Continuous (rowsFrom c) :=
  continuous_pi fun b => continuous_pi fun i =>
    (continuous_apply i.val).comp (continuous_apply b).fst

theorem rowsFrom_params (c : FiniteChartCode) (P : ℝ) (a : BlockAtoms c) :
    rowsFrom c (paramsOf c P a) = rowsOf c P a := by
  funext b i; exact parameter_row c P b (a b) i

/-- Continuity of the localized completion kernel. -/
theorem ratio_limit (c : FiniteChartCode) (hc : c.Separable) (h : NuisanceLimit c) :
    RatioLimit c := by
  intro m f
  obtain ⟨K, hK0, hKc, hK⟩ := h m
  let G : (Fin c.blocks → BlockParameter) × NuisanceRecord c →ᵇ ℝ :=
    f.compContinuous ⟨_, joinMacro_continuous c⟩
  have hfin : ∀ y, IsFiniteMeasure (K y) := fun y => (hKc (fun _ => y) y tendsto_const_nhds).2.1
  have hmass : ∀ y, ∫ _n, (1:ℝ) ∂K y ≠ 0 := by
    intro y
    have := hfin y
    rw [integral_const, smul_eq_mul, mul_one]
    exact ENNReal.toReal_ne_zero.2 ⟨hK0 y, measure_ne_top _ _⟩
  have hone : ∀ {μ : ℕ → Measure (NuisanceRecord c)} {ν : Measure (NuisanceRecord c)},
      S03.WeakLimit μ ν → Tendsto (fun j => ∫ _n, (1:ℝ) ∂μ j) atTop (𝓝 (∫ _n, (1:ℝ) ∂ν)) :=
    fun hw => hw.2.2 (BoundedContinuousFunction.const _ 1)
  refine ⟨fun x => (∫ n, G (x, n) ∂K (rowsFrom c x)) / ∫ _n, (1:ℝ) ∂K (rowsFrom c x), ?_, ?_⟩
  · refine continuous_iff_seqContinuous.2 fun x x₀ hx => ?_
    have hw := hKc _ _ (((rowsFrom_continuous c).tendsto x₀).comp hx)
    exact (moving_limit _ _ hw (hK0 _) x x₀ hx G).div (hone hw) (hmass _)
  · intro P a x hP1 hP ha hd hx
    have hr : Tendsto (fun j => rowsOf c (P j) (a j)) atTop (𝓝 (rowsFrom c x)) :=
      (((rowsFrom_continuous c).tendsto x).comp hx).congr fun j => rowsFrom_params c _ _
    have hw := hK P a _ hP1 hP ha hd hr
    refine ((moving_limit _ _ hw (hK0 _) _ x hx G).div (hone hw) (hmass _)).congr fun j => ?_
    exact (ratio_scaled c hc m (P j) (hP1 j) (a j) (ha j) f).symm

end CriticalFK.P1298
