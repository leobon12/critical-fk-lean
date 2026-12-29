import CriticalFK.P211Core
import CriticalFK.P211Kernel

/-! P211: one step of the revealing: the field in the cells of the revealed layers is fresh given the
past and the layers. -/
noncomputable section
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint LQGMetric Metric
open scoped ENNReal Classical
namespace CriticalFK.P211
open S10

variable {U : Window} {ι ι' Ω : Type} {𝒢 : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]

/-- The past after the layers `A i` have been revealed. -/
@[instance_reducible]
def nextPast (𝒢 : MeasurableSpace Ω) (A : ι → Ω → Layer) : MeasurableSpace Ω :=
  𝒢 ⊔ ⨆ i, MeasurableSpace.comap (A i) inferInstance

/-- Events which generate the next past. -/
def Cyl (𝒢 : MeasurableSpace Ω) (A : ι → Ω → Layer) : Set (Set Ω) :=
  {s | ∃ E, MeasurableSet[𝒢] E ∧ ∃ S : Finset ι, ∃ B : ι → Set Layer, (∀ i, MeasurableSet (B i)) ∧
    s = E ∩ ⋂ i ∈ S, A i ⁻¹' B i}

omit mΩ in
theorem cyl_pi (A : ι → Ω → Layer) : IsPiSystem (Cyl 𝒢 A) := by
  rintro _ ⟨E, hE, S, B, hB, rfl⟩ _ ⟨E', hE', S', B', hB', rfl⟩ -
  refine ⟨E ∩ E', hE.inter hE', S ∪ S', fun i => (if i ∈ S then B i else univ) ∩ (if i ∈ S' then B' i else univ),
    fun i => ?_, ?_⟩
  · refine MeasurableSet.inter ?_ ?_
    · split_ifs; exacts [hB i, MeasurableSet.univ]
    · split_ifs; exacts [hB' i, MeasurableSet.univ]
  · ext ω
    simp only [mem_inter_iff, mem_iInter, mem_preimage, Finset.mem_union]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨⟨h1, h3⟩, fun i _ => ⟨?_, ?_⟩⟩
      · split_ifs with h; exacts [h2 i h, mem_univ _]
      · split_ifs with h; exacts [h4 i h, mem_univ _]
    · rintro ⟨⟨h1, h3⟩, h⟩
      refine ⟨⟨h1, fun i hi => ?_⟩, h3, fun i hi => ?_⟩
      · have := (h i (Or.inl hi)).1; rwa [ite_eq_left hi] at this
      · have := (h i (Or.inr hi)).2; rwa [ite_eq_left hi] at this

omit mΩ in
theorem cyl_gen (A : ι → Ω → Layer) : nextPast 𝒢 A = MeasurableSpace.generateFrom (Cyl 𝒢 A) := by
  refine le_antisymm (sup_le (fun E hE => ?_) (iSup_le fun i => ?_)) (MeasurableSpace.generateFrom_le ?_)
  · exact MeasurableSpace.measurableSet_generateFrom ⟨E, hE, ∅, fun _ => univ, fun _ => MeasurableSet.univ, by simp⟩
  · rintro _ ⟨B, hB, rfl⟩
    exact MeasurableSpace.measurableSet_generateFrom
      ⟨univ, MeasurableSet.univ, {i}, fun _ => B, fun _ => hB, by simp⟩
  · rintro _ ⟨E, hE, S, B, hB, rfl⟩
    refine MeasurableSet.inter ((le_sup_left : 𝒢 ≤ nextPast 𝒢 A) _ hE) (Finset.measurableSet_biInter _ fun i _ => ?_)
    exact (le_sup_right : _ ≤ nextPast 𝒢 A) _ ((le_iSup (fun i => MeasurableSpace.comap (A i) inferInstance) i) _
      ⟨B i, hB i, rfl⟩)

theorem nextPast_le (h : 𝒢 ≤ mΩ) {A : ι → Ω → Layer} (hA : ∀ i, Measurable (A i)) : nextPast 𝒢 A ≤ mΩ :=
  sup_le h (iSup_le fun i => (hA i).comap_le)

omit mΩ in
theorem meas_nextPast (𝒢 : MeasurableSpace Ω) (A : ι → Ω → Layer) (i : ι) : Measurable[nextPast 𝒢 A] (A i) :=
  fun B hB => (le_sup_right : _ ≤ nextPast 𝒢 A) _
    ((le_iSup (fun i => MeasurableSpace.comap (A i) inferInstance) i) _ ⟨B, hB, rfl⟩)

variable {P : Measure Ω} {alive : ι → Set Ω} {D : ι → Ω → Window} {μ : ι → Ω → ℝ} {X : Ω → Fld U}
  {A : ι → Ω → Layer} {α β : ℝ}

/-- `A i` is the layer of the window `D i`, and empty when the window is absent. -/
structure Rec (X : Ω → Fld U) (alive : ι → Set Ω) (D : ι → Ω → Window) (μ : ι → Ω → ℝ) (α β : ℝ)
    (A : ι → Ω → Layer) : Prop where
  on : ∀ i, ∀ ω ∈ alive i, A i ω = twoValued (D i ω) (μ i ω) α β (restrictField (D i ω) (X ω))
  off : ∀ i, ∀ ω ∉ alive i, A i ω = emptyLayer
  meas : ∀ i, Measurable (A i)

/-- Data of the past are constant under the conditional kernel, all at once. -/
theorem frozen [Countable ι] [StandardBorelSpace Ω] [IsProbabilityMeasure P] (H : Past U 𝒢 alive D μ) :
    ∀ᵐ ω₀ ∂P, ∀ᵐ ω ∂condExpKernel P 𝒢 ω₀, ∀ i, (ω ∈ alive i ↔ ω₀ ∈ alive i) ∧ D i ω = D i ω₀ ∧ μ i ω = μ i ω₀ := by
  have h : ∀ᵐ ω₀ ∂P, ∀ i, ∀ᵐ ω ∂condExpKernel P 𝒢 ω₀,
      (ω ∈ alive i ↔ ω₀ ∈ alive i) ∧ D i ω = D i ω₀ ∧ μ i ω = μ i ω₀ := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [Lib.CondKernelAe.ae_ae_mem_iff (P := P) (H.malive i) (H.le _ (H.malive i)),
      frozen_window (P := P) H.le (H.mD i), frozen_real (P := P) H.le (H.mμ i)] with ω₀ h1 h2 h3
    filter_upwards [h1, h2, h3] with ω a b c using ⟨a, b, c⟩
  exact h.mono fun ω₀ h => ae_all_iff.2 h

/-- The identity under one conditional kernel. -/
theorem kernel_id {K : Measure Ω} [IsProbabilityMeasure K] (hX : Measurable X) (hU : ZBAdmissible U)
    (H : Past U 𝒢 alive D μ) (hA : Rec X alive D μ α β A) {ω₀ : Ω}
    (hf : ∀ᵐ ω ∂K, ∀ i, (ω ∈ alive i ↔ ω₀ ∈ alive i) ∧ D i ω = D i ω₀ ∧ μ i ω = μ i ω₀)
    (hK : ∀ m : ℕ, ∀ a : Fin m → ι, Function.Injective a → (∀ i, ω₀ ∈ alive (a i)) →
      (K.map X).map (restrictField (un fun i => D (a i) ω₀)) =
        gffLaw (un fun i => D (a i) ω₀) (pw (fun i => D (a i) ω₀) fun i => μ (a i) ω₀))
    (ht : ∀ i, ω₀ ∈ alive i → TwoValuedMap (D i ω₀) (μ i ω₀) α β (twoValued (D i ω₀) (μ i ω₀) α β))
    {m : ℕ} (p : Fin m → ι) (n : Fin m → ℕ) (hinj : Function.Injective fun k => (p k, n k))
    (φ : Fin m → Test U) (S : Finset ι) (hS : ∀ k, p k ∈ S) {B : ι → Set Layer} (hB : ∀ i, MeasurableSet (B i)) :
    let Z := {ω | ∀ k, ω ∈ alive (p k) ∧ tsupport (φ k) ⊆ points (cell (D (p k) ω) (A (p k) ω) (n k))}
    ∫ ω in (⋂ i ∈ S, A i ⁻¹' B i) ∩ Z, cis (∑ k, X ω (φ k)) ∂K =
      ∫ ω in (⋂ i ∈ S, A i ⁻¹' B i) ∩ Z, charGaussian (∑ k, (A (p k) ω).label (n k) * mass (φ k))
        (∑ k, greenCov (points (cell (D (p k) ω) (A (p k) ω) (n k))) (φ k) (φ k)) ∂K := by
  intro Z
  have null : (∀ᵐ ω ∂K, ω ∉ (⋂ i ∈ S, A i ⁻¹' B i) ∩ Z) →
      ∀ f g : Ω → ℂ, ∫ ω in (⋂ i ∈ S, A i ⁻¹' B i) ∩ Z, f ω ∂K = ∫ ω in (⋂ i ∈ S, A i ⁻¹' B i) ∩ Z, g ω ∂K :=
    fun h f g => by
      rw [setIntegral_measure_zero _ (measure_eq_zero_iff_ae_notMem.2 h),
        setIntegral_measure_zero _ (measure_eq_zero_iff_ae_notMem.2 h)]
  by_cases hp : ∀ k, ω₀ ∈ alive (p k)
  swap
  · refine null (hf.mono fun ω h hω => hp fun k => (h (p k)).1.1 (hω.2 k).1) _ _
  by_cases he : ∀ i ∈ S, ω₀ ∉ alive i → emptyLayer ∈ B i
  swap
  · push Not at he
    obtain ⟨i, hi, h1, h2⟩ := he
    refine null (hf.mono fun ω h hω => h2 ?_) _ _
    have h3 : A i ω ∈ B i := mem_iInter₂.1 hω.1 i hi
    rwa [hA.off i ω fun hc => h1 ((h i).1.1 hc)] at h3
  set S' : Finset ι := S.filter fun i => ω₀ ∈ alive i with hS'
  let e := S'.equivFin
  let a : Fin S'.card → ι := fun l => (e.symm l : ι)
  have ha : Function.Injective a := fun x y h => e.symm.injective (Subtype.ext h)
  have hal : ∀ l, ω₀ ∈ alive (a l) := fun l => (Finset.mem_filter.1 (e.symm l).2).2
  have hpS : ∀ k, p k ∈ S' := fun k => Finset.mem_filter.2 ⟨hS k, hp k⟩
  let j : Fin m → Fin S'.card := fun k => e ⟨p k, hpS k⟩
  have hj : ∀ k, a (j k) = p k := fun k => by
    show ((e.symm (e ⟨p k, hpS k⟩) : S') : ι) = p k
    rw [e.symm_apply_apply]
  have hd : Disj fun l => D (a l) ω₀ := fun x y hxy => H.disj _ _ (ha.ne hxy) ω₀ ⟨hal x, hal y⟩
  have hle : (un fun l => D (a l) ω₀) ≤ U := iSup_le fun l => H.sub _ _
  have hc := core (K := K) hX hU hd hle (hK _ a ha hal) (fun l => ht (a l) (hal l)) φ j n
    (fun x y h => hinj (by
      have h1 := congrArg a (congrArg Prod.fst h)
      have h2 := congrArg Prod.snd h
      simp only [hj] at h1
      exact Prod.ext h1 h2)) fun l => hB (a l)
  have hL : ∀ᵐ ω ∂K, ∀ l, A (a l) ω = twoValued (D (a l) ω₀) (μ (a l) ω₀) α β (restrictField (D (a l) ω₀) (X ω)) :=
    hf.mono fun ω h l => by
      rw [hA.on _ _ ((h (a l)).1.2 (hal l)), (h (a l)).2.1, (h (a l)).2.2]
  set S₀ := {ω | (∀ l, twoValued (D (a l) ω₀) (μ (a l) ω₀) α β (restrictField (D (a l) ω₀) (X ω)) ∈ B (a l)) ∧
    ∀ k, tsupport (φ k) ⊆ points (cell (D (a (j k)) ω₀)
      (twoValued (D (a (j k)) ω₀) (μ (a (j k)) ω₀) α β (restrictField (D (a (j k)) ω₀) (X ω))) (n k))}
  have hset : ((⋂ i ∈ S, A i ⁻¹' B i) ∩ Z : Set Ω) =ᵐ[K] S₀ := by
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [hf, hL] with ω h h'
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun l => ?_, fun k => ?_⟩
      · rw [← h' l]
        exact mem_iInter₂.1 h1 (a l) (Finset.mem_filter.1 (e.symm l).2).1
      · rw [← h' (j k), hj k, ← (h (p k)).2.1]
        exact (h2 k).2
    · rintro ⟨h1, h2⟩
      refine ⟨mem_iInter₂.2 fun i hi => ?_, fun k => ⟨(h (p k)).1.2 (hp k), ?_⟩⟩
      · by_cases hia : ω₀ ∈ alive i
        · have hiS : i ∈ S' := Finset.mem_filter.2 ⟨hi, hia⟩
          have h3 := h1 (e ⟨i, hiS⟩)
          have h4 : a (e ⟨i, hiS⟩) = i := by
            show ((e.symm (e ⟨i, hiS⟩) : S') : ι) = i
            rw [e.symm_apply_apply]
          rw [← h', h4] at h3
          exact h3
        · show A i ω ∈ B i
          rw [hA.off i ω fun hc => hia ((h i).1.1 hc)]
          exact he i hi hia
      · have h3 := h2 k
        rw [← h' (j k), hj k, ← (h (p k)).2.1] at h3
        exact h3
  rw [setIntegral_congr_set hset, setIntegral_congr_set hset]
  refine hc.trans (integral_congr_ae (ae_restrict_of_ae ?_))
  filter_upwards [hf, hL] with ω h h'
  have h1 : ∀ k, twoValued (D (a (j k)) ω₀) (μ (a (j k)) ω₀) α β (restrictField (D (a (j k)) ω₀) (X ω)) = A (p k) ω :=
    fun k => by rw [← h' (j k), hj k]
  have h2 : ∀ k, D (a (j k)) ω₀ = D (p k) ω := fun k => by rw [hj k, (h (p k)).2.1]
  simp only [h1, h2]

end CriticalFK.P211
