import CriticalFK.P512Neg
import CriticalFK.P576Raw

/-! P512: two independent raw tapes as one tape, and the product of two references. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P512
open S08 P574 P576

/-- A product over two directions is the product of the two factors. -/
lemma pi_bool {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    (Measure.pi fun _ : Bool => μ).map (fun f => (f true, f false)) = μ.prod μ := by
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  rw [Measure.map_apply (by fun_prop) (hA.prod hB)]
  have : (fun f : Bool → X => (f true, f false)) ⁻¹' A ×ˢ B =
      Set.pi univ fun b => if b then A else B := by
    ext f; simp
    exact and_comm
  rw [this, Measure.pi_pi, Fintype.prod_bool]
  simp

def evens (x : ℕ → RawMove) (i : ℕ) : RawMove := x (2*i)
def odds (x : ℕ → RawMove) (i : ℕ) : RawMove := x (2*i+1)

lemma measurable_evens : Measurable evens := by unfold evens; fun_prop
lemma measurable_odds : Measurable odds := by unfold odds; fun_prop

lemma raw_two : raw.map (fun x => (evens x, odds x)) = raw.prod raw := by
  let e : Bool × ℕ → ℕ := fun q => if q.1 then 2*q.2 else 2*q.2+1
  have he : Function.Injective e := by
    rintro ⟨b,i⟩ ⟨b',i'⟩ h
    cases b <;> cases b' <;> simp [e] at h ⊢ <;> omega
  have h1 := iid_comp rho he
  have h2 : (iid rho (Bool × ℕ)).map (MeasurableEquiv.curry Bool ℕ RawMove) =
      Measure.pi fun _ : Bool => raw := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.infinitePi_map_curry (fun _ _ => rho)
  rw [← pi_bool raw, ← h2, ← h1, Measure.map_map (MeasurableEquiv.measurable _) (by fun_prop),
    Measure.map_map (by fun_prop) ((MeasurableEquiv.measurable _).comp (by fun_prop))]
  rfl

lemma evens_splice (b : List RawMove) {l : ℕ} (hb : b.length = 2*l) (y : ℕ → RawMove) :
    evens (splice b y) = splice (List.ofFn fun i : Fin l => b[2*i.val]'(by omega)) (evens y) := by
  funext i
  unfold evens splice
  by_cases h : i < l
  · have h1 : 2*i < b.length := by omega
    simp [h, h1]
  · have h1 : ¬ 2*i < b.length := by omega
    simp only [h1, List.length_ofFn, h, dite_false]
    congr 1; omega

lemma odds_splice (b : List RawMove) {l : ℕ} (hb : b.length = 2*l) (y : ℕ → RawMove) :
    odds (splice b y) = splice (List.ofFn fun i : Fin l => b[2*i.val+1]'(by omega)) (odds y) := by
  funext i
  unfold odds splice
  by_cases h : i < l
  · have h1 : 2*i+1 < b.length := by omega
    simp [h, h1]
  · have h1 : ¬ 2*i+1 < b.length := by omega
    simp only [h1, List.length_ofFn, h, dite_false]
    congr 1; omega

/-- Events of the pair of tapes. -/
def both (V : Set ((ℕ → RawMove) × (ℕ → RawMove))) : Set (ℕ → RawMove) :=
  {x | (evens x, odds x) ∈ V}

lemma measurable_both {V : Set ((ℕ → RawMove) × (ℕ → RawMove))} (hV : MeasurableSet V) :
    MeasurableSet (both V) := (measurable_evens.prodMk measurable_odds) hV

lemma both_dep {V : Set ((ℕ → RawMove) × (ℕ → RawMove))} {l : ℕ}
    (h : ∀ x x' y y' : ℕ → RawMove, (∀ i < l, x i = x' i) → (∀ i < l, y i = y' i) →
      ((x,y) ∈ V ↔ (x',y') ∈ V)) : Dep (Iio (2*l)) (both V) := fun x x' hx =>
  h _ _ _ _ (fun i hi => hx _ (by simp only [mem_Iio]; omega))
    (fun i hi => hx _ (by simp only [mem_Iio]; omega))

/-- A bound for all given first letters of both tapes. -/
lemma both_cond {V : Set ((ℕ → RawMove) × (ℕ → RawMove))} (hV : MeasurableSet V) {l : ℕ}
    {β : ℝ≥0∞} (h : ∀ b b' : List RawMove, b.length = l → b'.length = l →
      (raw.prod raw) {q | (splice b q.1, splice b' q.2) ∈ V} ≤ β) :
    CondBound (2*l) (both V) β := by
  intro b hb
  refine le_trans (le_of_eq ?_) (h (List.ofFn fun i : Fin l => b[2*i.val]'(by omega))
    (List.ofFn fun i : Fin l => b[2*i.val+1]'(by omega)) (by simp) (by simp))
  have hm : MeasurableSet {q : (ℕ → RawMove) × (ℕ → RawMove) |
      (splice (List.ofFn fun i : Fin l => b[2*i.val]'(by omega)) q.1,
        splice (List.ofFn fun i : Fin l => b[2*i.val+1]'(by omega)) q.2) ∈ V} :=
    (((measurable_splice _).comp measurable_fst).prodMk
      ((measurable_splice _).comp measurable_snd)) hV
  rw [← raw_two, Measure.map_apply (measurable_evens.prodMk measurable_odds) hm]
  congr 1
  ext y
  simp only [both, mem_preimage, mem_ofPred_eq, evens_splice b hb, odds_splice b hb]

/-! ### The reference of a pair -/

abbrev Half := Plane × VectorPath

/-- Reference of the future and of the past together. -/
def twoRef (κ : ℕ) : Measure (Half × Half) := (pairRef κ).prod (pairRef κ)

instance (κ : ℕ) : SigmaFinite (pairRef κ) := by unfold pairRef; infer_instance

/-- The four factors in the order positions, windows. -/
def sorted (q : (Plane × Plane) × (VectorPath × VectorPath)) : Half × Half :=
  ((q.1.1,q.2.1),(q.1.2,q.2.2))

lemma continuous_sorted : Continuous sorted := by unfold sorted; fun_prop

lemma sorted_law (μ : Measure VectorPath) [IsProbabilityMeasure μ] :
    (((volume : Measure Plane).prod (volume : Measure Plane)).prod (μ.prod μ)).map sorted =
      ((volume : Measure Plane).prod μ).prod ((volume : Measure Plane).prod μ) := by
  refine (Measure.prod_eq_generateFrom generateFrom_prod generateFrom_prod isPiSystem_prod
    isPiSystem_prod ((volume : Measure Plane).toFiniteSpanningSetsIn.prod
      μ.toFiniteSpanningSetsIn) ((volume : Measure Plane).toFiniteSpanningSetsIn.prod
      μ.toFiniteSpanningSetsIn) ?_).symm
  rintro _ ⟨A,hA,B,hB,rfl⟩ _ ⟨A',hA',B',hB',rfl⟩
  have hA : MeasurableSet A := hA
  have hB : MeasurableSet B := hB
  have hA' : MeasurableSet A' := hA'
  have hB' : MeasurableSet B' := hB'
  rw [Measure.map_apply continuous_sorted.measurable ((hA.prod hB).prod (hA'.prod hB'))]
  have : sorted ⁻¹' (A ×ˢ B) ×ˢ A' ×ˢ B' = (A ×ˢ A') ×ˢ (B ×ˢ B') := by
    ext q; simp only [sorted, mem_preimage, mem_prod]; tauto
  rw [this, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    Measure.prod_prod]
  ring

/-- Closed sets with bounded positions: the discrete references are asymptotically smaller. -/
lemma closed_bound_two (κ : ℕ) {D : Set (Half × Half)} (hD : IsClosed D) {B : Set (Plane × Plane)}
    (hB : MeasurableSet B) (hBv : volume B ≠ ∞) (hDB : ∀ q ∈ D, (q.1.1,q.2.1) ∈ B) {β : ℝ≥0∞}
    (h : twoRef κ D < β) :
    ∀ᶠ r in atTop, (((volume : Measure Plane).prod (winLaw κ r)).prod
      ((volume : Measure Plane).prod (winLaw κ r))) D ≤ β := by
  by_contra hc
  obtain ⟨u,hu,hub⟩ := exists_seq_forall_of_frequently (not_eventually.mp hc)
  set D' := sorted ⁻¹' D with hD'
  have hDc : IsClosed D' := hD.preimage continuous_sorted
  have e1 : ∀ r, (((volume : Measure Plane).prod (winLaw κ r)).prod
      ((volume : Measure Plane).prod (winLaw κ r))) D =
      ((volume : Measure (Plane × Plane)).prod ((winLaw κ r).prod (winLaw κ r))) D' := fun r => by
    rw [← sorted_law, Measure.map_apply continuous_sorted.measurable hD.measurableSet]; rfl
  have e2 : twoRef κ D =
      ((volume : Measure (Plane × Plane)).prod ((limLaw κ).prod (limLaw κ))) D' := by
    rw [twoRef, pairRef, ← sorted_law, Measure.map_apply continuous_sorted.measurable
      hD.measurableSet]; rfl
  have hs : ∀ x : Plane × Plane, IsClosed (Prod.mk x ⁻¹' D') := fun x => hDc.preimage (by fun_prop)
  have hw : Tendsto (fun n => (winP κ (u n)).prod (winP κ (u n))) atTop
      (𝓝 ((limP κ).prod (limP κ))) :=
    ((ProbabilityMeasure.continuous_prod (α := VectorPath) (β := VectorPath)).tendsto _).comp
      (((winLaw_tendsto κ).comp hu).prodMk_nhds ((winLaw_tendsto κ).comp hu))
  have h1 : limsup (fun n => ((volume : Measure (Plane × Plane)).prod
      ((winLaw κ (u n)).prod (winLaw κ (u n)))) D') atTop ≤ twoRef κ D := by
    rw [e2]
    simp only [Measure.prod_apply hDc.measurableSet]
    refine (limsup_lintegral_le (B.indicator 1) (fun n => measurable_measure_prodMk_left
      hDc.measurableSet) (fun n => Eventually.of_forall fun x => ?_) ?_).trans
      (lintegral_mono fun x => ?_)
    · by_cases hx : x ∈ B
      · rw [indicator_of_mem hx]; exact prob_le_one
      · have : Prod.mk x ⁻¹' D' = ∅ := eq_empty_of_forall_notMem fun w hw => hx (hDB _ hw)
        simp [this]
    · rw [lintegral_indicator_one hB]; exact hBv
    · exact ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hw (hs x)
  have h2 : β ≤ limsup (fun n => ((volume : Measure (Plane × Plane)).prod
      ((winLaw κ (u n)).prod (winLaw κ (u n)))) D') atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall fun n => by
      rw [← e1]; exact (not_le.mp (hub n)).le)
  exact absurd (h2.trans h1) (not_le.mpr h)

end CriticalFK.P512
