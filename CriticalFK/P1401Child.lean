import CriticalFK.P1401Run
import CriticalFK.P1449

/-! P1401: a window of a run is fresh given its past, first in an isolated child, then in the
actual sample, where the past may also contain all other children with their coins. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1401
open I01 F14 S19 P573 P574

section Local
open P1447
variable {d q : ℕ} {seed : ℕ → Option ℕ}

/-- The run exists, has raw word `v`, and its marked steps satisfy `p`. -/
def RunIs (r : Option HelperRun) (v : List S08.RawMove) (p : List Content → Prop) : Prop :=
  ∃ L, r.map (fun r => r.trace.steps) = some L ∧ prim L = v ∧ p L

theorem run_weight {k : ℕ} (hk : k < 2*d) {x₀ : LocalSample} (h₀ : x₀.1.1 = q)
    (v : List S08.RawMove) : ∃ c : ℝ≥0∞, ∀ p : List Content → Prop,
    localLaw d q {x | Agree seed k x₀ x ∧ RunIs (localRun x seed k) v p} =
      c * weight {L | prim L = v ∧ p L} := by
  cases hr₀ : localRun x₀ seed k with
  | none =>
    refine ⟨0, fun p => ?_⟩
    rw [zero_mul]
    convert measure_empty (μ := localLaw d q)
    refine eq_empty_of_forall_notMem ?_
    rintro x ⟨hx,L,hL,-⟩
    have h := agree_run hx
    rw [hr₀, Option.map_none, Option.map_eq_none_iff] at h
    rw [h] at hL
    cases hL
  | some r₀ =>
    refine ⟨localLaw d q {x | Agree seed k x₀ x} *
      ratio r₀.filling.1 (segmentBudget r₀.filling.1) r₀.filling.1 v, fun p => ?_⟩
    have hE : {x | Agree seed k x₀ x ∧ RunIs (localRun x seed k) v p} =
        ⋃ L, {x | (prim L = v ∧ p L) ∧ Agree seed k x₀ x ∧
          (localRun x seed k).map (fun r => r.trace.steps) = some L} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, RunIs]
      constructor
      · rintro ⟨h1,L,h2,h3⟩; exact ⟨L,h3,h1,h2⟩
      · rintro ⟨L,h3,h1,h2⟩; exact ⟨h1,L,h2,h3⟩
    rw [hE, measure_iUnion ?_ fun _ => .of_discrete, weight, ← ENNReal.tsum_mul_left]
    · refine tsum_congr fun L => ?_
      rw [ind]
      by_cases h : prim L = v ∧ p L
      · simp only [h, and_self, true_and, ite_true]
        rw [run_atoms hk h₀ hr₀ L, h.1, mul_assoc]
      · simp [h]
    · intro L L' hL
      rw [Function.onFun, Set.disjoint_left]
      exact fun x h1 h2 => hL (Option.some.inj (h1.2.2.symm.trans h2.2.2))

theorem local_slice {k : ℕ} (hk : k < 2*d) (e : ℕ → Option Word)
    (v : List S08.RawMove) (a n : ℕ) (ha : a ≤ v.length) (A B : List Content) :
    localLaw d q {x | (∀ i < k, word seed x i = e i) ∧
        RunIs (localRun x seed k) v fun L => L.take a = A ∧ (L.drop a).take n = B} =
      localLaw d q {x | (∀ i < k, word seed x i = e i) ∧
        RunIs (localRun x seed k) v fun L => L.take a = A} * given ((v.drop a).take n) B := by
  have hae : ∀ᵐ x ∂ localLaw d q, x.1.1 = q := law_perimeter d q
  by_cases he : ∃ x₀ : LocalSample, x₀.1.1 = q ∧ ∀ i < k, word seed x₀ i = e i
  · obtain ⟨x₀,h₀,h₁⟩ := he
    have key : ∀ p, localLaw d q {x | (∀ i < k, word seed x i = e i) ∧
        RunIs (localRun x seed k) v p} =
        localLaw d q {x | Agree seed k x₀ x ∧ RunIs (localRun x seed k) v p} := fun p => by
      refine measure_congr ?_
      filter_upwards [hae] with x hx
      refine propext (and_congr_left fun _ => ?_)
      exact ⟨fun h => ⟨hx.trans h₀.symm, fun i hi => (h i hi).trans (h₁ i hi).symm⟩,
        fun h i hi => (h.2 i hi).trans (h₁ i hi)⟩
    obtain ⟨c,hc⟩ := run_weight (seed := seed) hk h₀ v
    rw [key, key, hc, hc, weight_slice v a n A B ha, mul_assoc]
  · have h0 : ∀ p, localLaw d q {x | (∀ i < k, word seed x i = e i) ∧
        RunIs (localRun x seed k) v p} = 0 := fun p => by
      refine measure_mono_null (fun x hx => ?_) hae
      exact fun hq => he ⟨x,hq,hx.1⟩
    rw [h0, h0, zero_mul]

end Local

/-! ### The actual sample -/

section Actual
open P1449
variable {d p : ℕ}

/-- What is read outside child `u`: the perimeter, all marked steps, the other detached
fillings, and the coins of the other children which their runs can read. -/
def OuterSame (d u : ℕ) (x₀ x : HelperSample) : Prop :=
  P1449.Outside u x₀.trace x.trace ∧
  ∀ v < x₀.trace.steps.length, v ≠ u → ∀ i < 2*d, ∀ j < loops (x₀.trace.fillingAt v),
    (runTape x₀ d v i).coins[j]?.getD false = (runTape x d v i).coins[j]?.getD false

lemma other_filling {u : ℕ} {T T' : SegmentTrace} (h : P1449.Outside u T T') {v : ℕ}
    (hu : v ≠ u) : T.steps[v]? = T'.steps[v]? := by
  rcases lt_or_gt_of_ne hu with h1 | h1
  · have := congrArg (fun l : List (Step × S08.Filling) => l[v]?) h.2.2
    simpa [List.getElem?_eraseIdx, h1] using this
  · have := congrArg (fun l : List (Step × S08.Filling) => l[v-1]?) h.2.2
    have h2 : ¬ v - 1 < u := by omega
    have h3 : v - 1 + 1 = v := by omega
    simpa [List.getElem?_eraseIdx, h2, h3] using this

lemma other_fillingAt {u : ℕ} {T T' : SegmentTrace} (h : P1449.Outside u T T') {v : ℕ}
    (hv : v < T.steps.length) (hu : v ≠ u) : T.fillingAt v = T'.fillingAt v := by
  have h1 := other_filling h hu
  unfold SegmentTrace.fillingAt
  rw [← h1, List.getElem?_eq_getElem hv]
  rfl

lemma same_child {u : ℕ} {x : HelperSample} {z : FiniteBalancedSample}
    (h : P1449.Outside u x.trace (balancedTrace z.code)) (v : ℕ) :
    (x.trace.fillingAt v).1 = ((balancedTrace z.code).fillingAt v).1 := by
  refine P587.child_eq (x := x) (x' := ⟨z,[]⟩) ?_ ?_ v
  · exact (main_perimeter x.main).symm.trans (h.1.trans (main_perimeter z))
  · exact (P587.steps_word x).symm.trans (h.2.1.trans (main_word z))

/-- The sites of the array which belong to the other children. -/
def OuterCoins (d u : ℕ) (x₀ : HelperSample) : Set Tapes :=
  {ω | ∀ v < x₀.trace.steps.length, v ≠ u → ∀ i < 2*d, ∀ j < loops (x₀.trace.fillingAt v),
    (runTape x₀ d v i).coins[j]?.getD false = (ω (v*(2*d)+i,false,j)).1}

lemma outer_iff {u : ℕ} (x₀ : HelperSample) (z : FiniteBalancedSample) (ω : Tapes) :
    OuterSame d u x₀ (withTapes d z ω) ↔
      P1449.Outside u x₀.trace (balancedTrace z.code) ∧ ω ∈ OuterCoins d u x₀ := by
  refine and_congr_right fun h => ?_
  refine forall_congr' fun v => forall_congr' fun hv => forall_congr' fun hu =>
    forall_congr' fun i => forall_congr' fun hi => forall_congr' fun j => forall_congr' fun hj => ?_
  have hl : x₀.trace.steps.length = z.word.length := by
    have h1 := congrArg List.length h.2.1
    have h2 := congrArg List.length (main_word z)
    simp only [List.length_map] at h1 h2
    exact h1.trans h2
  have h2 : loops (x₀.trace.fillingAt v) ≤ S03.diskLoops z.disk.1 := by
    rw [other_fillingAt h hv hu]; exact main_loops z v
  rw [main_tape z ω v (by omega) hi]
  dsimp only
  rw [coinsAt_get _ _ (hj.trans_le h2)]

def bound (x₀ : HelperSample) : ℕ :=
  (Finset.range x₀.trace.steps.length).sup fun v => loops (x₀.trace.fillingAt v)

def outerSites (d u : ℕ) (x₀ : HelperSample) : Finset Site :=
  ((Finset.range (x₀.trace.steps.length*(2*d))).filter fun s => ¬ (u*(2*d) ≤ s ∧ s < u*(2*d)+2*d))
    ×ˢ ({false} ×ˢ Finset.range (bound x₀))

lemma coins_measurable (u : ℕ) (x₀ : HelperSample) : MeasurableSet (OuterCoins d u x₀) := by
  unfold OuterCoins
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => ?_
  have hm : Measurable fun ω : Tapes => (ω (v*(2*d)+i,false,j)).1 := (measurable_pi_apply _).fst
  exact measurableSet_eq_fun measurable_const hm

lemma coins_dep (u : ℕ) (x₀ : HelperSample) :
    Dep (outerSites d u x₀ : Set Site) (OuterCoins d u x₀) := by
  intro ω ω' h
  refine forall_congr' fun v => forall_congr' fun hv => forall_congr' fun hu =>
    forall_congr' fun i => forall_congr' fun hi => forall_congr' fun j => forall_congr' fun hj => ?_
  rw [h (v*(2*d)+i,false,j)]
  simp only [outerSites, Finset.coe_product, mem_prod, Finset.mem_coe, Finset.mem_filter,
    Finset.mem_range, Finset.mem_singleton, true_and]
  refine ⟨⟨?_,?_⟩, hj.trans_le (Finset.le_sup (f := fun v => loops (x₀.trace.fillingAt v))
    (Finset.mem_range.2 hv))⟩
  · have := Nat.mul_le_mul_right (2*d) (Nat.succ_le_of_lt hv)
    rw [Nat.succ_mul] at this
    omega
  · rintro ⟨h1,h2⟩
    rcases lt_or_gt_of_ne hu with h3 | h3
    · have := Nat.mul_le_mul_right (2*d) (Nat.succ_le_of_lt h3)
      rw [Nat.succ_mul] at this; omega
    · have := Nat.mul_le_mul_right (2*d) (Nat.succ_le_of_lt h3)
      rw [Nat.succ_mul] at this; omega

def innerSites (d u : ℕ) (J : S08.Filling) : Finset Site :=
  Finset.Ico (u*(2*d)) (u*(2*d)+2*d) ×ˢ (Finset.univ ×ˢ Finset.range (loops J + localLength J))

lemma inner_dep (u : ℕ) (J : S08.Filling) (E : Set LocalSample) :
    Dep (innerSites d u J : Set Site) {ω | localWith d J (shift (u*(2*d)) ω) ∈ E} := by
  intro ω ω' h
  have : localWith d J (shift (u*(2*d)) ω) = localWith d J (shift (u*(2*d)) ω') := by
    unfold localWith coinsAt tailAt shift
    refine congrArg (Prod.mk J) (congrArg List.ofFn (funext fun i => ?_))
    have h1 : ∀ (b : Bool) (j : ℕ), j < loops J + localLength J →
        ω (u*(2*d)+i,b,j) = ω' (u*(2*d)+i,b,j) := fun b j hj => h _ (by
      simp [innerSites, hj])
    congr 1
    · exact congrArg List.ofFn (funext fun j => by rw [h1 false j (by omega)])
    · exact congrArg List.ofFn (funext fun j => by rw [h1 true j (by omega)])
  simp only [mem_ofPred_eq, this]

lemma sites_apart (u : ℕ) (x₀ : HelperSample) (J : S08.Filling) :
    Disjoint (outerSites d u x₀) (innerSites d u J) := by
  rw [Finset.disjoint_left]
  rintro ⟨s,b,j⟩ h1 h2
  simp only [outerSites, innerSites, Finset.mem_product, Finset.mem_filter, Finset.mem_Ico] at h1 h2
  exact h1.1.2 h2.1

/-- The outside is common; what is read in child `u` has the law of an isolated child. -/
theorem outer_transfer (hp : 0 < p) (u : ℕ) (x₀ : HelperSample) :
    ∃ c : ℝ≥0∞, ∀ (Q' : HelperSample → Prop) (Q : LocalSample → Prop),
      (∀ z ω, P1449.Outside u x₀.trace (balancedTrace z.code) →
        (Q' (withTapes d z ω) ↔ Q (child (d := d) z ω u))) →
      helperLaw d p {x | OuterSame d u x₀ x ∧ Q' x} =
        c * localLaw d (x₀.trace.fillingAt u).1 {x | Q x} := by
  let g : SegmentTrace → ℝ≥0∞ := fun T =>
    if P1449.Outside u x₀.trace T then tapeLaw (OuterCoins d u x₀) else 0
  refine ⟨∫⁻ z, g (balancedTrace z.code) ∂finiteBalancedLaw p, fun Q' Q hQ => ?_⟩
  have h1 : ∀ z, tapeLaw (withTapes d z ⁻¹' {x | OuterSame d u x₀ x ∧ Q' x}) =
      (fun T J => g T * localTapes d J {x | Q x}) (balancedTrace z.code)
        ((balancedTrace z.code).fillingAt u) := fun z => by
    dsimp only [g]
    by_cases hz : P1449.Outside u x₀.trace (balancedTrace z.code)
    · rw [ite_eq_left hz]
      have h2 : withTapes d z ⁻¹' {x | OuterSame d u x₀ x ∧ Q' x} = OuterCoins d u x₀ ∩
          {ω | localWith d ((balancedTrace z.code).fillingAt u) (shift (u*(2*d)) ω) ∈ {x | Q x}} := by
        ext ω
        simp only [mem_preimage, mem_ofPred_eq, mem_inter_iff, outer_iff, hz, true_and,
          hQ z ω hz]
        rfl
      have hm : Measurable fun ω => localWith d ((balancedTrace z.code).fillingAt u)
          (shift (u*(2*d)) ω) := (measurable_localWith _ _).comp (measurable_shift _)
      rw [h2, block_mul _ (sites_apart u x₀ _) (coins_measurable u x₀)
        (show MeasurableSet {ω | localWith d ((balancedTrace z.code).fillingAt u)
          (shift (u*(2*d)) ω) ∈ {x | Q x}} from hm .of_discrete) (coins_dep u x₀) (inner_dep u _ _), localTapes_eq,
        Measure.map_apply (measurable_localWith _ _) .of_discrete]
      congr 1
      conv_rhs => rw [← shift_law (u*(2*d))]
      rw [Measure.map_apply (measurable_shift _) (measurable_localWith _ _ .of_discrete)]
      rfl
    · rw [ite_eq_right hz, zero_mul]
      convert measure_empty (μ := tapeLaw)
      exact eq_empty_of_forall_notMem fun ω hω => hz ((outer_iff x₀ z ω).1 hω.1).1
  rw [helperLaw_apply]
  simp only [h1]
  rw [main_redraw p hp u (fun T J => g T * localTapes d J {x | Q x}) fun T T' J ho => ?_,
    ← lintegral_mul_const _ (measurable_of_countable _)]
  · refine lintegral_congr fun z => ?_
    unfold avg
    rw [lintegral_const_mul _ (measurable_of_countable _)]
    dsimp only [g]
    by_cases hz : P1449.Outside u x₀.trace (balancedTrace z.code)
    · congr 1
      rw [same_child hz]
      unfold localLaw
      rw [Measure.bind_apply .of_discrete (measurable_of_countable _).aemeasurable]
    · rw [ite_eq_right hz, zero_mul, zero_mul]
  · have : P1449.Outside u x₀.trace T ↔ P1449.Outside u x₀.trace T' :=
      ⟨fun h => ⟨h.1.trans ho.1,h.2.1.trans ho.2.1,h.2.2.trans ho.2.2⟩,
        fun h => ⟨h.1.trans ho.1.symm,h.2.1.trans ho.2.1.symm,h.2.2.trans ho.2.2.symm⟩⟩
    simp only [g, this]

end Actual
end CriticalFK.P1401
