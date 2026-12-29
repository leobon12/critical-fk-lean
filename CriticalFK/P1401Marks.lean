import CriticalFK.P1401Cond
import CriticalFK.P577Plan
import CriticalFK.P1447

/-! P1401: products of marked steps with their fillings, and the conditional law of such a list
given its raw increments. Slices of a list are conditionally independent of the rest. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal
namespace CriticalFK.P1401
open I01 P577

abbrev Content := F14.Step × S08.Filling

/-- Atom of the marked move with its complete filling. -/
def atom (x : Content) : ℝ≥0∞ :=
  S20.markedMass x.1 * if x.2.1 = x.1.child then P1447.crit x.2 else 0

theorem atom_eq (x : Content) : S20.markedContentLaw {x} = atom x := by
  obtain ⟨a,q,D⟩ := x
  unfold S20.markedContentLaw
  rw [Measure.sum_apply _ (measurableSet_singleton _), tsum_eq_single a]
  · rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton _)]
    unfold atom
    congr 1
    dsimp only
    split_ifs with h
    · subst h
      unfold P1447.crit
      congr 1
      ext E; simp
    · convert measure_empty (μ := S03.criticalDisk a.child)
      refine eq_empty_of_forall_notMem fun E hE => h ?_
      exact (congrArg (fun y : Content => y.2.1) (hE : (a,(⟨a.child,E⟩ : S08.Filling)) = _)).symm
  · intro b hb
    rw [Measure.smul_apply, smul_eq_mul, Measure.map_apply (measurable_of_countable _)
      (measurableSet_singleton _)]
    convert mul_zero _
    convert measure_empty (μ := S03.criticalDisk b.child)
    exact eq_empty_of_forall_notMem fun E hE => hb (congrArg Prod.fst hE)

def atoms (L : List Content) : ℝ≥0∞ := (L.map atom).prod
def prim (L : List Content) : List S08.RawMove := L.map fun x => S08.forgetStep x.1

theorem atoms_append (L L' : List Content) : atoms (L ++ L') = atoms L * atoms L' := by
  simp [atoms]
theorem prim_append (L L' : List Content) : prim (L ++ L') = prim L ++ prim L' := by
  simp [prim]
theorem prim_length (L : List Content) : (prim L).length = L.length := by simp [prim]

/-- Total weight of a set of lists. -/
def weight (E : Set (List Content)) : ℝ≥0∞ := ∑' L, E.indicator atoms L

theorem ind (p : List Content → Prop) (L : List Content) :
    {L | p L}.indicator atoms L = if p L then atoms L else 0 := by
  simp only [indicator, mem_ofPred_eq]

theorem weight_split {v₁ v₂ : List S08.RawMove} (A : List Content) (E : Set (List Content)) :
    weight {L | prim L = v₁ ++ v₂ ∧ L.take v₁.length = A ∧ L.drop v₁.length ∈ E} =
      (if prim A = v₁ then atoms A else 0) * weight {B | prim B = v₂ ∧ B ∈ E} := by
  have key : ∀ L, (prim L = v₁ ++ v₂ ∧ L.take v₁.length = A ∧ L.drop v₁.length ∈ E) ↔
      prim A = v₁ ∧ ∃ B, L = A ++ B ∧ prim B = v₂ ∧ B ∈ E := by
    intro L
    constructor
    · rintro ⟨h1,rfl,h3⟩
      have h4 : prim (L.take v₁.length) ++ prim (L.drop v₁.length) = v₁ ++ v₂ := by
        rw [← prim_append, List.take_append_drop, h1]
      have hl := congrArg List.length h1
      rw [prim_length, List.length_append] at hl
      obtain ⟨h5,h6⟩ := List.append_inj h4 (by rw [prim_length, List.length_take]; omega)
      exact ⟨h5,_,(List.take_append_drop _ _).symm,h6,h3⟩
    · rintro ⟨h1,B,rfl,h2,h3⟩
      have hl : v₁.length = A.length := by rw [← h1, prim_length]
      refine ⟨by rw [prim_append, h1, h2], ?_, ?_⟩ <;> simp [hl, h3]
  unfold weight
  split_ifs with hA
  · rw [← ENNReal.tsum_mul_left]
    have hinj : Function.Injective fun B : List Content => A ++ B := fun _ _ h =>
      List.append_cancel_left h
    rw [← hinj.tsum_eq]
    · refine tsum_congr fun B => ?_
      rw [ind, ind]
      by_cases hB : prim B = v₂ ∧ B ∈ E
      · rw [ite_eq_left ((key _).2 ⟨hA,B,rfl,hB⟩), ite_eq_left hB, atoms_append]
      · rw [ite_eq_right, ite_eq_right hB, mul_zero]
        intro h
        obtain ⟨-,B',h1,h2⟩ := (key _).1 h
        exact hB (List.append_cancel_left h1 ▸ h2)
    · intro L hL
      by_contra hc
      refine hL ((ind _ _).trans (ite_eq_right fun h => hc ?_))
      obtain ⟨-,B,h1,-⟩ := (key _).1 h
      exact ⟨B,h1.symm⟩
  · rw [zero_mul]
    refine ENNReal.tsum_eq_zero.2 fun L => ?_
    rw [ind]
    exact ite_eq_right fun h => hA ((key _).1 h).1

/-- The weight of the lists with raw word `v`. -/
def raws (v : List S08.RawMove) : ℝ≥0∞ := weight {L | prim L = v}

theorem raws_append (v₁ v₂ : List S08.RawMove) : raws (v₁ ++ v₂) = raws v₁ * raws v₂ := by
  have h : raws (v₁ ++ v₂) = ∑' A, weight {L | prim L = v₁ ++ v₂ ∧ L.take v₁.length = A ∧
      L.drop v₁.length ∈ (univ : Set (List Content))} := by
    unfold raws weight
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun L => ?_
    rw [tsum_eq_single (L.take v₁.length)]
    · simp [indicator]
    · intro A hA
      exact indicator_of_notMem (fun h => hA h.2.1.symm) _
  rw [h, tsum_congr fun A => weight_split A univ, ENNReal.tsum_mul_right]
  simp only [mem_univ, and_true]
  congr 1
  exact tsum_congr fun A => by rw [ind]; congr

/-- The iid blocks of the reference, as a weight. -/
theorem pi_weight (n : ℕ) (E : Set (List Content)) :
    (Measure.pi fun _ : Fin n => S20.markedContentLaw) {w | List.ofFn w ∈ E} =
      weight {L | L.length = n ∧ L ∈ E} := by
  have := P397.markedContent_probability
  rw [← Measure.tsum_indicator_apply_singleton _ _ .of_discrete]
  unfold weight
  have hinj : Function.Injective (List.ofFn : (Fin n → Content) → List Content) :=
    List.ofFn_injective
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun w => ?_
    have h1 : (Measure.pi fun _ : Fin n => S20.markedContentLaw) {w} = atoms (List.ofFn w) := by
      rw [Measure.pi_singleton, atoms, List.map_ofFn, List.prod_ofFn]
      exact Finset.prod_congr rfl fun i _ => atom_eq _
    simp only [indicator, mem_ofPred_eq, List.length_ofFn, true_and, h1]
  · intro L hL
    by_contra hc
    refine hL (indicator_of_notMem (fun h => hc ?_) _)
    obtain ⟨rfl,-⟩ := h
    exact ⟨L.get,List.ofFn_get L⟩

theorem raws_le (v : List S08.RawMove) : raws v ≤ 1 := by
  have := P397.markedContent_probability
  have h := pi_weight v.length {L | prim L = v}
  have e : {L : List Content | L.length = v.length ∧ L ∈ {L | prim L = v}} = {L | prim L = v} := by
    ext L
    exact ⟨fun h => h.2, fun h => ⟨by rw [← prim_length, show prim L = v from h],h⟩⟩
  rw [e] at h
  unfold raws
  rw [← h]
  exact prob_le_one

/-- Conditional atom of a list, given its raw word. -/
def given (v : List S08.RawMove) (L : List Content) : ℝ≥0∞ :=
  if prim L = v then atoms L / raws v else 0

theorem given_mul (v : List S08.RawMove) (L : List Content) (h : prim L = v) :
    atoms L = raws v * given v L := by
  unfold given
  rw [ite_eq_left h]
  by_cases h0 : raws v = 0
  · have h1 : atoms L = 0 := by
      have := ENNReal.tsum_eq_zero.1 h0 L
      rwa [indicator_of_mem (show L ∈ {L | prim L = v} from h)] at this
    rw [h1, h0, zero_mul]
  · exact (ENNReal.mul_div_cancel h0 ((raws_le v).trans_lt ENNReal.one_lt_top).ne).symm

theorem given_sum {v : List S08.RawMove} (h : raws v ≠ 0) : ∑' L, given v L = 1 := by
  have h1 : ∀ L, given v L = {L | prim L = v}.indicator atoms L * (raws v)⁻¹ := fun L => by
    unfold given
    by_cases hL : prim L = v
    · rw [ite_eq_left hL, indicator_of_mem (show L ∈ {L | prim L = v} from hL), div_eq_mul_inv]
    · rw [ite_eq_right hL, indicator_of_notMem (show L ∉ {L | prim L = v} from hL), zero_mul]
  simp only [h1]
  rw [ENNReal.tsum_mul_right]
  exact ENNReal.mul_inv_cancel h ((raws_le v).trans_lt ENNReal.one_lt_top).ne

/-- A slice, given the raw word and the marked steps before it. -/
theorem weight_slice (v : List S08.RawMove) (a n : ℕ) (A B : List Content) (ha : a ≤ v.length) :
    weight {L | prim L = v ∧ L.take a = A ∧ (L.drop a).take n = B} =
      weight {L | prim L = v ∧ L.take a = A} * given ((v.drop a).take n) B := by
  obtain ⟨v₁,v₂,rfl,rfl⟩ : ∃ v₁ v₂, v = v₁ ++ v₂ ∧ a = v₁.length :=
    ⟨v.take a, v.drop a, (List.take_append_drop _ _).symm, by simp [ha]⟩
  obtain ⟨w₁,w₂,rfl,hw⟩ : ∃ w₁ w₂, v₂ = w₁ ++ w₂ ∧ w₁ = v₂.take n :=
    ⟨v₂.take n, v₂.drop n, (List.take_append_drop _ _).symm, rfl⟩
  have h1 := weight_split (v₁ := v₁) (v₂ := w₁ ++ w₂) A {B' | B'.take n = B}
  have h2 := weight_split (v₁ := v₁) (v₂ := w₁ ++ w₂) A univ
  simp only [mem_ofPred_eq, mem_univ, and_true] at h1 h2
  rw [h1, h2, mul_assoc]
  congr 1
  have h3 : ((v₁ ++ (w₁ ++ w₂)).drop v₁.length).take n = w₁ := by
    rw [List.drop_left]; exact hw.symm
  rw [h3]
  have h4 : {B' | prim B' = w₁ ++ w₂ ∧ B'.take n = B} =
      {B' | prim B' = w₁ ++ w₂ ∧ B'.take w₁.length = B ∧
        B'.drop w₁.length ∈ (univ : Set (List Content))} := by
    ext B'
    simp only [mem_ofPred_eq, mem_univ, and_true]
    refine and_congr_right fun h => ?_
    have h5 : B'.length = (w₁ ++ w₂).length := by rw [← h, prim_length]
    have h6 : B'.take w₁.length = B'.take n := by
      rw [hw, List.length_take, ← h5, ← List.take_take, List.take_length]
    rw [h6]
  rw [h4, weight_split]
  simp only [mem_univ, and_true]
  have h7 : weight {B' | prim B' = w₁ ++ w₂} = raws w₁ * raws w₂ := raws_append _ _
  rw [h7]
  by_cases hB : prim B = w₁
  · rw [ite_eq_left hB, given_mul w₁ B hB]
    change _ * raws w₂ = _
    ring
  · rw [ite_eq_right hB, given, ite_eq_right hB, zero_mul, mul_zero]

end CriticalFK.P1401
