import CriticalFK.P966Geo
import CriticalFK.P966Cross

/-! P966: the sweeps of the first reference stage: the path lies in a fixed compact set, the detached perimeters are of the
order of the scale, with probability close to one. -/
noncomputable section
open Set MeasureTheory Filter Topology ProbabilityTheory
open scoped Classical ENNReal NNReal BigOperators
namespace CriticalFK.P966
open I01 S08

/-! ### The raw moves of decorated steps -/

theorem deco_fst (a : RawMove) : ∑' d : StepDecoration, decoMass (a, d) = ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde a) := by
  simp only [decoMass]
  rw [ENNReal.tsum_mul_left]
  by_cases h : 0 < moveWeight S03.cStar S03.f S03.gTilde a
  · rw [P529.ReferenceDecorationNormalization_of a h, mul_one]
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt h), zero_mul]

theorem deco_map : decoLaw.map Prod.fst = P574.rho := by
  refine Measure.ext_of_singleton fun a => ?_
  rw [Measure.map_apply measurable_fst (measurableSet_singleton a), decoLaw, atomic_apply, P161.rawMove_singleton,
    ENNReal.tsum_prod', tsum_eq_single a fun b hb => ?_]
  · rw [← deco_fst]
    exact tsum_congr fun d => indicator_of_mem (show (a, d) ∈ Prod.fst ⁻¹' {a} from rfl) _
  · exact ENNReal.tsum_eq_zero.2 fun d => indicator_of_notMem (show (b, d) ∉ Prod.fst ⁻¹' {a} from hb) _

theorem deco_seq : (P574.iid decoLaw ℕ).map (fun x k => (x k).1) = P574.raw := by
  have := Measure.infinitePi_map_pi (fun _ : ℕ => decoLaw) (f := fun _ x => x.1) (fun _ => measurable_fst)
  refine this.trans ?_
  simp only [deco_map]
  rfl

/-! ### Steps with a short ring and a long child -/

/-- The decoration of a step fits the step. -/
def Proper (z : DecoStep) : Prop := forgetStep z.2.1 = z.1 ∧ z.2.2.1 = z.2.1.child

theorem improper_null : decoLaw {z | ¬ Proper z} = 0 := by
  rw [decoLaw, atomic_apply]
  refine ENNReal.tsum_eq_zero.2 fun z => ?_
  by_cases h : Proper z
  · exact indicator_of_notMem (show z ∉ {z | ¬ Proper z} from not_not.2 h) _
  · rw [indicator_of_mem (show z ∈ {z | ¬ Proper z} from h)]
    unfold decoMass stepDecorationMass S13.terminalAtomMass
    split_ifs with h1 h2
    · exact absurd ⟨h1, (Option.some.inj h2).symm⟩ h
    · simp
    · simp

/-- The mass of all decorations of one step. -/
theorem step_mass (st : F14.Step) : ∑' a : RawMove, ∑' D : Filling, decoMass (a, (st, D)) ≤ ENNReal.ofReal (markedWeight st) := by
  have h1 : ∑' D : Filling, S13.terminalAtomMass (some st.child) D = 1 := P529.terminal_mass_sum _
  rw [tsum_eq_single (forgetStep st) fun a ha => ENNReal.tsum_eq_zero.2 fun D => by
    simp [decoMass, stepDecorationMass, Ne.symm ha]]
  calc _ = ∑' D : Filling, (ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde (forgetStep st)) *
        (ENNReal.ofReal (markedWeight st) / ENNReal.ofReal (moveWeight S03.cStar S03.f S03.gTilde (forgetStep st)))) *
          S13.terminalAtomMass (some st.child) D := tsum_congr fun D => by
        simp [decoMass, stepDecorationMass, mul_assoc]
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, h1, mul_one]
        exact ENNReal.mul_div_le

/-- Faces with at most `L` runs whose sum exceeds `3 L`. -/
def Odd (L : ℕ) : Set F14.Step := {st | ∃ s runs, st = .face s runs ∧ runs.length ≤ L ∧ 3 * L < runs.sum}

/-- A summable comparison letter. -/
def heavy (n : ℕ) : ℝ := (1 / 3) * (2 / 3) ^ n

theorem heavy_sum : ∑' n, ENNReal.ofReal (heavy n) = 1 := by
  have h : HasSum heavy 1 := by
    have := (hasSum_geometric_of_lt_one (show (0 : ℝ) ≤ 2 / 3 by norm_num) (by norm_num)).mul_left (1 / 3)
    rwa [show (1 / 3 : ℝ) * (1 - 2 / 3)⁻¹ = 1 by norm_num] at this
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by unfold heavy; positivity) h.summable, h.tsum_eq, ENNReal.ofReal_one]

theorem heavy_prod (r : List ℕ) : (r.map fun n => ENNReal.ofReal (heavy n)).prod =
    ENNReal.ofReal ((1 / 3) ^ r.length * (2 / 3) ^ r.sum) := by
  induction r with
  | nil => simp
  | cons a r ih =>
    rw [List.map_cons, List.prod_cons, ih, ← ENNReal.ofReal_mul (by unfold heavy; positivity)]
    congr 1; simp only [heavy, List.length_cons, List.sum_cons]; ring

theorem run_heavy {L : ℕ} {r : List ℕ} (h1 : r.length ≤ L) (h2 : 3 * L < r.sum) :
    (1 / 2 : ℝ) ^ (r.length + r.sum) ≤ (81 / 128) ^ L * ((1 / 3) ^ r.length * (2 / 3) ^ r.sum) := by
  have e1 : (1 / 2 : ℝ) ^ r.length = (3 / 2) ^ r.length * (1 / 3) ^ r.length := by rw [← mul_pow]; norm_num
  have e2 : (1 / 2 : ℝ) ^ r.sum = (3 / 4) ^ r.sum * (2 / 3) ^ r.sum := by rw [← mul_pow]; norm_num
  have e3 : (3 / 2 : ℝ) ^ r.length ≤ (3 / 2) ^ L := pow_le_pow_right₀ (by norm_num) h1
  have e4 : (3 / 4 : ℝ) ^ r.sum ≤ (3 / 4) ^ (3 * L) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h2.le
  have e5 : (81 / 128 : ℝ) ^ L = (3 / 2) ^ L * (3 / 4) ^ (3 * L) := by rw [pow_mul, ← mul_pow]; norm_num
  rw [pow_add, e1, e2, e5]
  calc _ = ((3 / 2 : ℝ) ^ r.length * (3 / 4) ^ r.sum) * ((1 / 3) ^ r.length * (2 / 3) ^ r.sum) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul e3 e4 (by positivity) (by positivity)) (by positivity)

theorem short_sum (L : ℕ) : ∑' r : List ℕ, (if r.length ≤ L then (r.map fun n => ENNReal.ofReal (heavy n)).prod else 0) =
    ((L + 1 : ℕ) : ℝ≥0∞) := by
  have h : ∀ r : List ℕ, (if r.length ≤ L then (r.map fun n => ENNReal.ofReal (heavy n)).prod else 0) =
      ∑ n ∈ Finset.range (L + 1), S13.rawWordMass (fun n => ENNReal.ofReal (heavy n)) n r := by
    intro r
    simp only [S13.rawWordMass]
    rw [Finset.sum_ite_eq (Finset.range (L + 1)) r.length]
    simp
  simp only [h]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  simp [P309.rawWordMass_sum _ heavy_sum]

theorem odd_law (L : ℕ) : decoLaw {z | z.2.1 ∈ Odd L} ≤ ∑' st, (Odd L).indicator (fun st => ENNReal.ofReal (markedWeight st)) st := by
  rw [decoLaw, atomic_apply, ENNReal.tsum_prod']
  have h0 : ∀ a : RawMove, ∑' d : StepDecoration, {z : DecoStep | z.2.1 ∈ Odd L}.indicator decoMass (a, d) =
      ∑' st : F14.Step, ∑' D : Filling, {z : DecoStep | z.2.1 ∈ Odd L}.indicator decoMass (a, (st, D)) := fun a =>
    ENNReal.tsum_prod' (f := fun d : StepDecoration => {z : DecoStep | z.2.1 ∈ Odd L}.indicator decoMass (a, d))
  rw [tsum_congr h0, ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun st => ?_
  by_cases h : st ∈ Odd L
  · rw [indicator_of_mem h]
    refine le_trans (le_of_eq ?_) (step_mass st)
    exact tsum_congr fun a => tsum_congr fun D => indicator_of_mem (show (a, (st, D)) ∈ {z : DecoStep | z.2.1 ∈ Odd L} from h) _
  · rw [indicator_of_notMem h]
    refine le_of_eq (ENNReal.tsum_eq_zero.2 fun a => ENNReal.tsum_eq_zero.2 fun D => ?_)
    exact indicator_of_notMem (show (a, (st, D)) ∉ {z : DecoStep | z.2.1 ∈ Odd L} from h) _

theorem face_bound {C : ℝ} (hC : ∀ p, S03.f p ≤ C) (L : ℕ) (s : F14.Side) (r : List ℕ) :
    (Odd L).indicator (fun st => ENNReal.ofReal (markedWeight st)) (.face s r) ≤
      ENNReal.ofReal ((S03.cStar⁻¹ ^ 2 + 1) * C * (81 / 128) ^ L) *
        (if r.length ≤ L then (r.map fun n => ENNReal.ofReal (heavy n)).prod else 0) := by
  have hc0 : 0 ≤ S03.cStar⁻¹ ^ 2 := by positivity
  have hC0 : 0 < C := (P494.disk_bounds.1 0).2.2.trans_le (hC 0)
  by_cases h : F14.Step.face s r ∈ Odd L
  · rw [indicator_of_mem h]
    obtain ⟨s', r', he, h3, h4⟩ := h
    cases he
    rw [ite_eq_left h3, heavy_prod, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have key : S03.cStar⁻¹ ^ 2 * (1 / 2) ^ (r.length + r.sum) * S03.f r.sum ≤
        (S03.cStar⁻¹ ^ 2 + 1) * C * (81 / 128) ^ L * ((1 / 3) ^ r.length * (2 / 3) ^ r.sum) := by
      calc _ ≤ (S03.cStar⁻¹ ^ 2 + 1) * ((81 / 128) ^ L * ((1 / 3) ^ r.length * (2 / 3) ^ r.sum)) * C :=
            mul_le_mul (mul_le_mul (by linarith) (run_heavy h3 h4) (by positivity) (by positivity)) (hC _)
              (P494.disk_bounds.1 _).2.2.le (by positivity)
        _ = _ := by ring
    unfold markedWeight
    dsimp only
    split_ifs
    · exact key
    · positivity
  · rw [indicator_of_notMem h]; exact zero_le

theorem side_sum (c : ℝ≥0∞) : ∑' _ : F14.Side, c = 2 * c := by
  let e : Bool ≃ F14.Side := ⟨fun b => if b then .left else .right, fun s => s = .left,
    fun b => by cases b <;> simp, fun s => by cases s <;> simp⟩
  rw [← e.tsum_eq, tsum_fintype, Fintype.sum_bool, two_mul]

/-- Long children behind short rings are exponentially rare. -/
theorem odd_mass : ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, decoLaw {z | z.2.1 ∈ Odd L} ≤ ENNReal.ofReal (C * (81 / 128) ^ L * (L + 1)) := by
  obtain ⟨C, hC⟩ := P494.disk_bounds.2.2.2
  have hC0 : 0 < C := (P494.disk_bounds.1 0).2.2.trans_le (hC 0)
  have hc : 0 < (S03.cStar⁻¹ ^ 2 + 1) * C := by positivity
  generalize hA : (S03.cStar⁻¹ ^ 2 + 1) * C = A at hc
  refine ⟨2 * A, by positivity, fun L => (odd_law L).trans ?_⟩
  have hinj : Function.Injective fun q : F14.Side × List ℕ => F14.Step.face q.1 q.2 := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h; cases h; rfl
  have hs : Function.support ((Odd L).indicator fun st => ENNReal.ofReal (markedWeight st)) ⊆
      range fun q : F14.Side × List ℕ => F14.Step.face q.1 q.2 := fun st hst => by
    obtain ⟨s, r, rfl, -⟩ := (show st ∈ Odd L from by_contra fun h => hst (indicator_of_notMem h _))
    exact ⟨(s, r), rfl⟩
  rw [← hinj.tsum_eq hs]
  refine (ENNReal.tsum_le_tsum fun q : F14.Side × List ℕ => face_bound hC L q.1 q.2).trans ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod', hA]
  simp only [short_sum]
  rw [side_sum, ← ENNReal.ofReal_natCast, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  push_cast; ring

/-! ### The walk -/

theorem walk_apply {P : ℝ} (hP : 1 < P) (x : ℕ → RawMove) (u : ℝ≥0) : rawSequencePath P (0, 0) x u =
    WithLp.toLp 2 ![(P574.walk x ⌊u / P163.clockMesh P⌋₊ 0 : ℝ) / P, (P574.walk x ⌊u / P163.clockMesh P⌋₊ 1 : ℝ) / P] := by
  have h : 0 < Real.toNNReal (1 / F05.peelingTime P) := P163.clockMesh_pos hP
  unfold rawSequencePath GMCTilings.stepPath
  rw [dite_eq_left h]
  change WithLp.toLp 2 ![0 + (∑ i ∈ Finset.range ⌊u / P163.clockMesh P⌋₊, rawVector (x i)).1 / P,
    0 + (∑ i ∈ Finset.range ⌊u / P163.clockMesh P⌋₊, rawVector (x i)).2 / P] = _
  rw [(P574.walk_rawVector x _).1, (P574.walk_rawVector x _).2, zero_add, zero_add]

theorem start_walk (n : ℕ) (x : ℕ → RawMove) :
    I01.wordEndpoint (start n x) = (P574.walk x n 0, P574.walk x n 1) := by
  have h : ∀ f : RawMove → ℤ, ((start n x).map f).sum = ∑ i ∈ Finset.range n, f (x i) := fun f => by
    induction n with
    | zero => simp [start]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp [start, List.range_succ]
  refine Prod.ext ?_ ?_
  · exact (h _).trans (Finset.sum_congr rfl fun i _ => by simp [P574.moveCoord])
  · exact (h _).trans (Finset.sum_congr rfl fun i _ => by simp [P574.moveCoord])

theorem walk_stop {P : ℝ} (hP : 1 < P) (n : ℕ) (x : ℕ → RawMove) :
    stepWordPath P (start n x) = stopPath (rawSequencePath P (0, 0) x) (n * P163.clockMesh P) := by
  have hm := P163.clockMesh_pos hP
  refine P574.path_ext fun u => ?_
  rw [stopPath_apply, stepWordPath_apply hP, walk_apply hP, walk_apply hP, floor_stop hm, start_take, start_walk]
  ext a
  fin_cases a <;> simp [P574.walk]

end CriticalFK.P966
