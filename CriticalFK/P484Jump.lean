import CriticalFK.P484Path
import CriticalFK.P484View
import CriticalFK.P156Readout

/-! P484: exploration near to depth `d`, with the matching coded by countably many functions. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P484
open S48

theorem measurableSet_sign {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℝ} (hf : Measurable f) (s : SignType) :
    MeasurableSet {ω | s = SignType.sign (f ω)} := by
  cases s with
  | zero => 
      convert hf (measurableSet_singleton (0 : ℝ)) using 1
      ext ω; simpa using (eq_comm.trans sign_eq_zero_iff)
  | neg => 
      convert hf (measurableSet_Iio (a := (0 : ℝ))) using 1
      ext ω; exact eq_comm.trans sign_eq_neg_one_iff
  | pos => 
      convert hf (measurableSet_Ioi (a := (0 : ℝ))) using 1
      ext ω; exact eq_comm.trans sign_eq_one_iff

theorem measurable_jumpNear {Ω : Type*} [MeasurableSpace Ω] {V : Ω → S07.CornerPath} {t : Ω → ℝ≥0}
    (hV : Measurable V) (ht : Measurable t) (ε : ℝ) (k : ℕ) (b : S08.SideLengths) (w : List F14.Step) (i : ℕ)
    (a : S07.Side) : MeasurableSet {ω | JumpNear ε k b w i (V ω) (t ω) a} := by
  have mj : Measurable fun ω => S07.sideJump (V ω) a (t ω) := (P156.measurable_sideJump a).comp (hV.prodMk ht)
  have ml : Measurable fun ω => S07.sideLeft (V ω) a (t ω) := (P165.measurable_sideLeft a).comp (hV.prodMk ht)
  rcases h1 : w[i]? with _ | s
  · simp [JumpNear, h1]
  rcases h2 : S08.beforeLengths b (asSequence w) i with _ | c
  · simp [JumpNear, h2]
  have e : {ω | JumpNear ε k b w i (V ω) (t ω) a} =
      {_ω | S08.continuumSide s.side = a ∧ match s with | .bridge _ _ => True | .face _ runs => ¬ S08.RingDiscrepancy runs ε} ∩
      ({ω | SignType.sign (s.increment : ℝ) = SignType.sign (S07.sideJump (V ω) a (t ω))} ∩
      ({ω | |S08.stepTime k i - t ω| < ε} ∩ ({ω | |(s.increment : ℝ) / k - S07.sideJump (V ω) a (t ω)| < ε} ∩
      ({ω | abs ((s.child : ℝ) / k - abs (S07.sideJump (V ω) a (t ω))) < ε} ∩
      {ω | |(c.get s.side : ℝ) / k - S07.sideLeft (V ω) a (t ω)| < ε})))) := by
    ext ω
    simp only [JumpNear, h1, h2, mem_ofPred_eq, mem_inter_iff, Option.some.injEq]
    constructor
    · rintro ⟨_, _, rfl, rfl, q1, q2, q3, q4, q5, q6, q7⟩; exact ⟨⟨q1, q7⟩, q2, q3, q4, q5, q6⟩
    · rintro ⟨⟨q1, q7⟩, q2, q3, q4, q5, q6⟩; exact ⟨_, _, rfl, rfl, q1, q2, q3, q4, q5, q6, q7⟩
  rw [e]
  exact (MeasurableSet.const _).inter ((measurableSet_sign mj _).inter
    ((measurableSet_lt (measurable_const.sub ht.coe_nnreal_real).abs measurable_const).inter
    ((measurableSet_lt (measurable_const.sub mj).abs measurable_const).inter
    ((measurableSet_lt (measurable_const.sub mj.abs).abs measurable_const).inter
    (measurableSet_lt (measurable_const.sub ml).abs measurable_const)))))

/-- The step `i` matches the jump number `n`. -/
def SlotNear (ε : ℝ) (k : ℕ) (b : S08.SideLengths) (w : List F14.Step) (i : ℕ) (v : S07.CornerPath) (n : ℕ) : Prop :=
  ∃ j, S07.jumpEnumeration v n = some j ∧ JumpNear ε k b w i v j.1 j.2

theorem measurable_slotNear {Ω : Type*} [MeasurableSpace Ω] {V : Ω → S07.CornerPath} (hV : Measurable V) (ε : ℝ)
    (k : ℕ) (b : S08.SideLengths) (w : List F14.Step) (i n : ℕ) : MeasurableSet {ω | SlotNear ε k b w i (V ω) n} := by
  have hc := (P156.measurable_code n).comp hV
  have e : {ω | SlotNear ε k b w i (V ω) n} = ⋃ a : S07.Side,
      ({ω | (P142.code (S07.jumpEnumeration (V ω) n)).1 = 1} ∩
      ({ω | (P142.code (S07.jumpEnumeration (V ω) n)).2.2 = a} ∩
      {ω | JumpNear ε k b w i (V ω) (P142.code (S07.jumpEnumeration (V ω) n)).2.1 a})) := by
    ext ω
    simp only [SlotNear, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
    rcases S07.jumpEnumeration (V ω) n with _ | j <;> simp [P142.code]
  rw [e]
  have : Countable S07.Side := by
    refine Function.Injective.countable (f := S07.toBool) fun a b h => ?_
    cases a <;> cases b <;> simp_all [S07.toBool]
  exact .iUnion fun a => (hc.fst (measurableSet_singleton 1)).inter ((hc.snd.snd (measurableSet_singleton a)).inter
    (measurable_jumpNear hV hc.snd.fst ε k b w i a))

variable {Ω : Type} [MeasurableSpace Ω]

/-- The jumps of size at least `ε`. -/
def dom (T : TreeSpace Ω) (ε : ℝ) (ω : Ω) : Set ℕ :=
  {n | (S07.jumpEnumeration (T.path ω) n).isSome ∧ ε ≤ S07.jumpSize (T.path ω) n}

/-- `TreeNear` read from the path and the total views. -/
def TN (T : TreeSpace Ω) (ε : ℝ) : ℕ → (x : FDisk) → (S03.DiskDart x.1.2 → Set ST3.Sphere) → Ω → (ℂ → ℂ) → Prop
  | 0, x, cell, ω, v => |finiteArea x - (T.disk ω).totalArea| < ε ∧
      ∀ a, ∀ z ∈ cell a, ∃ u ∈ Metric.closedBall (0 : ℂ) 1, dist z (OnePoint.some (v u)) < ε
  | d + 1, x, cell, ω, v => (|finiteArea x - (T.disk ω).totalArea| < ε ∧
      ∀ a, ∀ z ∈ cell a, ∃ u ∈ Metric.closedBall (0 : ℂ) 1, dist z (OnePoint.some (v u)) < ε) ∧
      ∃ b w l, Explores x b w l ∧ PathNear ε x.1.1 b w (T.path ω) ∧
        ∃ m : ℕ →₀ ℕ, (∀ n n', n ∈ dom T ε ω → n' ∈ dom T ε ω → m n = m n' → n = n') ∧
          (∀ n, n ∈ dom T ε ω → SlotNear ε x.1.1 b w (m n) (T.path ω) n) ∧
          (∀ i p, l[i]? = some p → (∀ n, n ∈ dom T ε ω → m n ≠ i) → (p.filling.1 : ℝ) / x.1.1 < 2 * ε) ∧
          ∀ n, n ∈ dom T ε ω → ∃ (p : Piece x.1) (_ : l[m n]? = some p),
            |(p.filling.1 : ℝ) / x.1.1 - S07.jumpSize (T.path ω) n| < ε ∧
            TN T ε d (p.filling, childTape x.2 (m n)) (fun a => cell (p.dart a)) (T.shift n ω) (v ∘ nmap T ω n)

theorem piece_data {T : TreeSpace Ω} {ω : Ω} (h : StepGeometry (T.step ω)) {n : ℕ} {c : S05.PinchDisk S05.D}
    (hc : T.piece ω n = some c) : ∃ j, S07.jumpEnumeration (T.path ω) n = some j ∧ c.time = j.1 ∧
      c.side = S07.toBool j.2 ∧ c.perimeter = S07.jumpSize (T.path ω) n := by
  rcases hj : S07.jumpEnumeration (T.path ω) n with _ | j
  · have : T.piece ω n = none := by
      change (match S07.jumpEnumeration (T.path ω) n with
        | none => none | some j => S07.jumpComponent (T.step ω).branch j.1 j.2) = none
      rw [hj]
    rw [this] at hc; cases hc
  have h2 : S07.jumpComponent (T.step ω).branch j.1 j.2 = some c := by
    rw [← hc]
    change _ = (match S07.jumpEnumeration (T.path ω) n with
        | none => none | some j => S07.jumpComponent (T.step ω).branch j.1 j.2)
    rw [hj]
  unfold S07.jumpComponent at h2
  split_ifs at h2 with hx
  obtain ⟨c', h3, h4, h5⟩ := Nat.find_spec hx
  obtain rfl : c' = c := Option.some.inj (h3.symm.trans h2)
  obtain ⟨a, h6, -, h7, -⟩ := h.2.2.2.2.2.2.1.1 _ _ h3
  have ha : a = j.2 := by
    rw [h5] at h6
    revert h6; cases a <;> cases j.2 <;> simp [S07.toBool]
  refine ⟨j, rfl, h4, h5, ?_⟩
  rw [h7, ha, h4, S07.jumpSize, hj]; rfl

/-- On the regular set the new numerical clause reads a measurable jump size. -/
theorem piece_size_near_iff {T : TreeSpace Ω} {ω : Ω} (h : StepGeometry (T.step ω)) {n : ℕ}
    (hn : (T.piece ω n).isSome) (r ε : ℝ) :
    (∀ c, T.piece ω n = some c → |r - c.perimeter| < ε) ↔ |r - S07.jumpSize (T.path ω) n| < ε := by
  constructor
  · intro H
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
    obtain ⟨j, _, _, _, he⟩ := piece_data h hc
    simpa only [he] using H c hc
  · intro H c hc
    obtain ⟨j, _, _, _, he⟩ := piece_data h hc
    simpa only [he] using H

theorem toBool_inj {a b : S07.Side} (h : S07.toBool a = S07.toBool b) : a = b := by
  revert h; cases a <;> cases b <;> simp [S07.toBool]

theorem mem_dom {T : TreeSpace Ω} {ω : Ω} (h : StepGeometry (T.step ω)) {ε : ℝ} (n : ℕ) :
    (∃ c, T.piece ω n = some c ∧ ε ≤ c.perimeter) ↔ n ∈ dom T ε ω := by
  constructor
  · rintro ⟨c, hc, hε⟩
    obtain ⟨j, h1, -, -, h2⟩ := piece_data h hc
    exact ⟨by rw [h1]; rfl, h2 ▸ hε⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 ((piece_iff h n).2 h1)
    obtain ⟨j, -, -, -, h3⟩ := piece_data h hc
    exact ⟨c, hc, h3 ▸ h2⟩

theorem slot_near_iff {T : TreeSpace Ω} {ω : Ω} (h : StepGeometry (T.step ω)) {ε : ℝ} {k : ℕ} {b : S08.SideLengths}
    {w : List F14.Step} {i n : ℕ} (hn : (T.piece ω n).isSome) :
    (∀ c, T.piece ω n = some c → ∃ a, S07.toBool a = c.side ∧ JumpNear ε k b w i (T.path ω) c.time a) ↔
      SlotNear ε k b w i (T.path ω) n := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨j, h1, h2, h3, -⟩ := piece_data h hc
  constructor
  · intro H
    obtain ⟨a, ha, H⟩ := H c hc
    rw [h3] at ha
    exact ⟨j, h1, by rwa [h2, toBool_inj ha] at H⟩
  · rintro ⟨j', h4, H⟩ c' hc'
    obtain rfl : c = c' := Option.some.inj (hc.symm.trans hc')
    obtain rfl : j = j' := Option.some.inj (h1.symm.trans h4)
    exact ⟨j.2, h3.symm, by rwa [h2]⟩

end CriticalFK.P484
