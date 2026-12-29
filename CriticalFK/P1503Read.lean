import CriticalFK.P1503Inner

/-! The helper part of the word, the view of the sample, and the record which it shows. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1503
open CriticalFK.I01 CriticalFK.P578

/-- What is needed about the trace `S` of the run. -/
structure Run (e : PassageCase) (r P : ℝ) (B : S20.RawBlock S20.DiskPayload) (S : SegmentTrace)
    (G : List Move) : Prop where
  le : helperInner e r ≤ helperOuterCut e r
  long : helperOuterCut e r ≤ S.steps.length
  ends : ∀ a, S.path (helperInner e r : ℕ) a = wsum G a
  small : ∀ i ≤ helperInner e r, ∀ a, |(S.path i a : ℝ)| ≤ (e.regime.v : ℝ) / 20 * P
  box : ∀ i ≤ helperOuterCut e r, ∀ a, |(S.path i a : ℝ)| ≤ ((e.bound : ℝ) + e.regime.v) * P
  block : S.block (helperInner e r) (helperOuterCut e r - helperInner e r) (helperInner e r) = B

theorem block_of {T : SegmentTrace} {B : S20.RawBlock S20.DiskPayload} {lo n : ℕ} {f : ℤ}
    (h1 : (T.steps.drop lo).take n = blockWord B) (hp : PlainBlock B) (hf : B.first = f) :
    T.block lo n f = B := by
  unfold SegmentTrace.block
  rw [h1, ← hp, ← hf]

theorem run_facts {e : PassageCase} {d : ℕ} (he : e.Valid d) {r P : ℝ} (hr : 0 ≤ r) (hP : 0 < P)
    {R : PassageRecord} (hR : RegularRecord e r P R) (hh : e.hasHelper = true)
    {B : S20.RawBlock S20.DiskPayload} (hB : R.helper = some B) (hpl : PlainBlock B)
    {y d₀ d₁ : ℤ} (h0 : |(d₀ : ℝ) - seamNear e P| ≤ (e.regime.v : ℝ)/250 * P)
    (h1 : |(d₁ : ℝ) - seamNear e P| ≤ (e.regime.v : ℝ)/250 * P) {s : ℕ} {G : List Move}
    (hG : InnerFits e r P R y d₀ d₁ s G) {S : SegmentTrace} (hS : (G ++ blockWord B) <+: S.steps) :
    Run e r P B S G := by
  obtain ⟨-,-,-,-,-,-,-,-,-,-,-,hR⟩ := hR
  rw [ite_eq_left hh] at hR
  obtain ⟨B',hB',b1,b2,-,b3⟩ := hR
  obtain rfl : B' = B := Option.some.inj (hB'.symm.trans hB)
  have hst := inner_stays he hP (fun a => (b3 a).1) h0 h1 hG
  obtain ⟨-,g1,-,-,g2⟩ := hG
  have hle : helperInner e r ≤ helperOuterCut e r := by
    unfold helperInner helperOuterCut
    apply Nat.floor_le_floor
    have : (e.regime.helperEta : ℝ) ≤ e.regime.helperOuter := by exact_mod_cast he.1.2.2.2.1.le
    nlinarith
  have hl : (G ++ blockWord B').length = helperOuterCut e r := by
    rw [List.length_append, block_length, g1, b2]; omega
  have hq : G ++ blockWord B' = [] ++ (G ++ blockWord B') := rfl
  refine ⟨hle, hl ▸ hS.length_le, fun a => ?_, fun i hi a => ?_, fun i hi a => ?_, ?_⟩
  · rw [trace_path hS (by omega), ← g1, List.take_left]
  · rw [trace_path hS (by omega), List.take_append_of_le_length (by omega)]
    exact g2 i (by omega) a
  · rw [trace_path hS (by omega)]
    exact hst i (by omega) a
  · refine block_of ?_ hpl b1
    rw [← g1, ← show (blockWord B').length = helperOuterCut e r - G.length by
      rw [block_length, b2, g1]]
    exact seg_block (Q := []) (by simp) hS

/-- The view of the sample. -/
theorem view_eq {e : PassageCase} {r P : ℝ} {R : PassageRecord} {y : TargetedSample}
    {t u n w : ℕ} {runs : List ℕ} {J : S08.Filling} {a₁ : ℤ}
    (F : Frame e r P R y.trace t u n w runs J a₁) (hf : e.half.forward = false)
    (hk : e.kind = .positive) (hb : y.base = t)
    (S : Sizes e P (protectedCut e r R) y.trace.perimeter runs.length a₁) :
    y.aperture e r = ⟨.positive,u⟩ ∧ y.offspring e r = J := by
  have h1 : y.aperture e r = ⟨.positive,u⟩ := by
    unfold TargetedSample.aperture
    rw [ite_eq_right (by simp [hk]), hf, hb]
    simp only [Bool.not_false, Bool.false_eq_true, ite_false]
    rw [show t - outerCut e r false = n by have := F.base; omega]
    exact aperture_eq F hf S
  refine ⟨h1, ?_⟩
  unfold TargetedSample.offspring SegmentTrace.fillingAt
  rw [h1, F.step]; rfl

theorem targetedView_eq {e : PassageCase} {r P : ℝ} {R : PassageRecord} {y : TargetedSample}
    {t u n w : ℕ} {runs : List ℕ} {J : S08.Filling} {a₁ : ℤ}
    (F : Frame e r P R y.trace t u n w runs J a₁) (hf : e.half.forward = false)
    (hk : e.kind = .positive) (hb : y.base = t)
    (S : Sizes e P (protectedCut e r R) y.trace.perimeter runs.length a₁) (hJ : J.1 = runs.sum)
    {q d₀ d₁ : ℤ} (C : Corners e P runs (ringIndex e r R a₁ runs.length) y.source q d₀ d₁)
    {E : S03.Disk J.1} (hE : reroot J.2 y.source = some E) :
    targetedView e r y = ⟨y.trace, t, ⟨.positive,u⟩, some (wholeCharge u
      (innerSlot runs (ringIndex e r R a₁ runs.length)) J y.source
      (targetedTrace ⟨J.1,E⟩ y.innerTarget y.innerCoins) y.tail)⟩ := by
  obtain ⟨h1,h2⟩ := view_eq F hf hk hb S
  obtain ⟨o1,o2,o3,o4,o5,o6,o7,o8⟩ := C.order
  have c1 := C.m1
  have c2 := C.m2
  have c3 := C.near
  have c4 := C.far
  have h3 := slot_at F hf (by omega) (by omega) (δ := 0)
    (m' := ringIndex e r R a₁ runs.length) (by omega) (by omega) (by omega)
  rw [add_zero] at h3
  unfold targetedView
  rw [h2, h1, hb, h3]
  simp only [Option.bind_eq_bind, Option.bind_some, hE]
  rw [ite_eq_right (by omega)]
  rfl

theorem record_eq {e : PassageCase} {r P : ℝ} {R : PassageRecord}
    {T S : SegmentTrace} {t u n w s : ℕ} {runs : List ℕ} {J : S08.Filling} {a₁ : ℤ}
    (hR : RegularRecord e r P R) (hpl : PlainRecord R) (hk : e.kind = .positive)
    (F : Frame e r P R T t u n w runs J a₁) (hf : e.half.forward = false) (hJ : J.1 = runs.sum)
    {X Y : S20.SeamChunk} (hXY : R.seam = some (X,Y)) (hne : X ≠ Y)
    (hfit : RingFits e P X.runs Y.runs runs (ringIndex e r R a₁ runs.length))
    {y d₀ d₁ : ℤ} (C : Corners e P runs (ringIndex e r R a₁ runs.length) s y d₀ d₁)
    {B : S20.RawBlock S20.DiskPayload} (hB : R.helper = some B) {G : List Move}
    (hG : InnerFits e r P R y d₀ d₁ s G) (K : Run e r P B S G) {x : ℕ} {tail : List S08.RawMove} :
    passageRecord e r P ⟨T, t, ⟨.positive,u⟩, some (wholeCharge u x J s S tail)⟩ = R := by
  have hh : e.hasHelper = true := by simp [PassageCase.hasHelper, hk]
  obtain ⟨x1,x2,-,-⟩ := seam_anchors hR hk hXY hne
  obtain ⟨r1,-,r3,-,r5,r6,-⟩ := hR
  obtain ⟨p1,p2,-⟩ := hpl
  obtain ⟨-,-,-,-,f5,f6,-⟩ := hfit
  have c1 := C.m1
  have c3 := C.near
  have c4 := C.far
  obtain ⟨g1,g2⟩ := anchors F hf hJ C (S := S) (x := x) (tail := tail)
  obtain ⟨-,-,g3,g4,-⟩ := hG
  have e0 : passageRecord e r P ⟨T, t, ⟨.positive,u⟩, some (wholeCharge u x J s S tail)⟩ =
      ⟨R.before, R.after, R.mainOffsets, some (X,Y), [], some B, R.helperOffsets, R.tags⟩ := by
    unfold passageRecord
    simp only [PassageView.label, hk, hh, ite_true]
    congr 1
    · exact block_of (by rw [← F.blockm, F.base]; simp) p1 r1
    · exact block_of F.blockp p2 r3
    · funext j a
      fin_cases j
      · simpa using F.off0 a
      · simpa using F.off1 a
    · rw [seam_eq F hf (by omega)]
      dsimp only
      rw [x1, x2]
      simp only [seamChunk] at *
      rw [show seamFar e P - seamNear e P + 1 = chunkLength e P from rfl, f5, f6]
      simp only [← f5, ← f6, List.drop_zero, List.take_take, min_self]
    · simp only [Option.map_some]
      exact congrArg some K.block
    · funext a
      simp only [Option.map_some, Option.getD_some]
      have h1 : (wholeCharge u x J s S tail).run.path (wholeCharge u x J s S tail).tail
          (helperInner e r : ℤ) a = wsum G a := by
        rw [run_path _ _ _ _ (K.le.trans K.long), ← path_take]; exact K.ends a
      rw [h1]
      fin_cases a
      · simp only [Fin.zero_eta, ite_true, decide_true]
        rw [g1, g3]; ring
      · simp only [Fin.mk_one, one_ne_zero, ite_false, decide_false]
        rw [g2, g4]; ring
    · exact r6.symm
  rw [e0]
  obtain ⟨R1,R2,R3,R4,R5,R6,R7,R8⟩ := R
  simp only at hXY r5 hB ⊢
  rw [hXY, r5, hB]

end CriticalFK.P1503
