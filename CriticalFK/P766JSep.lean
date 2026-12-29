import CriticalFK.P766JViews

/-! Copy of `P470Sep` for the path `jumpReadout` (P766).
P470: the readouts of the two views at their separation. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal BoundedContinuousFunction Classical
namespace CriticalFK.P766.J
open CriticalFK.P470
open S05 S07 S11 S44
open P112 (Cht Marks)
open P100 (Fine2 Cuts state)
open P104 (cn ctest GoodD)
open P230 (rawT size posi qT)
open S04 (turn boundaryLabel CircleLength)
open LQGMetric (CoordJ)

/-- The second mark is the label of the first arc. -/
theorem label_self {m : MarkedD} (hR : RootG m.1) (hy : ‖m.2‖ = 1) :
    boundaryLabel m.1.1.2.2 m.1.2 ((S04.arcMeasure (m.1.1.2.2 : Measure ℂ) m.1.2 m.2 univ).toReal / ((m.1.1.2.2 : Measure ℂ) univ).toReal) = m.2 := by
  have h := P91.label_cdf_turn hR.2.1 hR.2.2 (x := m.1.2) hR.1 (z := m.2) hy
  rw [S04.arcMeasure, Measure.restrict_apply_univ]
  exact h

namespace Pair
variable {h h' : HField} {D : S04.DiskState} {x y y' : ℂ} {J : Fld dWin} {n n₂ : ℕ} {ch ch₂ : PinchDisk S05.D} {t t₂ : ℝ≥0}
variable (P : Pair h h' D x y y' J n n₂ ch ch₂ t t₂)
include P

theorem raw : RawOK h ((D, x), y) (geo 0 x y J) := P.good.raw P.fine
theorem raw' : RawOK h' ((D, x), y') (geo 0 x y' J) := P.good'.raw P.fine

theorem child_marks : Marks (Fork.disk D x y y' J ch) := P.fork.cont.1

theorem rootG : RootG (Fork.disk D x y y' J ch).1 := by
  obtain ⟨-, -, -, -, e⟩ := P.fork.region_eq P.view
  refine (rootG_of (S := (Fork.disk D x y y' J ch).1) ?_ (P.good'.cuts n ch P.fork.cut) P.child_marks.1).1
  show ch.disk.1 = S04.diskState 2 ch.disk.1.1
  rw [e]; rfl

/-- The remaining disk at the separation. -/
theorem post_eq (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) : postValue (pinchRun 2 ((D, x), y) (geo 0 x y J)) (base ((D, x), y) (geo 0 x y J) t) (ctest 2 Φ) =
    ctest 2 Φ (Fork.disk D x y y' J ch) := by
  obtain ⟨h1, h2⟩ := P.start
  rw [post_ctest P.raw h1, h2, P.fork.state_eq P.view P.fin]
  refine (ctest_cn ?_ Φ).symm
  have := good_state P.raw t
  rwa [P.fork.state_eq P.view P.fin] at this

/-- **The remaining disk of one view is the disk of the jump of the other**, with the label which the lengths prescribe. -/
theorem post_pay (Φ : (CoordJ → ℝ) →ᵇ ℝ≥0) {e : ℝ≥0} (he : e = base ((D, x), y) (geo 0 x y J) t) :
    postValue (pinchRun 2 ((D, x), y) (geo 0 x y J)) e (ctest 2 Φ) =
      jumpPayload (pinchRun 2 ((D, x), y') (geo 0 x y' J)) (e, !armSide x y y') (rootTest Φ (((len D x y J).val e).1 / total ((len D x y J).val e))) := by
  have e1 : base ((D, x), y') (geo 0 x y' J) ch.time = e := by rw [he, P.base_eq]
  rw [← P.side', ← e1, payload_of P.raw' P.fork.cut, e1, he, P.post_eq Φ, P.val_split]
  have hs := label_self P.rootG P.child_marks.2.1
  have e2 : ∀ a b : ℝ, total ((a, b - a) : Split) = b := fun a b => by unfold total; ring
  rw [e2]
  refine ((rootTest_eq Φ P.rootG _).trans ?_).symm
  exact congrArg (fun q => ctest 2 Φ ((Fork.disk D x y y' J ch).1, q)) hs

/-- Before the separation the jumps have the same disks. -/
theorem pay_lt {s : ℝ≥0} (hs : s < base ((D, x), y) (geo 0 x y J) t) (i : Bool) {G : S05.D → ℝ≥0∞} (hG : RootInvariant 2 G) :
    jumpPayload (pinchRun 2 ((D, x), y) (geo 0 x y J)) (s, i) G = jumpPayload (pinchRun 2 ((D, x), y') (geo 0 x y' J)) (s, i) G := by
  obtain ⟨φ, ht, Q, hb⟩ := Fork.base_before P.fork P.view P.good P.good'
  have hn : ¬ InTour (geo 0 x y' J) 0 := not_tour_zero _
  have R := P.raw
  have R' := P.raw'
  have mono : ∀ {a b : ℝ≥0}, base ((D, x), y') (geo 0 x y' J) a < base ((D, x), y') (geo 0 x y' J) b → a < b := fun {a b} h => by
    by_contra hc
    exact absurd (Real.toNNReal_le_toNNReal (R'.mono (not_lt.1 hc))) (not_le.2 h)
  -- a jump of the second view has a mate in the first
  have key : ∀ {n : ℕ} {x₁ : PinchDisk S05.D}, rawCut 2 ((D, x), y') (geo 0 x y' J) n = some x₁ → base ((D, x), y') (geo 0 x y' J) x₁.time = s →
      ∃ (m : ℕ) (y₁ : PinchDisk S05.D), rawCut 2 ((D, x), y) (geo 0 x y J) m = some y₁ ∧ base ((D, x), y) (geo 0 x y J) y₁.time = s ∧ y₁.side = x₁.side ∧
        G (x₁.disk.1, incomingPrime ((D, x), y') (geo 0 x y' J) x₁) = G (y₁.disk.1, incomingPrime ((D, x), y) (geo 0 x y J) y₁) := by
    intro n x₁ hx h1
    have hlt : x₁.time < ch.time := mono (by rw [h1, ← P.base_eq]; exact hs)
    have c1 := (P100.raw_iff.1 hx).1
    have hpos : 0 < x₁.time := by
      have := (raw_state hx).2.2.2.2.1
      rw [this]; exact (c1.cut P.view.marks' P.view.fin'.fair).pos
    obtain ⟨m, y₁, hy, a1, a2, a3, a4, a5, a6⟩ := link_mate Q R'.tour R'.lps R.tour R.lps hn R'.cuts hx hpos (ENNReal.coe_lt_coe.2 hlt)
    refine ⟨m, y₁, hy, ?_, a4, a6 G hG⟩
    rw [a1, ← hb _ hlt, h1]
  by_cases hex : ∃ n x₁, rawCut 2 ((D, x), y') (geo 0 x y' J) n = some x₁ ∧ base ((D, x), y') (geo 0 x y' J) x₁.time = s ∧ x₁.side = i
  · obtain ⟨n, x₁, hx, h1, rfl⟩ := hex
    obtain ⟨m, y₁, hy, a1, a2, a3⟩ := key hx h1
    have e1 := payload_of R hy G
    have e2 := payload_of R' hx G
    rw [a1, a2] at e1
    rw [h1] at e2
    rw [e1, e2, a3]
  · rw [payload_none hex, payload_none]
    rintro ⟨m, y₁, hy, h1, rfl⟩
    have hlt : y₁.time < t := by
      by_contra hc
      have : base ((D, x), y) (geo 0 x y J) t ≤ base ((D, x), y) (geo 0 x y J) y₁.time := Real.toNNReal_le_toNNReal (R.mono (not_lt.1 hc))
      rw [h1] at this
      exact absurd hs (not_lt.2 this)
    obtain ⟨n, x₁, hx, a1, a2, a3, a4⟩ := Q.onto_cut hy (ENNReal.coe_lt_coe.2 hlt)
    have h2 : base ((D, x), y') (geo 0 x y' J) x₁.time = s := by
      rw [hb _ (ENNReal.coe_lt_coe.1 a2), a3, h1]
    obtain ⟨m', y', hy', b1, b2, b3, b4, b5, -⟩ := link_mate Q R'.tour R'.lps R.tour R.lps hn R'.cuts hx a1 a2
    obtain rfl : m' = m := link_region_inj Q hy' hy (b2.symm.trans a4)
    obtain rfl := Option.some.inj (hy.symm.trans hy')
    exact hex ⟨n, x₁, hx, h2, b4.symm⟩

/-- **The disk of the jump of the first view at the separation is the remaining disk of the second.** -/
theorem pay_at (P' : Pair h' h D x y' y J n₂ n ch₂ ch t₂ t) {e : ℝ≥0} (he : e = base ((D, x), y) (geo 0 x y J) t) (G : S05.D → ℝ≥0∞) :
    jumpPayload (pinchRun 2 ((D, x), y) (geo 0 x y J)) (e, armSide x y y') G =
      postValue (pinchRun 2 ((D, x), y') (geo 0 x y' J)) e (fun d => G d.1) := by
  have h0 := P'.start
  have e1 : base ((D, x), y') (geo 0 x y' J) t₂ = e := by rw [P'.base_eq, P.time_eq, he]
  have e2 : base ((D, x), y) (geo 0 x y J) ch₂.time = e := by rw [P.time_eq, he]
  rw [← P.side, ← e2, payload_of P.raw P.fork'.cut, e2]
  unfold postValue
  have e3 : (pinchRun 2 ((D, x), y') (geo 0 x y' J)).remaining e = some (stateAt 2 ((D, x), y') (geo 0 x y' J) (completeAt 2 ((D, x), y') (geo 0 x y' J) e)) :=
    ite_eq_left (by rw [← e1]; exact h0.1)
  rw [e3]
  have e4 : state 2 ((D, x), y') (geo 0 x y' J) (completeAt 2 ((D, x), y') (geo 0 x y' J) e) = Fork.disk D x y' y J ch₂ := by
    rw [← e1, h0.2]; exact P'.fork.state_eq P'.view P'.fin
  exact congrArg (fun q : MarkedD => G q.1) e4.symm

end Pair
end CriticalFK.P766.J
