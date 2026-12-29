import CriticalFK.P1209Nested
import CriticalFK.P1211Fill

/-! P1371: a random window which is a side of some wall, moved into the countably many
charts by a measurable operation on windows. No measurable choice of the wall is needed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open IGBlueprint hiding H
open scoped Classical ENNReal
open QuantumZipper (H)
namespace CriticalFK.P1371
open S10 P801 P1209
open P1183 hiding dsk
open P1074 (ScalarLawOn)
open P1187 (up)

/-- The chart image of a side is read from the plane window alone. -/
theorem sid_eq (a : ℂ) {Y : S10.Wall} (hY : Y.Valid) (u : Side) :
    P1211.fil (P1211.pre a (sideWindow Y u)) = sid a Y u := by
  refine TopologicalSpace.Opens.ext (Set.ext fun w => ?_)
  change w ∈ points (P1211.fil (P1211.pre a (sideWindow Y u))) ↔ w ∈ points (sid a Y u)
  by_cases h0 : w = 0
  · subst h0
    rw [P1211.zero_fil]
    constructor
    · rintro (h | ⟨n, hn⟩)
      · exact (h.1 rfl).elim
      · show (0 : ℂ) ∈ points (sideWindow (mv a Y) u)
        rw [P206.points_side]
        refine P1211.side_regular (mv_valid a hY) u
          (OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_ball : IsOpen (P1211.bb n)))
          (mem_image_of_mem _ (P1211.bb_zero n)) ?_
        rintro _ ⟨⟨y, hy, rfl⟩, hy0⟩
        have hy0' : y ≠ 0 := fun h => hy0 (by rw [h]; rfl)
        have h1 := (match_sid a hY u y hy0').2 (hn ⟨hy, hy0'⟩).2
        change y ∈ points (sideWindow (mv a Y) u) at h1
        rwa [P206.points_side] at h1
    · intro h
      obtain ⟨n, hn⟩ := P1211.bb_small (sid a Y u).isOpen h
      exact Or.inr ⟨n, fun y hy => ⟨hy.2, (match_sid a hY u y hy.2).1 (hn hy.1)⟩⟩
  · rw [P1211.mem_fil h0, match_sid a hY u w h0]
    exact ⟨fun h => h.2, fun h => ⟨h0, h⟩⟩

variable {Ω : Type}

/-- The window in the chart `(k, n)`; empty if it is not contained in the disc. -/
def TA (k n : ℕ) (A₀ : Set Ω) (S : Ω → Window) (ω : Ω) : Window :=
  if ω ∈ A₀ ∧ P1211.fil (P1211.pre (rationalPoint k) (S ω)) ≤ dsk n then
    P1211.fil (P1211.pre (rationalPoint k) (S ω)) else ⊥

/-- The intersection with the second side in the chart `(k, n)`, without the origin. -/
def TC (k n : ℕ) (A₀ G : Set Ω) (S : Ω → Window) (W₂ : Ω → S10.Wall) (s₂ : Side) (ω : Ω) :
    Window :=
  if ω ∈ G then punct (TA k n A₀ S ω ⊓ sid (rationalPoint k) (W₂ ω) s₂) else ⊥

theorem TC_le (k n : ℕ) (A₀ G : Set Ω) (S : Ω → Window) (W₂ : Ω → S10.Wall) (s₂ : Side) (ω : Ω) :
    TC k n A₀ G S W₂ s₂ ω ≤ TA k n A₀ S ω := by
  unfold TC
  split_ifs with h
  · exact (punct_le _).trans inf_le_left
  · exact bot_le

theorem measurable_TA {𝒜 : MeasurableSpace Ω} (k n : ℕ) {A₀ : Set Ω} {S : Ω → Window}
    (hS : Measurable[𝒜] S) (hA : MeasurableSet[𝒜] A₀) : Measurable[𝒜] (TA k n A₀ S) := by
  have h : Measurable[𝒜] fun ω => P1211.fil (P1211.pre (rationalPoint k) (S ω)) :=
    (P1211.measurable_fil.comp (P1211.measurable_pre _)).comp hS
  exact Measurable.ite (hA.inter (h (Lib.N25_1.measurableSet_le_window (dsk n)))) h
    measurable_const

theorem measurable_TC {𝒜 : MeasurableSpace Ω} (k n : ℕ) {A₀ G : Set Ω} {S : Ω → Window}
    {W₂ : Ω → S10.Wall} (s₂ : Side) (hS : Measurable[𝒜] S) (hW₂ : Measurable[𝒜] W₂)
    (hA : MeasurableSet[𝒜] A₀) (hG : MeasurableSet[𝒜] G) :
    Measurable[𝒜] (TC k n A₀ G S W₂ s₂) := by
  have h : Measurable[𝒜] fun ω => sid (rationalPoint k) (W₂ ω) s₂ := (measurable_sid _ s₂).comp hW₂
  have h1 : Measurable[𝒜] fun ω => TA k n A₀ S ω ⊓ sid (rationalPoint k) (W₂ ω) s₂ :=
    P201.meas_inf.comp (Measurable.prodMk (measurable_TA k n hS hA) h)
  have e : ∀ V : Window, punct V = V ⊓ hole := fun V => by
    ext z; exact ⟨fun h => ⟨h.1, trivial, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
  have h2 : Measurable[𝒜] fun ω => punct (TA k n A₀ S ω ⊓ sid (rationalPoint k) (W₂ ω) s₂) := by
    simp only [e]
    exact P201.meas_inf.comp (Measurable.prodMk h1 measurable_const)
  exact Measurable.ite hG h2 measurable_const

/-- A random window with its own record, and a finer record of its intersection with the
side of a wall. Almost surely the window is a side of SOME valid wall, which need not be
measurable in the own record. -/
structure CellData (𝒢 𝒥 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (S : Ω → Window) (W₂ : Ω → S10.Wall) (s₂ : Side) (A₀ G : Set Ω) (X M : PlaneTest → Ω → ℝ)
    (c : Ω → ℝ) (v : Ω → ℂ → ℝ) (r : Ω × ℂ → ℝ) : Prop where
  le1 : 𝒢 ≤ 𝒥
  le2 : 𝒥 ≤ mΩ
  mS : Measurable[𝒢] S
  mW₂ : Measurable[𝒥] W₂
  mA : MeasurableSet[𝒢] A₀
  mG : MeasurableSet[𝒥] G
  sub : G ⊆ A₀
  valid : ∀ᵐ ω ∂P, ω ∈ A₀ → ∃ (Y : S10.Wall) (u : Side), Y.Valid ∧ S ω = sideWindow Y u
  valid₂ : ∀ᵐ ω ∂P, ω ∈ G → (W₂ ω).Valid
  mc : Measurable[𝒢] c
  mX : ∀ φ, Measurable (X φ)
  mM : ∀ φ, Measurable[𝒥] (M φ)
  mr : Measurable r
  own : ∀ φ : PlaneTest, ScalarLawOn 𝒢 P (A₀ ∩ {ω | tsupport φ ⊆ points (S ω)})
    (X φ) (fun ω => c ω * mass φ) (fun ω => greenCov (points (S ω)) φ φ)
  joint : ∀ φ : PlaneTest,
    ScalarLawOn 𝒥 P (G ∩ {ω | tsupport φ ⊆ points (S ω ⊓ sideWindow (W₂ ω) s₂)})
      (X φ) (M φ) (fun ω => greenCov (points (S ω ⊓ sideWindow (W₂ ω) s₂)) φ φ)
  mean : ∀ᵐ ω ∂P, ω ∈ G →
    Harmonic (points (S ω ⊓ sideWindow (W₂ ω) s₂)) (v ω) ∧
    (∀ φ : PlaneTest, tsupport φ ⊆ points (S ω ⊓ sideWindow (W₂ ω) s₂) →
      M φ ω = ∫ z, v ω z * φ z) ∧
    ∀ z ∈ points (S ω ⊓ sideWindow (W₂ ω) s₂), r (ω, z) = v ω z

end CriticalFK.P1371
