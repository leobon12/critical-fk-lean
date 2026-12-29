import CriticalFK.P2012Inner
import CriticalFK.P1491Goals

/-! P2012, transfer to the finite maps: the repaired statement (`MainLimitRepaired`), one converging sequence of regular
samples (`Stage`), its cut times and positions, and the two groups of numbers which are read from the records (`Cut`, `Gated`). -/
noncomputable section
open MeasureTheory Set Filter Topology Metric
open scoped Classical BigOperators ENNReal NNReal
namespace CriticalFK.P2012
open I01 P579 P1491

section Sub
variable {N : ℕ → ℕ+} {M : ∀ n, ST1.Decorated (N n)} {ρ : ℕ → ℝ} {G : ∀ n, DrawnTrace (M n)} {x : ℕ → ℕ}
  {h : ∀ n, ST1.FlagSphere (M n).1.val → ST1.Sphere} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ}

/-- `Traced` along a subsequence. -/
theorem traced_comp (H : Traced ρ G x h s X view σ) {θ : ℕ → ℕ} (hθ : StrictMono θ) :
    Traced (fun n => ρ (θ n)) (fun n => G (θ n)) (fun n => x (θ n)) (fun n => h (θ n)) s X view (fun j n => σ j (θ n)) := by
  have t := hθ.tendsto_atTop
  constructor
  case geometry => exact H.geometry
  case size_pos => exact H.size_pos
  case size => exact H.size.comp t
  case time => exact H.time.comp t
  case steps => exact H.steps.comp t
  case target => exact t.eventually H.target
  case path => exact fun ε hε => t.eventually (H.path ε hε)
  case disc => exact H.disc.comp t
  case rim => exact fun ε hε => t.eventually (H.rim ε hε)
  case mesh => exact fun ε hε => t.eventually (H.mesh ε hε)
  case jump => exact fun j c hc ε hε => t.eventually (H.jump j c hc ε hε)
  case kid =>
    intro j c hc
    obtain ⟨h1, h2, h3⟩ := H.kid j c hc
    refine ⟨h1.comp t, h2, fun r hr => ?_⟩
    obtain ⟨δ, hδ, h4⟩ := h3 r hr
    exact ⟨δ, hδ, t.eventually h4⟩
  case others =>
    intro ε hε
    obtain ⟨S, h1, h2⟩ := H.others ε hε
    exact ⟨S, h1, t.eventually h2⟩
  case exposed => exact fun ε hε => t.eventually (H.exposed ε hε)
  case labels => exact fun θ' hθ' => H.labels (fun n => θ (θ' n)) (hθ.comp hθ')
  case late =>
    intro ε hε
    obtain ⟨T, h1, h2⟩ := H.late ε hε
    exact ⟨T, h1, t.eventually h2⟩
  -- the field `quiet`, when `Traced` has it; until then no goal is left here
  all_goals exact H.quiet
end Sub

/-- The path has no jump at a rational multiple of `1/s`. -/
def Quiet (s : ℝ) (X : S48.StepData) : Prop := ∀ q : ℚ, 0 < q → ∀ a, ¬ S07.IsJump X.path (Real.toNNReal ((q : ℝ) / s), a)

/-- **`P1491.MainLimit`, repaired**: the bases are `⌊τ ρ⌋` with a rational `τ`, and the limit path is quiet. -/
def MainLimitRepaired : Prop := Drawing → ∀ (red : Bool) (d : ℕ) (e : PassageCase), e.Valid d →
  ∀ ρ : ℕ → ℝ, Tendsto ρ atTop atTop → ∀ (w : ℕ → PalmSample × TargetedSample) (J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2)
    (h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere),
    (∀ n, Tested e (ρ n) (unitPerimeter (ρ n)) (w n).2) → (∃ τ : ℚ, ∀ n, (w n).2.base = ⌊(τ : ℝ) * ρ n⌋₊) →
    (∀ n, Coloured.joinedAt red (w n).2.main.2 = some (J n)) → (∀ n, ChartFor red (w n).1 (w n).2 (J n) (h n)) → ∀ s X view σ,
    Traced ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ → Quiet s X → ∃ θ : ℕ → ℕ, StrictMono θ ∧
      (e.hasHelper = true → ∃ j c, X.piece j = some c ∧ ∀ n, σ j (θ n) = ((w (θ n)).2.aperture e (ρ (θ n))).step) ∧
      ∃ N F, MainSets red e (ρ ∘ θ) (fun n => (w (θ n)).2) (fun n => J (θ n)) (fun n => h (θ n)) (view '' closedBall 0 1) N F

/-- One converging sequence of regular samples. -/
structure Stage (red : Bool) (d : ℕ) (e : PassageCase) (ρ : ℕ → ℝ) (w : ℕ → PalmSample × TargetedSample)
    (J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2) (h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere)
    (τ : ℚ) (s : ℝ) (X : S48.StepData) (view : ℂ → ST1.Sphere) (σ : ℕ → ℕ → ℕ) : Prop where
  drawing : Drawing
  valid : e.Valid d
  clock : Tendsto ρ atTop atTop
  tested : ∀ n, Tested e (ρ n) (unitPerimeter (ρ n)) (w n).2
  base : ∀ n, (w n).2.base = ⌊(τ : ℝ) * ρ n⌋₊
  joined : ∀ n, Coloured.joinedAt red (w n).2.main.2 = some (J n)
  chart : ∀ n, ChartFor red (w n).1 (w n).2 (J n) (h n)
  traced : Traced ρ (fun n => drawnMain red (w n).2 (J n)) (fun n => (w n).2.target) h s X view σ
  quiet : Quiet s X

theorem Stage.comp {red : Bool} {d : ℕ} {e : PassageCase} {ρ : ℕ → ℝ} {w : ℕ → PalmSample × TargetedSample}
    {J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2} {h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere}
    {τ : ℚ} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ} (S : Stage red d e ρ w J h τ s X view σ) {θ : ℕ → ℕ} (hθ : StrictMono θ) :
    Stage red d e (fun n => ρ (θ n)) (fun n => w (θ n)) (fun n => J (θ n)) (fun n => h (θ n)) τ s X view (fun j n => σ j (θ n)) :=
  ⟨S.drawing, S.valid, S.clock.comp hθ.tendsto_atTop, fun n => S.tested _, fun n => S.base _, fun n => S.joined _, fun n => S.chart _,
    traced_comp S.traced hθ, S.quiet⟩

/-! ### Times, positions, heights -/

/-- The side of a coordinate of the records (`0`: the height, on the left). -/
def sideOf (a : Fin 2) : S07.Side := if a = 0 then .left else .right
/-- The protected half; `true` is the future. -/
def half (e : PassageCase) : Option (S07.Side × Bool) := if e.kind = .none then none else some (sideOf e.half.coordinate, e.half.forward)

section Times
variable (e : PassageCase) (τ : ℚ) (s : ℝ) (X : S48.StepData)
def at' (q : ℚ) : ℝ≥0 := Real.toNNReal ((q : ℝ) / s)
def T₁ : ℝ≥0 := at' s (τ - e.regime.outerBefore)
def S₁ : ℝ≥0 := at' s (τ - e.regime.eta)
def S₂ : ℝ≥0 := at' s (τ + e.regime.eta)
def T₂ : ℝ≥0 := at' s (τ + e.regime.outerAfter)
/-- The positions of the cuts; the last cut may be the end. -/
def low (a : S07.Side) : ℝ := bef X.branch a (T₁ e τ s)
def inn₁ (a : S07.Side) : ℝ := bef X.branch a (S₁ e τ s)
def inn₂ (a : S07.Side) : ℝ := bef X.branch a (S₂ e τ s)
def high (a : S07.Side) : ℝ := if (T₂ e τ s : ℝ≥0∞) < X.path.1 then bef X.branch a (T₂ e τ s) else en X.branch a
/-- The two heights at the base. -/
def mid (a : S07.Side) : ℝ := S07.sidePath X.path a (at' s τ)
/-- `v` and `D` in the unit of the disk. -/
def vv : ℝ := (e.regime.v : ℝ) / s
def DD : ℝ := (e.regime.D : ℝ) / s

/-- What the retained blocks and the buffers say about the four cuts, without the protected half. -/
structure Cut : Prop where
  win : Window X.branch (T₁ e τ s) (T₂ e τ s) (low e τ s X) (high e τ s X)
  live : (S₂ e τ s : ℝ≥0∞) < X.path.1
  lt : S₁ e τ s < S₂ e τ s
  first : ∀ a, inn₁ e τ s X a = aft X.branch a (S₁ e τ s)
  last : ∀ a, inn₂ e τ s X a = aft X.branch a (S₂ e τ s)
  lo_lt : ∀ a, low e τ s X a < inn₁ e τ s X a
  lt_hi : ∀ a, inn₂ e τ s X a < high e τ s X a
  osc : ∀ a, ∀ r ∈ Icc (inn₁ e τ s X a) (inn₂ e τ s X a), |ht X.branch a r - mid τ s X a| ≤ vv e s
  base : ∀ a, ∃ r ∈ Icc (inn₁ e τ s X a) (inn₂ e τ s X a), ht X.branch a r = mid τ s X a
  left : ∀ a, half e ≠ some (a, false) → ∃ r ∈ Icc (low e τ s X a) (inn₁ e τ s X a), ht X.branch a r ≤ mid τ s X a - 10 * DD e s
  right : ∀ a, half e ≠ some (a, true) → ∃ r ∈ Icc (inn₂ e τ s X a) (high e τ s X a), ht X.branch a r ≤ mid τ s X a - 10 * DD e s

/-- The gate of the protected half: for a helper the aperture of the jump `j` whose detached disk is the disk in use (at its low end `g₀`, at its high end
`g₁`), for an initial wall the old rim `[0,1]`. -/
structure Gated (y : ℕ → TargetedSample) (ρ : ℕ → ℝ) (σ : ℕ → ℕ → ℕ) (g₀ g₁ : ℝ) : Prop where
  past : ∀ a, half e = some (a, false) → 0 ≤ g₀ ∧ g₀ < g₁ ∧ g₁ ≤ low e τ s X a ∧ ht X.branch a g₀ ≤ mid τ s X a - 10 * DD e s ∧
    (∀ r ∈ Icc g₁ (low e τ s X a), mid τ s X a + 10 * DD e s ≤ ht X.branch a r) ∧ ∀ t p, Tip X.branch t a p → ¬ (g₀ < p ∧ p < g₁)
  future : ∀ a, half e = some (a, true) → g₀ ≤ en X.branch a ∧ g₁ < g₀ ∧ high e τ s X a ≤ g₁ ∧ ht X.branch a g₀ ≤ mid τ s X a - 10 * DD e s ∧
    (∀ r ∈ Icc (high e τ s X a) g₁, mid τ s X a + 10 * DD e s ≤ ht X.branch a r) ∧ ∀ t p, Tip X.branch t a p → ¬ (g₁ < p ∧ p < g₀)
  gates : Gates X.branch (half e) g₀ g₁
  used : e.hasHelper = true → ∃ j c, Pc X j c (sideOf e.half.coordinate) ∧ (∀ n, σ j n = ((y n).aperture e (ρ n)).step) ∧
    (e.half.forward = false → g₀ = bef X.branch (sideOf e.half.coordinate) c.time ∧ g₁ = aft X.branch (sideOf e.half.coordinate) c.time) ∧
    (e.half.forward = true → g₁ = bef X.branch (sideOf e.half.coordinate) c.time ∧ g₀ = aft X.branch (sideOf e.half.coordinate) c.time)
  wall : e.kind = .initialWall → g₀ = 0 ∧ g₁ = 1
end Times

section Join
variable {red : Bool} {d : ℕ} {e : PassageCase} {ρ : ℕ → ℝ} {w : ℕ → PalmSample × TargetedSample}
  {J : ∀ n, JoinedDisk (w n).2.main.1 (w n).2.main.2} {h : ∀ n, ST1.FlagSphere (ST1.representative (J n).sample.1).1.val → ST1.Sphere}
  {τ : ℚ} {s : ℝ} {X : S48.StepData} {view : ℂ → ST1.Sphere} {σ : ℕ → ℕ → ℕ} {g₀ g₁ : ℝ}

theorem Stage.rims (S : Stage red d e ρ w J h τ s X view σ) : Rims X := fun j c hc => (S.traced.kid j c hc).2.1

theorem Stage.nums (S : Stage red d e ρ w J h τ s X view σ) : 0 < vv e s ∧ 20 * vv e s < DD e s := by
  obtain ⟨-, -, -, -, v0, vD, -⟩ := S.valid.1
  have hs := S.traced.size_pos
  have v0' : (0:ℝ) < e.regime.v := by exact_mod_cast v0
  have vD' : 20 * (e.regime.v:ℝ) < e.regime.D := by exact_mod_cast vD
  refine ⟨div_pos v0' hs, ?_⟩
  unfold vv DD
  rw [← mul_div_assoc]; exact div_lt_div_of_pos_right vD' hs

/-- **The numbers of the records are a `Field`.** -/
theorem Stage.field (S : Stage red d e ρ w J h τ s X view σ) (C : Cut e τ s X) {y : ℕ → TargetedSample} {ρ' : ℕ → ℝ} (D : Gated e τ s X y ρ' σ g₀ g₁) :
    Field X.branch (T₁ e τ s) (T₂ e τ s) (S₁ e τ s) (S₂ e τ s) (low e τ s X) (high e τ s X) (inn₁ e τ s X) (inn₂ e τ s X) (mid τ s X) (vv e s) (DD e s)
      (half e) g₀ g₁ where
  lab := S.traced.geometry.2.2.1
  pol := S.traced.geometry.2.2.2.1
  win := C.win
  k_pos := S.nums.1
  room := S.nums.2
  live := C.live
  le := C.lt.le
  first a := ⟨rfl, C.first a⟩
  last a := ⟨rfl, C.last a⟩
  lo_lt := C.lo_lt
  lt_hi := C.lt_hi
  osc := C.osc
  left := C.left
  right := C.right
  gate_left := D.past
  gate_right := D.future
end Join

end CriticalFK.P2012
