import CriticalFK.P2185Ring
import CriticalFK.P2185Quiet

/-! P2185, finite maps, part 2: the words `Sits`, `Held` in which the way of a slot through the finite maps is cut into independent steps, and `Meets` from these steps (`meets_of`), by induction on `Fix`.
* `Sits x ω b r q`: at late stages all edges of the rim of the finite caller b at the positions near r (from the root, in the unit of the scale) are near the point q of the sphere.
* `Held x ω b s τ H q`: the same for the slots of the side s with heights near H (from the target), just before the step which belongs to the jump of b at the time τ. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2185
open I01 P598 P2067 P1645 P2114 P2069
open P1153 (path)
open P2036 (nd)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {D : K13.Data} {V : S12.Address → K13.Visit}

/-- **The position r of the rim of the finite callers b converges to the point q.** -/
def Sits (x : RawSurfaceData Ω) (ω : Ω) (b : S12.Address) (r : ℝ) (q : ST1.Sphere) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ᶠ j in atTop, ∀ c, finiteCaller (x.primary.finite j ω) b = some c → ∀ (i v : ℕ), c.disk.boundary[i]? = some v →
    |(i : ℝ) / x.primary.scale j - r| < δ → Close x ω j v q ε

/-- **The slot of height H of the side s, just before the jump at τ, converges to the point q.** I j is the number of the step of the finite map which belongs to τ, and the state number I j is the one before this step. -/
def Held (x : RawSurfaceData Ω) (ω : Ω) (b : S12.Address) (s : F14.Side) (τ : ℝ≥0) (H : ℝ) (q : ST1.Sphere) : Prop :=
  ∀ I : ℕ → ℕ, P1374.At x.primary ω b (nd (surfaceInput x ω) b) I τ → ∀ ε > 0, ∃ δ > 0, ∀ᶠ j in atTop, ∀ z, requestState (x.primary.finite j ω) b (I j) = some z →
    ∀ (g v : ℕ), (z.frame.sideList s)[g]? = some v → |(g : ℝ) / x.primary.scale j - H| < δ → Close x ω j v q ε

/-- The rings: rims of the two roots, and of the disk inside a ring. -/
structure Rings (x : RawSurfaceData Ω) (ω : Ω) (D : K13.Data) (V : S12.Address → K13.Visit) : Prop where
  blue : ∀ p c, nodeAt (surfaceInput x ω) [] = some p → 0 < c → c < 1 → Sits x ω [] (c * perimOf p) (ringPath (surfaceInput x ω) D V [] c)
  red : ∀ p c, nodeAt (surfaceInput x ω) [0] = some p → 0 < c → c < 1 → Sits x ω [0] ((1 - c) * perimOf p) (ringPath (surfaceInput x ω) D V [] c)
  whole : ∀ b n s τ L c, Kid (surfaceInput x ω) b n s τ true L → 0 < c → c < 1 → Sits x ω (kid b n) (onRing s L c) (ringPath (surfaceInput x ω) D V (kid b n) c)

/-- Slots which are there from the start of b. -/
def Olds (x : RawSurfaceData Ω) (ω : Ω) : Prop := ∀ b p n s τ L r q, nodeAt (surfaceInput x ω) b = some p → Kid (surfaceInput x ω) b n s τ false L → Sits x ω b r q → r ∈ Ioo 0 (perimOf p) → r ≠ aimOf p →
  fall s (perimOf p) (aimOf p) r < lowLim (path p) s origin (τ,false) → Held x ω b s τ (fall s (perimOf p) (aimOf p) r) q

/-- Slots which come with a ring. -/
def News (x : RawSurfaceData Ω) (ω : Ω) (D : K13.Data) (V : S12.Address → K13.Visit) : Prop := ∀ b p n s τ L m ρ M c, nodeAt (surfaceInput x ω) b = some p → Kid (surfaceInput x ω) b n s τ false L →
  Kid (surfaceInput x ω) b m s ρ true M → 0 < c → c < 1 → Le (ρ,true) (τ,false) → sideVal (path p) s ρ - c * M < lowLim (path p) s (ρ,true) (τ,false) →
  Held x ω b s τ (sideVal (path p) s ρ - c * M) (ringPath (surfaceInput x ω) D V (kid b m) c)

/-- The rim of a bridge child is a piece of the side. -/
def Births (x : RawSurfaceData Ω) (ω : Ω) : Prop := ∀ b p n s τ L H q, nodeAt (surfaceInput x ω) b = some p → Kid (surfaceInput x ω) b n s τ false L → Held x ω b s τ H q →
  sideVal (path p) s τ < H → H < valAt (path p) s (τ,false) → Sits x ω (kid b n) (onKid s (valAt (path p) s (τ,false)) (sideVal (path p) s τ) H) q

/-- An inner position of the rim is a point of the cell. -/
def Cells (x : RawSurfaceData Ω) (ω : Ω) : Prop := ∀ b p r q, nodeAt (surfaceInput x ω) b = some p → r ∈ Ioo 0 (perimOf p) → Sits x ω b r q → q ∈ P598.core .marks (surfaceInput x ω) b

theorem kid_node {v : SurfaceInput} {b n s τ f L p} (h : Kid v b n s τ f L) (hp : nodeAt v (kid b n) = some p) : perimOf p = L := by
  obtain ⟨-, c, h1, -, h2⟩ := h
  cases h1.symm.trans hp; exact h2

/-- Every place of a rim which comes from a ring is an inner place, and converges to the point of the ring. -/
theorem sits_of (hp : ∀ b p, nodeAt (surfaceInput x ω) b = some p → 0 < perimOf p) (h1 : Rings x ω D V) (h2 : Olds x ω) (h3 : News x ω D V) (h4 : Births x ω) {b r d c} (h : Fix (surfaceInput x ω) b r d c) :
    (∀ p, nodeAt (surfaceInput x ω) b = some p → r ∈ Ioo 0 (perimOf p)) ∧ Sits x ω b r (ringPath (surfaceInput x ω) D V d c) := by
  have inner : ∀ {b p n s τ L H}, nodeAt (surfaceInput x ω) b = some p → Kid (surfaceInput x ω) b n s τ false L → sideVal (path p) s τ < H → H < valAt (path p) s (τ,false) →
      ∀ p', nodeAt (surfaceInput x ω) (kid b n) = some p' → onKid s (valAt (path p) s (τ,false)) (sideVal (path p) s τ) H ∈ Ioo 0 (perimOf p') := by
    intro b p n s τ L H hp hn a1 a2 p' hp'
    have e : valAt (path p) s (τ,false) = sideVal (path p) s τ + L := by
      have := jump_left hn hp
      simpa [valAt] using this
    rw [kid_node hn hp']
    cases s <;> simp only [onKid] <;> constructor <;> linarith
  induction h with
  | @blue p c a1 a2 a3 =>
    refine ⟨fun p' h' => ?_, h1.blue p c a1 a2 a3⟩
    cases a1.symm.trans h'
    have := hp _ _ a1
    exact ⟨by positivity, by nlinarith⟩
  | @red p c a1 a2 a3 =>
    refine ⟨fun p' h' => ?_, h1.red p c a1 a2 a3⟩
    cases a1.symm.trans h'
    have := hp _ _ a1
    exact ⟨mul_pos (by linarith) this, by nlinarith⟩
  | @whole b n s τ L c a1 a2 a3 =>
    refine ⟨fun p' h' => ?_, h1.whole b n s τ L c a1 a2 a3⟩
    have := hp _ _ h'
    rw [kid_node a1 h'] at this ⊢
    cases s <;> simp only [onRing] <;> constructor <;> nlinarith
  | old hb hn _ a1 a2 a3 a4 ih =>
    exact ⟨inner hb hn a3 a4, h4 _ _ _ _ _ _ _ _ hb hn (h2 _ _ _ _ _ _ _ _ hb hn ih.2 (ih.1 _ hb) a1 a2) a3 a4⟩
  | new hb hn hm a1 a2 a3 a4 a5 a6 =>
    exact ⟨inner hb hn a5 a6, h4 _ _ _ _ _ _ _ _ hb hn (h3 _ _ _ _ _ _ _ _ _ _ hb hn hm a1 a2 a3 a4) a5 a6⟩

/-- **`Meets` from the steps through the finite maps.** -/
theorem meets_of (hf : P2066.Facts (surfaceInput x ω)) (hp : ∀ b p, nodeAt (surfaceInput x ω) b = some p → 0 < perimOf p) (h1 : Rings x ω D V) (h2 : Olds x ω) (h3 : News x ω D V) (h4 : Births x ω) (h5 : Cells x ω) :
    Meets (surfaceInput x ω) D V := fun b r d c h => by
  obtain ⟨a1, a2⟩ := sits_of hp h1 h2 h3 h4 h
  exact h5 b _ r _ (hf.node_at b) (a1 _ (hf.node_at b)) a2

end CriticalFK.P2185
