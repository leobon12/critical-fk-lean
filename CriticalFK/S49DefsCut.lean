import CriticalFK.S49Defs

/-! S49, definitions 2: a surface cut along a loop around the mark 0.

Both sides of the loop `L` are read in ring charts `r < |u| < 1` whose unit circle is `L`, with the same point `p` of `L` at 1 (`RingChart`; such
a chart is unique). Inside: `r = 0`. Outside, in the unit disk: a ring `r > 0`, whose inner circle is the unit circle of the disk; the
root of the disk sits at a point `q` with `|q| = r`. Outside, on the sphere: `r = 0`, the mark ∞ sits at `q = 0`.
So the outside is a point `q` and a field on `|q| < |u| < 1`. This random domain is written as the family of the restrictions to the rings
`radius n < |u| < 1` with `|q| ≤ radius n` (0 for the other `n`).

"Given the outside, the inside is a free disk" (`InsideFree`) is one identity of integrals. It needs no conditional law and no quotient
space, it is linear in the law, so it can be added over countably many cases, and it passes to limits. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.S49
open ST3 (LoopCollection Loop Occurrence occurrenceLoop loopInterior)

/-! ## Loops through a chart -/

/-- `Δ` consists of the loops of `Γ` in the closed or open region `U`, read through the chart `F` of `U` on `A`. -/
def LoopsBy (F : SphereMap) (A U : Set Sph) (Γ Δ : LoopCollection) : Prop :=
  ∃ b : Occurrence Δ ≃ {i : Occurrence Γ // (occurrenceLoop i).trace ⊆ U}, ∀ i,
    (occurrenceLoop i).IsSimple ∧ (occurrenceLoop i).trace ⊆ A ∧ (occurrenceLoop (b i).1).trace = F '' (occurrenceLoop i).trace

/-- The same for a chart between plane domains. -/
abbrev LoopsThrough (f : ℂ → ℂ) (A : Set ℂ) (U : Set Sph) : LoopCollection → LoopCollection → Prop := LoopsBy (atInfinity f) (pt '' A) U

/-- The component of ∞ in the complement. -/
def outer (L : Loop) : Set Sph := connectedComponentIn L.traceᶜ pole

/-! ## Charts of the two sides -/

/-- The conformal map `a` of the ring `r < |u| < 1` onto `U`, continuous up to the unit circle, which it maps onto the curve `L`, `1 ↦ p`. -/
structure RingChart (r : ℝ) (U L : Set ℂ) (p : ℂ) (a : ℂ → ℂ) : Prop where
  radius : 0 ≤ r ∧ r < 1
  hol : DifferentiableOn ℂ a (ring r)
  cont : ContinuousOn a (ring r ∪ S04.boundaryCircle)
  inj : InjOn a (ring r ∪ S04.boundaryCircle)
  image : a '' ring r = U
  edge : a '' S04.boundaryCircle = L
  root : a 1 = p

/-- 0 and all rationals of `[0,1)`. -/
def radius : ℕ → ℝ
  | 0 => 0
  | n + 1 => Int.fract (((Encodable.decode n : Option ℚ).getD 0 : ℚ) : ℝ)

/-- A disk with its loops: field on the punctured disk (root 1, mark 0). -/
abbrev Core := PField × LoopCollection
/-- The outside of a loop: the point `q`, the field on `|q| < |u| < 1` through its restrictions, the loops. -/
abbrev Rim := ℂ × (∀ n, Fld (ringWin (radius n))) × LoopCollection

def rimFields {W : Window} (a : ℂ → ℂ) (q : ℂ) (h : Fld W) (n : ℕ) : Fld (ringWin (radius n)) :=
  if ‖q‖ ≤ radius n then chg 2 (ringWin (radius n)) a h else 0

/-- On the sphere the outside is again a disk with its loops. -/
def Rim.core (O : Rim) : Core := (O.2.1 0, O.2.2)

/-- The inside of a loop, without the mark. -/
def inside (L : Loop) : Set ℂ := flat (loopInterior L) \ {0}
/-- The part of the domain outside a loop. -/
def outside (W : Window) (L : Loop) : Set ℂ := points W ∩ flat (outer L)

/-- **The cut at the loop `L` with the root `p`**: `O` is the outside, `I` the inside of `L` in the surface `(h, Γ)` on `W`, whose own outer root is
`ρ`. (`W` the punctured disk and `ρ = 1`, or `W = ℂ \ {0}` and `ρ = ∞`.) The areas and lengths of the sides are the ones of the surface: for a
loop which is independent of the field this holds almost surely. -/
structure LoopHole (W : Window) (ρ : Sph) (h : Fld W) (Γ : LoopCollection) (L : Loop) (p : ℂ) (O : Rim) (I : Core) : Prop where
  simple : L.IsSimple
  around : S08.surroundsZero L
  sub : L.trace ⊆ pt '' points W
  inner : ∃ b, RingChart 0 (inside L) (flat L.trace) p b ∧ I.1 = chg 2 pWin b h ∧ LoopsThrough b (ring 0) (pt '' inside L) Γ I.2 ∧
    (S41.area 2 I.1).map b = (S41.area 2 h).restrict (inside L)
  outer : ∃ a, RingChart ‖O.1‖ (outside W L) (flat L.trace) p a ∧
    Tendsto (fun u => pt (a u)) (𝓝[ring ‖O.1‖] O.1) (𝓝 ρ) ∧ O.2.1 = rimFields a O.1 h ∧
    LoopsThrough a (ring ‖O.1‖) (pt '' outside W L) Γ O.2.2 ∧ ∀ n, ‖O.1‖ ≤ radius n →
      (S41.area 2 (O.2.1 n)).map a = (S41.area 2 h).restrict (a '' ring (radius n))
  /-- the lengths of `L` from the two sides agree: the point at the fraction `t` from inside is the point at `-t` from outside -/
  match_len : ∀ n, ‖O.1‖ ≤ radius n → perim 2 (O.2.1 n) = perim 2 I.1 ∧
    ∀ a b, RingChart ‖O.1‖ (outside W L) (flat L.trace) p a → RingChart 0 (inside L) (flat L.trace) p b →
      ∀ t : ℝ, b (label 2 I.1 t) = a (label 2 (O.2.1 n) (-t))
  finite : (0 < perim 2 I.1 ∧ perim 2 I.1 < ⊤ ∧ mass 2 I.1 < ⊤) ∧
    S04.CircleLength (circleLen 2 I.1) (perim 2 I.1).toReal

/-! ## Laws of cuts -/

/-- Surface with loops, a loop, a root on it, outside, inside. -/
abbrev Rec (W : Window) := ((Fld W × LoopCollection) × Loop) × ℂ × Rim × Core
namespace Rec
variable {W : Window}
def rim (r : Rec W) : Rim := r.2.2.1
def core (r : Rec W) : Core := r.2.2.2
/-- The chart of the inside. -/
def chart (r : Rec W) : ℂ → ℂ := Classical.epsilon (RingChart 0 (inside r.1.2) (flat r.1.2.trace) r.2.1)
end Rec

/-- Number of loops of `Γ` around 0 which surround `L`. -/
def depth (Γ : LoopCollection) (L : Loop) : ℕ∞ :=
  {i : Occurrence Γ | S08.surroundsZero (occurrenceLoop i) ∧ L.trace ⊆ loopInterior (occurrenceLoop i)}.encard

/-- All loops around 0; those of depth `n`. -/
def around : Set (LoopCollection × Loop) := {p | S08.surroundsZero p.2}
def aroundAt (n : ℕ) : Set (LoopCollection × Loop) := {p | S08.surroundsZero p.2 ∧ depth p.1 p.2 = n}

/-- Counting measure on the loops of the kind `N`. -/
def counting (N : Set (LoopCollection × Loop)) (Γ : LoopCollection) : Measure Loop := (S08.loopCounting Γ).restrict {L | (Γ, L) ∈ N}

/-- **Law of a cut**: a field with the law `M`, independent loops with the law `ν`, a counted loop of the kind `N`, a root chosen by length on it.
These clauses determine `J` (`Cut_unique`). -/
structure CutLaw (W : Window) (ρ : Sph) (M : Measure (Fld W)) (ν : Measure LoopCollection) (N : Set (LoopCollection × Loop))
    (J : Measure (Rec W)) : Prop where
  count : Measurable (counting N)
  base : J.map Prod.fst = (M.prod ν).bind fun x => (counting N x.2).map (Prod.mk x)
  meas : AEMeasurable (fun r : Rec W => r.1) J ∧ AEMeasurable (fun r : Rec W => r.2.1) J ∧ AEMeasurable Rec.rim J ∧ AEMeasurable Rec.core J
  valid : ∀ᵐ r ∂J, LoopHole W ρ r.1.1.1 r.1.1.2 r.1.2 r.2.1 r.rim r.core
  uniform : ∀ G : ((Fld W × LoopCollection) × Loop) × ℂ → ℝ≥0∞, Measurable G →
    ∫⁻ r, G (r.1, r.2.1) ∂J = ∫⁻ r, (∫⁻ t in Ico (0 : ℝ) 1, G (r.1, r.chart (label 2 r.core.1 t))) ∂J

/-! ## A free inside -/

/-- `D°(l)` with an independent nested CLE4. -/
def coreLaw (l : ℝ) : Measure Core := (discLaw 2 l).prod nest

/-- A positive function of the area with finite mean: `D°(l)` is infinite, because of large areas. -/
def gauge {U : Window} (h : Fld U) : ℝ≥0∞ := (1 + mass 2 h)⁻¹
/-- `∫ l² v⁻¹ (1+v)⁻¹ exp(-l²/v) dv`, between 0 and ∞. -/
def gaugeMass (l : ℝ) : ℝ≥0∞ := ∫⁻ h, gauge h ∂discLaw 2 l

/-- Replace the disk by a fresh one with the same perimeter. -/
def refresh (G : Core → ℝ≥0∞) (I : Core) : ℝ≥0∞ :=
  gauge I.1 / gaugeMass (perim 2 I.1).toReal * ∫⁻ I', G I' ∂coreLaw (perim 2 I.1).toReal

/-- **Given the outside, the inside is the free disk of its perimeter.** Equivalent (the perimeter is a function of the outside): the law of (outside,
inside) is `ν(dO) coreLaw (length of O)`, with `ν(dO) = ∫ gauge / gaugeMass`. -/
def InsideFree {W : Window} (J : Measure (Rec W)) : Prop := ∀ (F : Rim → ℝ≥0∞) (G : Core → ℝ≥0∞), Measurable F → Measurable G →
  ∫⁻ r, F r.rim * G r.core ∂J = ∫⁻ r, F r.rim * refresh G r.core ∂J

/-- **The product formula with density `C l⁻⁵`** for the two sides of the loops of the sphere. -/
def PairLaw (C : ℝ) (J : Measure (Rec deletedPlane)) : Prop := ∀ G : Core × Core → ℝ≥0∞, Measurable G →
  ∫⁻ r, G (r.rim.core, r.core) ∂J =
    ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (C * l ^ (-5 : ℝ)) * ∫⁻ y, G y ∂(coreLaw l).prod (coreLaw l)

/-- The cuts of the marked disk and of the sphere. -/
abbrev DiskCut (l : ℝ) (N : Set (LoopCollection × Loop)) : Measure (Rec pWin) → Prop := CutLaw pWin (pt 1) (discLaw 2 l) nest N
abbrev SphereCut : Measure (Rec deletedPlane) → Prop := CutLaw deletedPlane pole twoEnded whole around

/-! ## Inversion -/

def inv (z : ℂ) : ℂ := z⁻¹
def invSphere : Sph → Sph := fun x => if x = pole then pt 0 else if x = pt 0 then pole else pt (value x)⁻¹
/-- `r'` is the cut `r` seen after `z ↦ 1/z`: the two sides change places. -/
structure Flipped (r r' : Rec deletedPlane) : Prop where
  field : r'.1.1.1 = chg 2 deletedPlane inv r.1.1.1
  loops : ∃ b : Occurrence r'.1.1.2 ≃ Occurrence r.1.1.2, ∀ i, (occurrenceLoop (b i)).trace = invSphere '' (occurrenceLoop i).trace
  loop : r'.1.2.trace = invSphere '' r.1.2.trace ∧ r'.2.1 = r.2.1⁻¹
  sides : r'.core = r.rim.core ∧ r'.rim.core = r.core

/-! ## Checks -/

theorem radius_zero : radius 0 = 0 := rfl
theorem radius_mem (n : ℕ) : radius n ∈ Ico (0 : ℝ) 1 := by
  cases n with
  | zero => simp [radius]
  | succ n => exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
theorem radius_surj (q : ℚ) (h0 : 0 ≤ q) (h1 : q < 1) : ∃ n, radius n = q := by
  refine ⟨Encodable.encode q + 1, ?_⟩
  simp only [radius, Encodable.encodek, Option.getD_some]
  exact Int.fract_eq_self.2 ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩
example (W : Window) (a : ℂ → ℂ) (h : Fld W) (Γ : LoopCollection) : Rim.core (0, rimFields a 0 h, Γ) = (chg 2 pWin a h, Γ) := by
  show (rimFields a 0 h 0, Γ) = _
  rw [rimFields, ite_eq_left (by simp [radius])]; rfl
/-- The identity is the chart of the punctured disk. -/
example : RingChart 0 (ring 0) S04.boundaryCircle 1 id where
  radius := by norm_num
  hol := differentiableOn_id
  cont := continuousOn_id
  inj := injOn_id _
  image := image_id _
  edge := image_id _
  root := rfl
/-- The identity of a free inside is linear in the law. -/
theorem InsideFree.sum {W : Window} {J : ℕ → Measure (Rec W)} (h : ∀ n, InsideFree (J n)) : InsideFree (Measure.sum J) := by
  intro F G hF hG
  rw [lintegral_sum_measure, lintegral_sum_measure]
  exact tsum_congr fun n => h n F G hF hG

end CriticalFK.S49
