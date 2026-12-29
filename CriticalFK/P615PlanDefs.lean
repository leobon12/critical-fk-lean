import CriticalFK.S49Statements2

/-! P615, interfaces of the plan for `E2_first`, `E2_deep`. A core is a marked disk with its loops.
All "almost every" sets for the family `coreLaw l`, `l > 0`, are Borel sets which do not depend on `l`: they are used under mixtures over `l`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical
namespace CriticalFK.P615
open S49 ST3

/-! ## Cuts of one core -/

/-- `L` is a loop of depth `n` around the mark of the core `y`; its cut at the root `z` has the outside `O` and the inside `I`. -/
def Hole (n : ℕ) (y : Core) (L : Loop) (z : ℂ) (O : Rim) (I : Core) : Prop :=
  (∃ i : Occurrence y.2, occurrenceLoop i = L) ∧ (y.2, L) ∈ aroundAt n ∧ LoopHole pWin (pt 1) y.1 y.2 L z O I

/-- `E2_hole` for the loops of all depths. -/
def HoleAll : Prop := ∀ l : ℝ, 0 < l → ∀ᵐ x ∂(discLaw 2 l).prod nest, ∀ i : Occurrence x.2, S08.surroundsZero (occurrenceLoop i) →
  ∀ p ∈ flat (occurrenceLoop i).trace, ∃ O I, LoopHole pWin (pt 1) x.1 x.2 (occurrenceLoop i) p O I

/-- A Borel set of cores which has full measure for every perimeter. -/
def Full (E : Set Core) : Prop := MeasurableSet E ∧ ∀ l : ℝ, 0 < l → ∀ᵐ y ∂coreLaw l, y ∈ E

/-- **A measurable reader of the cuts of depth `n`**: the loop, a root on it, the cut at any root, the chart of the inside, the point at the fraction `t` of the length from a root. -/
structure CutReader (n : ℕ) where
  loop : Core → Loop
  base : Core → ℂ
  cut : Core × ℂ → Rim × Core
  pos : Core × ℂ × ℝ → ℂ
  chart : (Core × ℂ) × ℂ → ℂ
  good : Set Core
  mloop : Measurable loop
  mbase : Measurable base
  mcut : Measurable cut
  mpos : Measurable pos
  mchart : Measurable chart
  full : Full good
  count : ∀ y ∈ good, counting (aroundAt n) y.2 = Measure.dirac (loop y)
  mbas : ∀ y ∈ good, base y ∈ flat (loop y).trace
  hole : ∀ y ∈ good, ∀ z ∈ flat (loop y).trace, Hole n y (loop y) z (cut (y, z)).1 (cut (y, z)).2
  ring : ∀ y ∈ good, ∀ z ∈ flat (loop y).trace, RingChart 0 (inside (loop y)) (flat (loop y).trace) z fun u => chart ((y, z), u)
  point : ∀ y ∈ good, ∀ z ∈ flat (loop y).trace, ∀ t ∈ Ico (0 : ℝ) 1,
    pos (y, z, t) = chart ((y, z), label 2 (cut (y, z)).2.1 t) ∧ pos (y, z, t) ∈ flat (loop y).trace

/-- Area of the outside. -/
def rimArea (O : Rim) : ℝ≥0∞ := ⨆ n, if ‖O.1‖ ≤ radius n then mass 2 (O.2.1 n) else 0

/-- The areas of the two sides of a cut. -/
def AreaSplit : Prop := ∀ n, ∃ E, Full E ∧ ∀ y ∈ E, ∀ L z O I, Hole n y L z O I →
  rimArea O < ⊤ ∧ 0 < mass 2 I.1 ∧ mass 2 I.1 ≤ mass 2 y.1 ∧ mass 2 y.1 ≤ rimArea O + mass 2 I.1

/-- `z₁` is the point at the fraction `t` of the length of `L` from `z`, read from inside. -/
def AtLabel (L : Loop) (z : ℂ) (I : Core) (t : ℝ) (z₁ : ℂ) : Prop :=
  ∃ b, RingChart 0 (inside L) (flat L.trace) z b ∧ z₁ = b (label 2 I.1 t)

/-! ## One round -/

/-- The marked half-plane as a core, in the chart of its mark. -/
def view (R : Reader) (p : MDuo) : Core := discView p.2 (p.1.1, R.disk p.1)
/-- Total boundary length. -/
def tot (h : HField) : ℝ := (S41.sideLens 2 h).1 + (S41.sideLens 2 h).2
/-- What is known outside the disk `σ`: the length of the whole surface, all other pieces, the two lengths of the disk. -/
abbrev Dat := ℝ × (ℕ × Side × ℕ → Option (ℝ × Option S44.Duo)) × (ℝ × ℝ)
def dat (s : Side) (σ : List ℕ) (x : S44.Duo) : Dat :=
  (tot x.1, offPath s σ x, (S44.cell s x σ).elim 0 fun v => S41.sideLens 2 v.duo.1)
/-- Inverse of `rootH w`. -/
def rootBack (w ζ : ℂ) : ℂ := star w * (w - ζ) / (w * (star w - ζ))
/-- The chart of the disk `σ` around the mark `p`, from the unit disk of `view (content p)` into that of `view p`. -/
def incl (s : Side) (σ : List ℕ) (p : MDuo) (u : ℂ) : ℂ := (S44.cell s p.1 σ).elim 0 fun v =>
  rootBack p.2 (localCoord v.chart (rootH (content s σ p).2 u))

/-- **The laws of one round.** `outer`: E2_marks with loops. `cells`: given `dat`, the disk around the mark is a fresh core of its perimeter; the
weight disappears because `D_2(a,b)` has the mass `(a+b)⁻²` and is `(a+b)⁻² D°(a+b)` with a mark. -/
structure RoundLaw (R : Reader) : Prop where
  sfin : SFinite markedLaw
  mdat : ∀ s σ, σ ≠ [] → AEMeasurable (dat s σ) S44.duoLaw ∧ NullMeasurableSet {x | (S44.cell s x σ).isSome} S44.duoLaw
  mview : AEMeasurable (view R) markedLaw
  outer : ∀ Φ : ℝ × Core → ℝ≥0∞, Measurable Φ → ∫⁻ p, Φ (tot p.1.1, view R p) ∂markedLaw =
    ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal l⁻¹ * ∫⁻ y, Φ (l, y) ∂coreLaw l
  whole : ∀ Φ : ℝ → ℝ≥0∞, Measurable Φ → ∫⁻ x, Φ (tot x.1) * wholeLen x ^ 2 ∂S44.duoLaw = ∫⁻ l in Ioi (0 : ℝ), Φ l * ENNReal.ofReal l
  len : ∀ᵐ x ∂S44.duoLaw, wholeLen x = ENNReal.ofReal (tot x.1) ∧ 0 < tot x.1 ∧
    ∀ s σ v, S44.cell s x σ = some v → wholeLen v.duo = ENNReal.ofReal (tot v.duo.1) ∧ 0 < tot v.duo.1
  mcell : ∀ (s : Side) (σ : List ℕ), σ ≠ [] → NullMeasurableSet (At s σ) markedLaw ∧
    AEMeasurable (fun p : MDuo => dat s σ p.1) (markedLaw.restrict (At s σ)) ∧
    AEMeasurable (fun p => view R (content s σ p)) (markedLaw.restrict (At s σ)) ∧
    ∃ k : MDuo × ℂ → ℂ, Measurable k ∧ ∀ᵐ p ∂markedLaw.restrict (At s σ), ∀ u, ‖u‖ < 1 ∨ u = 1 → k (p, u) = incl s σ p u
  cells : ∀ (s : Side) (σ : List ℕ), σ ≠ [] → ∀ Φ : Dat × Core → ℝ≥0∞, Measurable Φ →
    ∫⁻ p in At s σ, Φ (dat s σ p.1, view R (content s σ p)) ∂markedLaw =
      ∫⁻ x, (S44.cell s x σ).elim 0 (fun v => ∫⁻ y, Φ (dat s σ x, y) ∂coreLaw (tot v.duo.1)) ∂S44.duoLaw

/-- The ways to all disks are good, with the class `𝒞` of traces. -/
def PathsGood (R : Reader) (𝒞 : Set (Set ℂ)) : Prop :=
  ∀ᵐ x ∂S44.duoLaw, ∀ s σ v, S44.cell s x σ = some v → GoodPath R 𝒞 s σ x

/-- **Even levels**: the disk around the mark is the inside of the first loop, and the outside is a function of `dat`. -/
def EvenStep (R : Reader) : Prop := ∃ E : Set MDuo, (∀ᵐ p ∂markedLaw, p ∈ E) ∧ ∀ s σ, σ ≠ [] → Even σ.length → ∀ p ∈ E, p ∈ At s σ →
  (∃ L O, Hole 0 (view R p) L (incl s σ p 1) O (view R (content s σ p))) ∧
  ∀ p' ∈ E, p' ∈ At s σ → dat s σ p.1 = dat s σ p'.1 → ∀ L O I L' O' I',
    Hole 0 (view R p) L (incl s σ p 1) O I → Hole 0 (view R p') L' (incl s σ p' 1) O' I' → O = O'

/-- **Odd levels**: the first loop is the one of the disk around the mark, and its outside is a function of `dat` and of its outside in this disk. -/
def OddStep (R : Reader) : Prop := ∃ E : Set MDuo, (∀ᵐ p ∂markedLaw, p ∈ E) ∧ ∀ s σ, ¬ Even σ.length → ∀ p ∈ E, p ∈ At s σ →
  (∀ L z O I, Hole 0 (view R (content s σ p)) L z O I →
    ∃ L₁ O₁, Hole 0 (view R p) L₁ (incl s σ p z) O₁ I ∧ rimArea O ≤ rimArea O₁ ∧
      ∀ t z₁, AtLabel L z I t z₁ → AtLabel L₁ (incl s σ p z) I t (incl s σ p z₁)) ∧
  ∀ p' ∈ E, p' ∈ At s σ → dat s σ p.1 = dat s σ p'.1 → ∀ L L' z z' O I I' L₁ L₁' O₁ O₁' I₁ I₁',
    Hole 0 (view R (content s σ p)) L z O I → Hole 0 (view R (content s σ p')) L' z' O I' →
    Hole 0 (view R p) L₁ (incl s σ p z) O₁ I₁ → Hole 0 (view R p') L₁' (incl s σ p' z') O₁' I₁' → O₁ = O₁'

/-- **Another root**: the outside and the inside at the new root are functions of the ones at the old root; the law of a core does not change. -/
def Turning : Prop :=
  (∀ n y y' L L' z z' O I I' t z₁ z₁' O₁ O₁' I₁ I₁', t ∈ Ico (0 : ℝ) 1 → Hole n y L z O I → Hole n y' L' z' O I' →
    AtLabel L z I t z₁ → AtLabel L' z' I' t z₁' → Hole n y L z₁ O₁ I₁ → Hole n y' L' z₁' O₁' I₁' → O₁ = O₁') ∧
  ∃ (T : Core × ℝ → Core) (E : Set Core), Measurable T ∧ Full E ∧
    (∀ l : ℝ, 0 < l → ∀ t ∈ Ico (0 : ℝ) 1, (coreLaw l).map (fun I => T (I, t)) = coreLaw l) ∧
    ∀ I ∈ E, ∀ n y L z O t z₁ O₁ I₁, t ∈ Ico (0 : ℝ) 1 → Hole n y L z O I → AtLabel L z I t z₁ → Hole n y L z₁ O₁ I₁ → I₁ = T (I, t)

/-! ## Loops inside each other -/

/-- **From depth `n` to depth `n+1`**: the first loop of the inside, and its outside as a function of the two outsides. -/
def NestStep (n : ℕ) : Prop := ∃ E E' : Set Core, Full E ∧ Full E' ∧
  (∀ y ∈ E, ∀ L z O I a M ζ U V, Hole n y L z O I → RingChart 0 (inside L) (flat L.trace) z a → I ∈ E' → Hole 0 I M ζ U V →
    ∃ M₁ U₁, Hole (n + 1) y M₁ (a ζ) U₁ V ∧ ∀ t ζ₁, AtLabel M ζ V t ζ₁ → AtLabel M₁ (a ζ) V t (a ζ₁)) ∧
  ∀ y ∈ E, ∀ y' ∈ E, ∀ L L' z z' O I I' a a' M M' ζ ζ' U V V' M₁ M₁' U₁ U₁' V₁ V₁',
    Hole n y L z O I → Hole n y' L' z' O I' → RingChart 0 (inside L) (flat L.trace) z a → RingChart 0 (inside L') (flat L'.trace) z' a' →
    I ∈ E' → I' ∈ E' → Hole 0 I M ζ U V → Hole 0 I' M' ζ' U V' →
    Hole (n + 1) y M₁ (a ζ) U₁ V₁ → Hole (n + 1) y' M₁' (a' ζ') U₁' V₁' → U₁ = U₁'

end CriticalFK.P615
