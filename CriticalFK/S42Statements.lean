import CriticalFK.S42Defs

/-!
# S42, statements: packets Q10, Q11, Q12

Lemma 5.1, page 52 of the paper.
Glue: `S42Glue.lean`. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.S42

/-! ## Q10: the equation (E*) -/

/-- The kernel identity `∫_0^∞ dx x^{-1/2}/(x+β) = π β^{-1/2}`: `A sqrt β` with `A² = πC` solves (E*) with value 0 at 0. From: nothing. -/
def Q10_power : Prop := ∀ C : ℝ, 0 < C → EStar C fun β => Real.sqrt (Real.pi * C * β)

/-- Every positive solution grows like `sqrt (πC β)`. From: `Q10_power`; `r⁺ r⁻ = πC` for the limits of `φ/√β`, a translation limit
in `log β` and the strict positivity of the kernel. -/
def Q10_growth : Prop := ∀ (C : ℝ) (φ : ℝ → ℝ), 0 < C → Measurable φ → (∀ β, 0 ≤ β → 0 < φ β) → EStar C φ →
  Tendsto (fun β => φ β / Real.sqrt β) atTop (𝓝 (Real.sqrt (Real.pi * C)))

/-- **Uniqueness**: a positive solution is determined by `C` and its value at 0. From: `Q10_growth` (the ratio of two solutions tends
to 1 at 0 and at `∞`; at the maximum of `|log ratio|` the equation, which reverses the order, gives a contradiction). -/
def Q10_unique : Prop := ∀ (C : ℝ) (φ ψ : ℝ → ℝ), 0 < C → Measurable φ → Measurable ψ → (∀ β, 0 ≤ β → 0 < φ β) →
  (∀ β, 0 ≤ β → 0 < ψ β) → EStar C φ → EStar C ψ → φ 0 = ψ 0 → EqOn φ ψ (Ici 0)

/-- The exponent of the masses: symmetric, homogeneous of degree 1/2, solves (E*) in `β`, and `Φ(0,β) = sqrt (πcβ)`.
From: Tonelli, `(l+m)^{-2} = ∫ x e^{-x(l+m)} dx`; `Q10_growth` for the value at `α = 0`. -/
def Q10_exponent : Prop := ∀ (n1 n3 : ℝ → ℝ → ℝ≥0∞) (c : ℝ), Masses n1 n3 c → ∃ Φ : ℝ → ℝ → ℝ,
  (Measurable fun p : ℝ × ℝ => Φ p.1 p.2) ∧ (∀ α β, 0 ≤ α → 0 ≤ β → 0 < α + β → HasExponent n1 n3 α β (Φ α β)) ∧
  (∀ α β, 0 ≤ α → 0 ≤ β → 0 < α + β → Φ α β = Φ β α) ∧
  (∀ t α β, 0 < t → 0 ≤ α → 0 ≤ β → 0 < α + β → Φ (t * α) (t * β) = Real.sqrt t * Φ α β) ∧
  (∀ α, 0 < α → EStar c (Φ α)) ∧ ∀ α, 0 < α → Φ α 0 = Real.sqrt (Real.pi * c * α)

/-- **The masses are unique up to the scale of the labels.** From: `Q10_exponent`, `Q10_unique`, uniqueness of Laplace transforms on
the quadrant. -/
def Q10_masses : Prop := ∀ (n1 n3 n1' n3' : ℝ → ℝ → ℝ≥0∞) (c c' : ℝ), Masses n1 n3 c → Masses n1' n3' c' →
  ∃ k : ℝ, 0 < k ∧ c' = k ^ 2 * c ∧ ∀ᵐ p ∂volume.restrict S41.quadrant,
    n3' p.1 p.2 = ENNReal.ofReal k * n3 p.1 p.2 ∧ n1' p.1 p.2 = ENNReal.ofReal k⁻¹ * n1 p.1 p.2

/-- **The kernels are unique** (they do not see the scale of the labels), for almost all lengths. From: `Q10_masses`; image of a Poisson
sequence under a change of the labels (`MoT.poissonSeq`). -/
def Q10_kernels : Prop := ∀ (n1 n3 n1' n3' : ℝ → ℝ → ℝ≥0∞) (c c' : ℝ) (Q Q' B B' : ℝ × ℝ → Measure (Chain (ℝ × ℝ))),
  Masses n1 n3 c → Masses n1' n3' c' → IsChainKernel n1 n3 Q → IsChainKernel n1' n3' Q' → IsBeadKernel n3 B →
  IsBeadKernel n3' B' → ∀ᵐ p ∂volume.restrict S41.quadrant, Q' p = Q p ∧ B' p = B p

/-- Existence of the kernels. From: `Masses.exponent` (finite totals), disintegration for chains numbered by decreasing trunk length. -/
def Q10_exist : Prop := ∀ (n1 n3 : ℝ → ℝ → ℝ≥0∞) (c : ℝ), Masses n1 n3 c →
  ∃ Q B, IsChainKernel n1 n3 Q ∧ IsBeadKernel n3 B

/-- **The chain `S41.D1` has these lengths**: (C1), (C2) (tests on `Chain (Bead 2)`) become the clauses `root`, `step` of `Family` and
`IsBeadKernel`. From: `S41.Q3_density`; image of a Poisson sequence under the lengths (`MoT.poissonSeq`). -/
def Q10_D1 : Prop := AEMeasurable (S41.sideLens 2) S41.D3 ∧ ∀ F : Chain (ℝ × ℝ) → ℝ≥0∞, Measurable F →
  ∫⁻ r, F (Chain.mk (r.map (S41.sideLens 2))) ∂S41.D1 = ∫⁻ r, F (Chain.mk r) ∂freeChain S41.n3

/-! ## Q11: compound Poisson paths, the Cauchy path -/

section Words
variable {X : Type} [MeasurableSpace X]

/-- `∑_n κ^n` on finite words (letters: holding time and jump, `κ = e^{-λh} dh ⊗ ν(dx)`). -/
def words (κ : Measure X) : Measure (List X) :=
  Measure.sum fun n => (Measure.pi fun _ : Fin n => κ).map List.ofFn

def height (w : X → ℝ) (l : List X) : ℝ := (l.map w).sum
/-- The walk ends at a strict new minimum (the empty word included). -/
def EndsLow (w : X → ℝ) : Set (List X) := {l | ∀ k < l.length, height w l < height w (l.take k)}
/-- The walk ends at a minimum, weakly. -/
def EndsLowWeak (w : X → ℝ) : Set (List X) := {l | ∀ k ≤ l.length, height w l ≤ height w (l.take k)}
/-- The walk stays at or above its start. -/
def Stays (w : X → ℝ) : Set (List X) := {l | ∀ k ≤ l.length, 0 ≤ height w (l.take k)}
/-- One ladder excursion: the first passage below the start happens at the last letter. -/
def Passage (w : X → ℝ) : Set (List X) := {l | height w l < 0 ∧ ∀ k < l.length, 0 ≤ height w (l.take k)}

end Words

/-- **The finite identity**: (1) a word which ends at a strict minimum is in one way a chain of ladder excursions; (2) an excursion is
a word which stays above its start and a last jump; (3) reversal exchanges "stays above the start" and "ends at the minimum". From: nothing. -/
def Q11_words : Prop := ∀ (X : Type) (_ : MeasurableSpace X) (_ : StandardBorelSpace X) (κ : Measure X) (w : X → ℝ),
  SigmaFinite κ → Measurable w → ∀ F : List X → ℝ≥0∞, Measurable F →
    ∫⁻ l in EndsLow w, F l ∂words κ =
      ∑' n : ℕ, ∫⁻ e, F (List.ofFn e).flatten ∂Measure.pi (fun _ : Fin n => (words κ).restrict (Passage w)) ∧
    ∫⁻ l in Passage w, F l ∂words κ =
      ∫⁻ l in Stays w, (∫⁻ x, (if height w l + w x < 0 then F (l ++ [x]) else 0) ∂κ) ∂words κ ∧
    ∀ R : X → X, MeasurePreserving R κ κ → (∀ x, w (R x) = -w x) →
      ∫⁻ l in Stays w, F l ∂words κ = ∫⁻ l in EndsLowWeak w, F (l.reverse.map R) ∂words κ

/-- **The masses of the Cauchy path.** They exist, solve all equations of `Masses`, and `n₁` is the density of the paths which stay
positive and end at 0. From: `Q11_words` with jump density `1/(πx²)` on `|x| > ε`, the exponents rescaled by `λ_ε^{-1/2}`; limit points
solve (E*), `Q10_unique` gives convergence; Laplace transforms; cadlag approximation `P31`. -/
def Q11_masses : Prop := ∃ n1 n3 : ℝ → ℝ → ℝ≥0∞, (∃ c, Masses n1 n3 c) ∧ ∀ μ, IsCauchySide μ → Harmonic n1 μ

/-- **(C1) for the masses of the Cauchy path**: `∫ n₁(x,T) n₁(y,T) dT = const (x+y)^{-2}`. From: `Harmonic` for two independent sides,
harmonicity of `(x+y)^{-2}` (F04), scaling; or Laplace transform of the product with (E*). -/
def Q11_product : Prop := ∀ (n1 n3 : ℝ → ℝ → ℝ≥0∞) (c : ℝ), Masses n1 n3 c → ∃ k : ℝ≥0∞, 0 < k ∧ k < ⊤ ∧
  ∀ᵐ p ∂volume.restrict S41.quadrant,
    ∫⁻ T in Ioi 0, n1 p.1 T * n1 p.2 T = k * ENNReal.ofReal ((p.1 + p.2) ^ (-2 : ℝ))

/-- **The bridge** to 0 exists. From: `Q11_masses` (space-time harmonic function), consistency and cadlag versions as in
`F04.corner_lifetime`; `x → 0` at the end by the scaling of `n₁`. -/
def Q11_bridge : Prop := ∀ (n1 n3 : ℝ → ℝ → ℝ≥0∞) (c : ℝ) (μ : Measure SidePath), Masses n1 n3 c → IsCauchySide μ →
  Harmonic n1 μ → ∃ M, IsBridge n1 μ M

/-- **The pair of Lemma 5.1 is a pair of bridges** of the same length `T`, clock `(2/π) T`: for the mixture over the starts.
From: `Q11_product`, `S07.CornerKernel_measurable`, `F04.IsCornerTransform` (law of all prefixes before the lifetime), `P143.raw_pair`, scaling of time by `π/2`. -/
def Q11_pair : Prop := ∀ (n1 n3 : ℝ → ℝ → ℝ≥0∞) (c : ℝ) (μ : Measure SidePath) (M : ℝ × ℝ → Measure SidePath),
  Masses n1 n3 c → IsCauchySide μ → Harmonic n1 μ → IsBridge n1 μ M → ∃ k : ℝ≥0∞, 0 < k ∧ k < ⊤ ∧
  ∀ (G : (S07.Side → ℝ) × ℝ → ℝ≥0∞) (F : S07.Side → (ℝ → ℝ) → ℝ≥0∞), Measurable G → (∀ s, Measurable (F s)) →
    ∫⁻ q, G (q.1, (Real.pi / 2) * q.2.1.toReal) * ∏ s, F s (trunkPath q.2 s) ∂cornerMix =
      k * ∫⁻ z in univ.pi fun _ : S07.Side => Ioi (0 : ℝ), ∫⁻ T in Ioi 0,
        G (z, T) * ∏ s, (n1 (z s) T * ∫⁻ x, F s (onLine x.val) ∂M (z s, T))

/-- Inside each bead the path stays at or above the base of the bead (an excursion). `Traces` reads only the ends of the beads. -/
def Above (N : Nest) (x : ℝ → ℝ) : Prop := ∀ (k : ℕ) (σ : List ℕ) (p : ℝ × (ℝ × ℝ)), N (k :: σ) = some p →
  ∀ u ∈ Ico (N.start (k :: σ)) (N.start (k :: σ) + p.2.2), N.base (k :: σ) ≤ x u

/-- **Nested decomposition of the bridge, all levels**: the excursions above the running infimum, inside them those above the future
infimum, and so on, form a recursive family with the kernels of `(n₁,n₃)`, numbered canonically.
From: `Q11_words` at `ε > 0` (exact recursion), convergence of the excursions longer than `δ` when `ε → 0` (uniform convergence of the paths,
`P31`; no jump at a record, no common levels: `P143.jump_fwd`, `P143.jump_back`, `P143.no_link`), `Q10_exist`. -/
def Q11_nest : Prop := ∀ (n1 n3 : ℝ → ℝ → ℝ≥0∞) (c : ℝ) (μ : Measure SidePath) (M : ℝ × ℝ → Measure SidePath)
  (Q B : ℝ × ℝ → Measure (Chain (ℝ × ℝ))), Masses n1 n3 c → IsCauchySide μ → Harmonic n1 μ → IsBridge n1 μ M →
  IsChainKernel n1 n3 Q → IsBeadKernel n3 B → ∃ N : (ℝ × ℝ) × SidePath → Nest,
    Family n1 Q B (bridgeLaw n1 M) (fun (_ : Unit) q => q.1.1) (fun q => q.1.2) (fun _ => N) ∧
    ∀ᵐ q ∂bridgeLaw n1 M, Canonical (N q) ∧ Fills (N q) ∧ Traces (N q) (onLine q.2.val) ∧ Above (N q) (onLine q.2.val)

/-- **The beads shrink** along the bridge. From: absolute continuity to the Cauchy path before `T - δ` and scaling near `T`; for a Cauchy
path no interval is an excursion above both infima with equal end values (`P143.no_link`); a cadlag path has finitely many large jumps. -/
def Q11_shrink : Prop := ∀ (n1 n3 : ℝ → ℝ → ℝ≥0∞) (c : ℝ) (μ : Measure SidePath) (M : ℝ × ℝ → Measure SidePath),
  Masses n1 n3 c → IsCauchySide μ → Harmonic n1 μ → IsBridge n1 μ M →
  ∀ᵐ q ∂bridgeLaw n1 M, ∀ N : Nest, N [] = some (0, q.1) → Fills N → Traces N (onLine q.2.val) → Above N (onLine q.2.val) → Shrinks N

/-- **The nested lengths of the pair of Lemma 5.1**, both sides. From: `Q11_masses`, `Q11_bridge`, `Q11_pair`, `Q11_nest`, `Q11_shrink`,
`Q10_exist` (product over the two sides given `T`). -/
def Q11_corner : Prop := ∃ (n1 n3 : ℝ → ℝ → ℝ≥0∞) (c : ℝ) (Q B : ℝ × ℝ → Measure (Chain (ℝ × ℝ)))
  (N : S07.Side → (S07.Side → ℝ) × S07.CornerPath → Nest), Masses n1 n3 c ∧ IsChainKernel n1 n3 Q ∧ IsBeadKernel n3 B ∧
  Family n1 Q B cornerMix (fun s q => q.1 s) (fun q => (Real.pi / 2) * q.2.1.toReal) N ∧
  ∀ᵐ q ∂cornerMix, ∀ s, Canonical (N s q) ∧ Fills (N s q) ∧ Shrinks (N s q) ∧ Traces (N s q) (trunkPath q.2 s)

/-! ## Q12: the abstract conclusion -/

/-- **Canonical numbering** of an abstract family. From: the clause `step` allows a numbering which depends on all lengths of the
levels before; almost surely the trunk lengths in a chain are different (`IsChainKernel`, density `n₃`). -/
def Q12_canonical : Prop := ∀ (ι Ω : Type) (_ : Fintype ι) (_ : MeasurableSpace Ω) (n1 n3 : ℝ → ℝ → ℝ≥0∞) (c : ℝ)
  (Q B : ℝ × ℝ → Measure (Chain (ℝ × ℝ))) (J : Measure Ω) (a : ι → Ω → ℝ) (T : Ω → ℝ) (N : ι → Ω → Nest),
  Masses n1 n3 c → IsChainKernel n1 n3 Q → IsBeadKernel n3 B → Family n1 Q B J a T N →
  ∃ N' : ι → Ω → Nest, Family n1 Q B J a T N' ∧
    ∀ᵐ ω ∂J, ∀ i, SameNest (N i ω) (N' i ω) ∧ Canonical (N' i ω) ∧ Fills (N' i ω)

/-- **The law of a canonical family is determined** by the kernels, up to a constant factor; the kernels may belong to other masses.
From: `Q10_masses`, `Q10_kernels`, induction over the levels, monotone classes (for canonical chains the order determines the list). -/
def Q12_unique : Prop := ∀ (ι Ω Ω' : Type) (_ : Fintype ι) (_ : MeasurableSpace Ω) (_ : MeasurableSpace Ω')
  (n1 n3 n1' n3' : ℝ → ℝ → ℝ≥0∞) (c c' : ℝ) (Q B Q' B' : ℝ × ℝ → Measure (Chain (ℝ × ℝ))) (J : Measure Ω) (J' : Measure Ω')
  (a : ι → Ω → ℝ) (T : Ω → ℝ) (N : ι → Ω → Nest) (a' : ι → Ω' → ℝ) (T' : Ω' → ℝ) (N' : ι → Ω' → Nest),
  Nonempty ι → Masses n1 n3 c → Masses n1' n3' c' → IsChainKernel n1 n3 Q → IsBeadKernel n3 B → IsChainKernel n1' n3' Q' →
  IsBeadKernel n3' B' → Family n1 Q B J a T N → Family n1' Q' B' J' a' T' N' →
  (∀ᵐ ω ∂J, ∀ i, Canonical (N i ω)) → (∀ᵐ ω ∂J', ∀ i, Canonical (N' i ω)) → ∃ k : ℝ≥0∞, 0 < k ∧ k < ⊤ ∧
    J'.map (fun ω => ((fun i => a' i ω, T' ω), fun i => N' i ω)) =
      k • J.map (fun ω => ((fun i => a i ω, T ω), fun i => N i ω))

/-- **Reading the path** (deterministic): two right continuous functions with the same nested lengths agree on the trunk, if the beads
shrink; the numbering does not matter. From: the ends of the beads are dense. -/
def Q12_read : Prop :=
  (∀ (N : Nest) (a T : ℝ) (x y : ℝ → ℝ), N [] = some (0, (a, T)) → Fills N → Shrinks N →
    (∀ u, ContinuousWithinAt x (Ici u) u) → (∀ u, ContinuousWithinAt y (Ici u) u) → Traces N x → Traces N y →
      EqOn x y (Ico 0 T)) ∧
  ∀ (N N' : Nest) (x : ℝ → ℝ), Fills N → SameNest N N' → Fills N' ∧ (Traces N x ↔ Traces N' x) ∧ (Shrinks N ↔ Shrinks N')

/-- **Q12.** Every two-sided recursive family with masses as in (C1), (C2) defines a pair of paths with the law of Lemma 5.1, with
the clock `(2/π) T`, whose values at the ends of all beads are the nested lengths; and the beads shrink.
From: `Q11_corner`, `Q12_canonical`, `Q12_unique`, `Q12_read`; a measurable inverse on Borel sets (Lusin-Souslin). -/
def Q12_pair : Prop := ∀ (Ω : Type) (_ : MeasurableSpace Ω) (n1 n3 : ℝ → ℝ → ℝ≥0∞) (c : ℝ)
  (Q B : ℝ × ℝ → Measure (Chain (ℝ × ℝ))) (J : Measure Ω) (a : S07.Side → Ω → ℝ) (T : Ω → ℝ) (N : S07.Side → Ω → Nest),
  Masses n1 n3 c → IsChainKernel n1 n3 Q → IsBeadKernel n3 B → Family n1 Q B J a T N →
  ∃ V : Ω → S07.CornerPath, AEMeasurable (fun ω => ((fun s => a s ω), V ω)) J ∧
    (∃ k : ℝ≥0∞, 0 < k ∧ k < ⊤ ∧ J.map (fun ω => ((fun s => a s ω), V ω)) = k • cornerMix) ∧
    ∀ᵐ ω ∂J, 0 < T ω ∧ (V ω).1 = ENNReal.ofReal (2 / Real.pi * T ω) ∧
      ∀ s, Fills (N s ω) ∧ Shrinks (N s ω) ∧ Traces (N s ω) (trunkPath (V ω) s)

end CriticalFK.S42
