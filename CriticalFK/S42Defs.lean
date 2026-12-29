import CriticalFK.S41Defs
import CriticalFK.S07DefsCauchy

/-!
# S42, definitions: nested lengths and the Cauchy pair

A bead has two lengths: `outer` (old side) and `trunk`. All pairs are `(outer, trunk)`.
Chains are `MoT.RawChain (ℝ × ℝ)`; only the order of the labels has a meaning, so tests see `MoT.Chain.mk`, as in
`S41.CutIdentity`. Nothing here refers to surfaces. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.S42

/-! ## The masses and the equation (E*) -/

/-- (E*) for one variable: `φ(β) = φ(0) + C β ∫_0^∞ dx / ((x+β) φ(x))`, in the text `φ = Φ(α,·)`. -/
def EStar (C : ℝ) (φ : ℝ → ℝ) : Prop := ∀ β > (0 : ℝ),
  IntegrableOn (fun x : ℝ => 1 / ((x + β) * φ x)) (Ioi 0) ∧ φ β = φ 0 + C * β * ∫ x in Ioi (0 : ℝ), 1 / ((x + β) * φ x)

/-- `∫∫ (1 - e^{-αa-βb}) n₃ = Φ` and `∫∫ e^{-αa-βb} n₁ = 1/Φ` with the same `Φ` (`S41.Q3_exponent`). -/
def HasExponent (n1 n3 : ℝ → ℝ → ℝ≥0∞) (α β Φ : ℝ) : Prop := 0 < Φ ∧
  ∫⁻ a in Ioi 0, ∫⁻ b in Ioi 0, ENNReal.ofReal (1 - Real.exp (-(α * a + β * b))) * n3 a b = ENNReal.ofReal Φ ∧
  ∫⁻ a in Ioi 0, ∫⁻ b in Ioi 0, ENNReal.ofReal (Real.exp (-(α * a + β * b))) * n1 a b = ENNReal.ofReal Φ⁻¹

/-- What the cuts give for the masses: `n₃` symmetric of degree -5/2, the exponent, and (C2) for the masses with the constant `c`.
(`S41.Q3_density`, `Q3_exponent`, `C2_masses`; the masses in (C1) are a consequence, `Q11_product`.) -/
structure Masses (n1 n3 : ℝ → ℝ → ℝ≥0∞) (c : ℝ) : Prop where
  meas1 : Measurable fun p : ℝ × ℝ => n1 p.1 p.2
  meas3 : Measurable fun p : ℝ × ℝ => n3 p.1 p.2
  symm : ∀ᵐ p ∂volume.restrict S41.quadrant, n3 p.2 p.1 = n3 p.1 p.2
  scale : ∀ t : ℝ, 0 < t → ∀ᵐ p ∂volume.restrict S41.quadrant,
    n3 (t * p.1) (t * p.2) = ENNReal.ofReal (t ^ (-5 / 2 : ℝ)) * n3 p.1 p.2
  exponent : ∀ α β : ℝ, 0 ≤ α → 0 ≤ β → 0 < α + β → ∃ Φ, HasExponent n1 n3 α β Φ
  pos : 0 < c
  second : ∀ᵐ p ∂volume.restrict S41.quadrant,
    n3 p.1 p.2 = ENNReal.ofReal c * ∫⁻ m in Ioi 0, ENNReal.ofReal ((p.1 + m) ^ (-2 : ℝ)) * n1 m p.2

/-! ## Chains of lengths -/

abbrev LChain := RawChain (ℝ × ℝ)

def outer (r : LChain) : ℝ≥0∞ := ∑' n, (r n).elim 0 fun p => ENNReal.ofReal p.2.1
def trunk (r : LChain) : ℝ≥0∞ := ∑' n, (r n).elim 0 fun p => ENNReal.ofReal p.2.2
def lens (r : LChain) : ℝ × ℝ := ((outer r).toReal, (trunk r).toReal)
/-- Lengths of the beads before the bead `k`. -/
def outerBefore (r : LChain) (k : ℕ) : ℝ := (outer fun j => if lab r j < lab r k then r j else none).toReal
def trunkBefore (r : LChain) (k : ℕ) : ℝ := (trunk fun j => if lab r j < lab r k then r j else none).toReal

/-- `∫_0^∞ du` (Poisson process of beads with intensity `n₃` up to the label `u`): the law of the lengths of the chain
`S41.D1`, total lengths free. -/
def freeChain (n3 : ℝ → ℝ → ℝ≥0∞) : Measure LChain :=
  ((volume.restrict (Ioi (0 : ℝ))).prod (poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod
    ((volume.restrict S41.quadrant).withDensity fun p => n3 p.1 p.2)))).map fun p => S41.upTo p.1 p.2

/-- `Q (a,T)`: law of the ordered chain given its two total lengths. -/
structure IsChainKernel (n1 n3 : ℝ → ℝ → ℝ≥0∞) (Q : ℝ × ℝ → Measure (Chain (ℝ × ℝ))) : Prop where
  meas : Measurable Q
  prob : ∀ p, IsProbabilityMeasure (Q p)
  eq : ∀ (G : ℝ × ℝ → ℝ≥0∞) (F : Chain (ℝ × ℝ) → ℝ≥0∞), Measurable G → Measurable F →
    ∫⁻ r, G (lens r) * F (Chain.mk r) ∂freeChain n3 =
      ∫⁻ p in S41.quadrant, n1 p.1 p.2 * (G p * ∫⁻ y, F y ∂Q p)

/-- `B (l,t)`: law of the ordered chain which the next line cuts off along the trunk side of a bead with lengths `(l,t)`:
(C2) for the lengths. The disk which remains has the lengths `l` and `m = outer` of the chain. -/
structure IsBeadKernel (n3 : ℝ → ℝ → ℝ≥0∞) (B : ℝ × ℝ → Measure (Chain (ℝ × ℝ))) : Prop where
  meas : Measurable B
  prob : ∀ p, IsProbabilityMeasure (B p)
  eq : ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ∀ (G : ℝ × ℝ → ℝ≥0∞) (F : Chain (ℝ × ℝ) → ℝ≥0∞), Measurable G → Measurable F →
    ∫⁻ p in S41.quadrant, n3 p.1 p.2 * (G p * ∫⁻ y, F y ∂B p) =
      c * ∫⁻ l in Ioi 0, ∫⁻ r, ENNReal.ofReal ((l + (lens r).1) ^ (-2 : ℝ)) * (G (l, (lens r).2) * F (Chain.mk r))
        ∂freeChain n3

/-! ## The nested family of one side -/

/-- A node is a list of numbers, `k :: σ` is the bead number `k` of the chain inside `σ`; `[]` is the whole side. The entry is
(label in its chain, (outer length, trunk length)). Beads of odd level have type 1, of even level ≥ 2 type 2. -/
abbrev Nest := List ℕ → Option (ℝ × (ℝ × ℝ))

def Nest.row (N : Nest) (σ : List ℕ) : LChain := fun k => N (k :: σ)
def Nest.upToLevel (n : ℕ) (N : Nest) : Nest := fun σ => if σ.length ≤ n then N σ else none

/-- **An abstract recursive family** with sides `ι` (one side, or both sides of the trunk), on a sample space with a measure `J`
(sigma-finite in all uses). `a i` = outer length of the side `i`, `T` = common trunk length.
`root`: (C1) for the lengths. `step`: given all lengths up to level `n+1`, the chains inside the beads of level `n+1` are independent
with the laws `B`; the tests of a chain see only its order. The numbering may depend on everything of the levels before. -/
structure Family {ι Ω : Type} [Fintype ι] [MeasurableSpace Ω] (n1 : ℝ → ℝ → ℝ≥0∞)
    (Q B : ℝ × ℝ → Measure (Chain (ℝ × ℝ))) (J : Measure Ω) (a : ι → Ω → ℝ) (T : Ω → ℝ) (N : ι → Ω → Nest) : Prop where
  meas : AEMeasurable (fun ω => ((fun i => a i ω, T ω), fun i => N i ω)) J
  top : ∀ᵐ ω ∂J, ∀ i, N i ω [] = some (0, (a i ω, T ω))
  dead : ∀ᵐ ω ∂J, ∀ i σ k, N i ω σ = none → N i ω (k :: σ) = none
  root : ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ∀ (G : (ι → ℝ) × ℝ → ℝ≥0∞) (F : ι → Chain (ℝ × ℝ) → ℝ≥0∞),
    Measurable G → (∀ i, Measurable (F i)) →
    ∫⁻ ω, G (fun i => a i ω, T ω) * ∏ i, F i (Chain.mk ((N i ω).row [])) ∂J =
      c * ∫⁻ x in univ.pi fun _ : ι => Ioi (0 : ℝ), ∫⁻ t in Ioi 0,
        G (x, t) * ∏ i, (n1 (x i) t * ∫⁻ y, F i y ∂Q (x i, t))
  step : ∀ (n : ℕ) (S : Finset (ι × List ℕ)), (∀ j ∈ S, j.2.length = n + 1) →
    ∀ (f : ι × List ℕ → Chain (ℝ × ℝ) → ℝ≥0∞) (G : ((ι → ℝ) × ℝ) × (ι → Nest) → ℝ≥0∞),
    (∀ j, Measurable (f j)) → Measurable G →
    ∫⁻ ω, G ((fun i => a i ω, T ω), fun i => (N i ω).upToLevel (n + 1)) *
        ∏ j ∈ S, (N j.1 ω j.2).elim 1 (fun _ => f j (Chain.mk ((N j.1 ω).row j.2))) ∂J =
      ∫⁻ ω, G ((fun i => a i ω, T ω), fun i => (N i ω).upToLevel (n + 1)) *
        ∏ j ∈ S, (N j.1 ω j.2).elim 1 (fun p => ∫⁻ y, f j y ∂B p.2) ∂J

/-! ## The path of a nested family -/

/-- Trunk length from the start of the trunk to the start of the bead. -/
def Nest.start (N : Nest) : List ℕ → ℝ
  | [] => 0
  | k :: σ => Nest.start N σ + trunkBefore (N.row σ) k

/-- The lower end of the levels between which the chain inside `σ` moves. Inside `[]` and inside a bead of type 2 it goes down
to `base`, inside a bead of type 1 it goes up from `base`. -/
def Nest.base (N : Nest) : List ℕ → ℝ
  | [] => 0
  | k :: σ => if Even σ.length then Nest.base N σ + (outer (N.row σ)).toReal - outerBefore (N.row σ) k
      else Nest.base N σ + outerBefore (N.row σ) k + ((N (k :: σ)).map fun p => p.2.1).getD 0

/-- `x` is a path (time = trunk length) whose values at the ends of all beads are those of the lengths. With `b = base`,
`m` = outer length of the chain inside, `l` = outer length of the bead:
type 1 (an excursion above the running infimum): starts at `b`, ends at `b + m` and jumps to `b - l`;
type 2 (an excursion above the future infimum): starts by a jump from `b - l` to `b + m`, ends at `b`. -/
def Traces (N : Nest) (x : ℝ → ℝ) : Prop := ∀ (k : ℕ) (σ : List ℕ) (u l t : ℝ), N (k :: σ) = some (u, (l, t)) →
  let s := N.start (k :: σ)
  let b := N.base (k :: σ)
  let m := (outer (N.row (k :: σ))).toReal
  if Even σ.length then x s = b ∧ Function.leftLim x (s + t) = b + m ∧ x (s + t) = b - l
  else Function.leftLim x s = b - l ∧ x s = b + m ∧ x (s + t) = b

/-- The beads of level `n` shrink: both lengths tend to 0 uniformly. -/
def Shrinks (N : Nest) : Prop := ∀ ε > (0 : ℝ), ∃ n₀ : ℕ, ∀ σ : List ℕ, n₀ ≤ σ.length → ∀ p, N σ = some p →
  p.2.1 < ε ∧ p.2.2 < ε

/-- Every chain fills the trunk side of its bead, all lengths are positive, the labels in a chain are different (equal labels would
give two beads the same start), and a bead which is not there has no chain. Almost sure for a family with the kernels above. -/
structure Fills (N : Nest) : Prop where
  closed : ∀ σ k, N σ = none → N (k :: σ) = none
  pos : ∀ σ p, N σ = some p → 0 < p.2.1 ∧ 0 < p.2.2
  trunk : ∀ σ p, N σ = some p → trunk (N.row σ) = ENNReal.ofReal p.2.2
  outer : ∀ σ p, N σ = some p → outer (N.row σ) < ⊤
  labels : ∀ σ j k, (N (j :: σ)).isSome → (N (k :: σ)).isSome → lab (N.row σ) j = lab (N.row σ) k → j = k

/-- The same tree with other numbers and labels: a bijection of the nodes which keeps parents, lengths and the order inside each chain. -/
def SameNest (N N' : Nest) : Prop := ∃ e : {σ // (N σ).isSome} ≃ {σ // (N' σ).isSome},
  (∀ σ, (e σ).1.length = σ.1.length) ∧
  (∀ σ τ : {σ // (N σ).isSome}, ∀ k, σ.1 = k :: τ.1 → ∃ k', (e σ).1 = k' :: (e τ).1) ∧
  (∀ σ, ((N σ.1).get σ.2).2 = ((N' (e σ).1).get (e σ).2).2) ∧
  ∀ σ σ' : {σ // (N σ).isSome}, ∀ k k' τ, σ.1 = k :: τ → σ'.1 = k' :: τ →
    (((N σ.1).get σ.2).1 < ((N σ'.1).get σ'.2).1 ↔
      ((N' (e σ).1).get (e σ).2).1 < ((N' (e σ').1).get (e σ').2).1)

/-- Canonical numbering: in each chain the beads are numbered by decreasing trunk length without gaps, the label is the
trunk length before the bead. -/
def Canonical (N : Nest) : Prop := (∃ p, N [] = some (0, p)) ∧ ∀ σ k p, N (k :: σ) = some p →
  p.1 = trunkBefore (N.row σ) k ∧ ∀ j < k, ∃ q, N (j :: σ) = some q ∧ p.2.2 < q.2.2

/-! ## One Cauchy path in trunk time, and the path conditioned to end at 0 -/

instance : Fintype S07.Side := ⟨{.left, .right}, by rintro (_ | _) <;> simp⟩

/-- One side (the path space of `P143.IsC`); the sigma algebra is that of the coordinates. -/
abbrev SidePath := {x : ℝ≥0 → ℝ // IsCadlag x}

/-- The symmetric Cauchy process from 0 with `E e^{iθX_t} = e^{-t|θ|}`: jump density `1/(π x²)` per unit of trunk length. -/
structure IsCauchySide (μ : Measure SidePath) : Prop where
  prob : IsProbabilityMeasure μ
  levy : Lev.IsLevy (fun t (w : SidePath) => w.val t) μ
  law : ∀ t : ℝ≥0, HasLaw (fun w : SidePath => w.val t) (cauchyMeasure 0 t) μ

/-- `n₁(a,T)` is a density of the paths which start at `a`, stay positive and end at 0 at time `T`: Markov property at time `t`. -/
def Harmonic (n1 : ℝ → ℝ → ℝ≥0∞) (μ : Measure SidePath) : Prop := ∀ t : ℝ≥0, ∀ᵐ p ∂volume.restrict S41.quadrant,
  (t : ℝ) < p.2 → n1 p.1 p.2 =
    ∫⁻ w, (if ∀ s ≤ t, 0 < p.1 + w.val s then n1 (p.1 + w.val t) (p.2 - t) else 0) ∂μ

/-- `M (a,T)`: the law of this path, `n₁(a,T)` its total mass before normalisation. It is 0 from time `T` on. -/
structure IsBridge (n1 : ℝ → ℝ → ℝ≥0∞) (μ : Measure SidePath) (M : ℝ × ℝ → Measure SidePath) : Prop where
  meas : Measurable M
  prob : ∀ p, IsProbabilityMeasure (M p)
  path : ∀ᵐ p ∂volume.restrict S41.quadrant, ∀ᵐ x ∂M p, x.val 0 = p.1 ∧ (∀ t : ℝ≥0, (t : ℝ) < p.2 → 0 < x.val t) ∧
    (∀ t : ℝ≥0, p.2 ≤ (t : ℝ) → x.val t = 0) ∧ Tendsto x.val (𝓝[<] p.2.toNNReal) (𝓝 0)
  pre : ∀ t : ℝ≥0, ∀ᵐ p ∂volume.restrict S41.quadrant, (t : ℝ) < p.2 →
    ∀ F : (ℝ≥0 → ℝ) → ℝ≥0∞, Measurable F → n1 p.1 p.2 * ∫⁻ x, F (fun s => x.val (min s t)) ∂M p =
      ∫⁻ w, (if ∀ s ≤ t, 0 < p.1 + w.val s then
        F (fun s => p.1 + w.val (min s t)) * n1 (p.1 + w.val t) (p.2 - t) else 0) ∂μ

/-- `∫∫ n₁(a,T) da dT M(a,T)`, with the pair `(a,T)`. -/
def bridgeLaw (n1 : ℝ → ℝ → ℝ≥0∞) (M : ℝ × ℝ → Measure SidePath) : Measure ((ℝ × ℝ) × SidePath) :=
  ((volume.restrict S41.quadrant).withDensity fun p => n1 p.1 p.2).bind fun p => (M p).map fun x => (p, x)

/-- A path of trunk time as a function on `ℝ`. -/
def onLine (x : ℝ≥0 → ℝ) : ℝ → ℝ := fun u => x u.toNNReal

/-- The side `s` of a path of S07 in trunk time: the clock of the paper is `(2/π)` times the trunk length. -/
def trunkPath (v : S07.CornerPath) (s : S07.Side) : ℝ → ℝ := fun u => S07.sidePath v s (2 / Real.pi * u).toNNReal

/-- `∫ dz (z₁+z₂)^{-2} cornerLaw z`, with the start `z`. -/
def cornerMix : Measure ((S07.Side → ℝ) × S07.CornerPath) :=
  ((volume.restrict (univ.pi fun _ : S07.Side => Ioi (0 : ℝ))).withDensity fun z =>
    ENNReal.ofReal ((z .left + z .right) ^ (-2 : ℝ))).bind fun z => (S07.cornerLaw (z .left, z .right)).map fun v => (z, v)

end CriticalFK.S42
