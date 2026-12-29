import CriticalFK.P1402Bias
import CriticalFK.P1298Positive
import CriticalFK.P1298Assembly

/-! Plan for `P563.Gap2`. Everything except the six quantitative statements below is proved:
the soft argument (P1298Map, Kernel, Local, Assembly), parameter support (P1298Support), exact
local fibres and vanishing discrepancies (P1298Blocks, Vanish), continuity of the localized
kernel and the lower bound of the normalizer from the local limit (P1298Ratio, Lower), and the
absence of short nuisance durations in the limit (P1298Positive). -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BigOperators
namespace CriticalFK.P1298
open I01

/-- Words of one nuisance sweep with prescribed endpoint z: scaled mass P²/T_P · duration weight
· step weights · duration cutoff, carried by (duration, path). -/
def sweepLayer (m : ℕ) (P : ℝ) (z : ℤ × ℤ) : Measure (ℝ × S12.SidePath) :=
  Measure.sum fun w : List S08.RawMove =>
    (if wordEndpoint w = z then
      ENNReal.ofReal (P ^ 2 / F05.peelingTime P) *
        S13.positiveCountMass (F05.peelingTime P) w.length * P1297.rawWordWeight w *
        ENNReal.ofReal (timeCut m ((w.length : ℝ) / F05.peelingTime P)) else 0) •
    Measure.dirac ((w.length : ℝ) / F05.peelingTime P, stepWordPath P w)

/-- Mass of the lists of n geometric runs with total n + d. The first run has the weight
`P1402.mixFactor`, of mean 1: up to a factor 2 this is a bound for the plain runs and for the runs at
the marked link of the central ring, whose first run is size-biased (K32). -/
def runLaw (n : ℕ) (d : ℤ) : ℝ≥0∞ :=
  ∑' r : List ℕ, if (r.sum : ℤ) - n = d then S13.chunkMass n r * P1402.mixFactor r else 0

/-- Uniform row density of one block: retained durations at least δ T_P, prescribed rows,
outer counts and discrepancies. -/
def RowDensity (c : FiniteChartCode) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ (b : Fin c.blocks)
    (o : Fin (c.dim b) → ℤ) (n : Fin (compiledLayout c b).chunks.length → ℕ)
    (d : Fin (compiledLayout c b).chunks.length → ℤ),
    referenceBlockLaw c b P {z | (∀ i, δ * F05.peelingTime P ≤ (z.1.1.1.1 i : ℝ)) ∧
        z.1.2 = o ∧ z.1.1.2.1 = n ∧ rawDiscrepancy z.1.1 = d} ≤
      ENNReal.ofReal (C * (P ^ Module.finrank ℤ ((compiledProgram c).compile.lattice b))⁻¹) *
        ∏ j, runLaw (n j) (d j)

/-- Sum over the word length n = T_P·t:
P1297.rawWords_endpoint_sum turns the words of length n with endpoint z into S12.endpointLaw n {z},
and S12.L7_8_endpoints (proved, P442.L7_8_endpoints_of) gives P²·endpointLaw → cauchyPairDensity t,
uniformly for t in the support of timeCut m, a compact part of (0,∞). The sum over n is a Riemann
sum with step 1/T_P (P310.cell_integral), so dominated convergence applies. The path given (n,z) is
S12.endpointBridge with time stretched by n/T_P; use S12.L7_8_bridges (proved, P443.L7_8_bridges_of)
and continuity of the time change u ↦ u/t in the path space for paths constant after their end.
κ ζ is dt exp(-(t-1)²/2) timeCut m t cauchyPairDensity t ζ times the stretched pairBridge t ζ;
its continuity in ζ follows from the sequential limit by a diagonal choice of lattice points. -/
def Gap1 : Prop :=
  ∀ m : ℕ, ∃ κ : ℝ × ℝ → Measure (ℝ × S12.SidePath), (∀ ζ, κ ζ univ ≠ 0) ∧
    (∀ (ζ : ℕ → ℝ × ℝ) (ζ₀ : ℝ × ℝ), Tendsto ζ atTop (𝓝 ζ₀) →
      S03.WeakLimit (fun j => κ (ζ j)) (κ ζ₀)) ∧
    ∀ (P : ℕ → ℝ) (z : ℕ → ℤ × ℤ) (ζ : ℝ × ℝ), (∀ j, 1 < P j) → Tendsto P atTop atTop →
      Tendsto (fun j => S12.scaledEndpoint (P j) (z j)) atTop (𝓝 ζ) →
      S03.WeakLimit (fun j => sweepLayer m (P j) (z j)) (κ ζ)

/-- S12.L7_8_fourier (proved in P441Fourier: P441.L7_8_fourier_of) bounds the characteristic function
to the power stepCount P δ by an integrable function of P·θ near zero and by ρ^n away from zero;
Fourier inversion on the torus gives sup over z ≤ C/P² for n = stepCount P δ (see the inversion in
P441). For larger n use endpointLaw (n+k) = convolution of endpointLaw n and endpointLaw k, which
does not increase the supremum. The far part is ρ^(δ T_P) = o(P⁻²), since T_P = cP/log P. -/
def Gap2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C P₀ : ℝ, ∀ P ≥ P₀, 1 < P → ∀ n : ℕ, δ * F05.peelingTime P ≤ n →
    ∀ z : ℤ × ℤ, S12.endpointLaw n {z} ≤ ENNReal.ofReal (C / P ^ 2)

/-- Write the double sum as
an integral over cells (P310.cell_integral, P310.corner_props) in a ℤ-basis of ker M, which is an
injective linear map; P310.majorant is the Gaussian majorant, uniform in the base point. A base
point is an integer solution Y₀ with Y₀/P within O(1/P) of the real pseudo-inverse of (o-Ce)/P;
Ce/P → 0 at fixed e/√P. Dominated convergence, F bounded by B. ν y is dε exp(-|ε|²/2) times the
image of the Gaussian on (pseudo-inverse of y) + ker M_ℝ over the covolume; rank zero gives a point
mass. For y outside the range of M project first, so ν stays continuous and nonzero. -/
def Gap3 : Prop :=
  ∀ (ι : Type) [Fintype ι] (D k : ℕ) (M : (Fin D → ℤ) →ₗ[ℤ] (Fin k → ℤ))
    (C : (ι → ℤ) →ₗ[ℤ] (Fin k → ℤ)), (∀ e, C e ∈ LinearMap.range M) →
    ∃ ν : (Fin k → ℝ) → Measure ((ι → ℝ) × (Fin D → ℝ)), (∀ y, ν y univ ≠ 0) ∧
      (∀ (y : ℕ → Fin k → ℝ) (y₀ : Fin k → ℝ), Tendsto y atTop (𝓝 y₀) →
        S03.WeakLimit (fun j => ν (y j)) (ν y₀)) ∧
      ∀ (P : ℕ → ℝ) (o : ℕ → Fin k → ℤ) (y : Fin k → ℝ)
        (F : ℕ → (ι → ℤ) → (Fin D → ℤ) → ℝ) (F₀ : (ι → ℝ) × (Fin D → ℝ) → ℝ) (B : ℝ),
        (∀ j, 1 < P j) → Tendsto P atTop atTop → (∀ j, o j ∈ LinearMap.range M) →
        Tendsto (fun j i => (o j i : ℝ) / P j) atTop (𝓝 y) → Continuous F₀ →
        (∀ j e Y, |F j e Y| ≤ B) →
        (∀ (e : ℕ → ι → ℤ) (Y : ℕ → Fin D → ℤ) (u : (ι → ℝ) × (Fin D → ℝ)),
          Tendsto (fun j i => (e j i : ℝ) / Real.sqrt (P j)) atTop (𝓝 u.1) →
          Tendsto (fun j i => (Y j i : ℝ) / P j) atTop (𝓝 u.2) →
          Tendsto (fun j => F j (e j) (Y j)) atTop (𝓝 (F₀ u))) →
        Tendsto (fun j => (P j ^ Module.finrank ℤ (LinearMap.ker M))⁻¹ *
          (Real.sqrt (P j) ^ Fintype.card ι)⁻¹ *
          ∑' e : ι → ℤ, ∑' Y : Fin D → ℤ, if M Y + C e = o j then
            Real.exp (-(∑ i, (e i : ℝ) ^ 2) / (2 * P j)) *
              Real.exp (-(∑ i, ((Y i : ℝ) / P j) ^ 2) / 2) * F j e Y else 0) atTop
          (𝓝 (∫ u, F₀ u ∂ν y))

/-- Flatten the rows (Σ b, Fin (dim b)) to Fin k; ι = the chunks which are not retained; M, C from
(compiledProgram c).compile. Columns of ι lie in the range by P1117.columns_absorbed and
SplitImage, as in P1298.completion_nonempty (P1298Fibre), which also gives o - C(disc) - c₀ in the
range for supported blocks; the discrepancies and constants are o(P). For a bounded continuous test
H on NuisanceRecord let F_j(e,Y) be the integral of H(e/√P, Y/P, ·) against the product over the
nuisance sweeps of sweepLayer m P (Y_left, Y_right) (point mass at the empty word for a retained
sweep); it converges by Gap1, P1298.moving_limit and weak convergence of finite products, and is
bounded by Gap2, as timeCut m forces length ≥ T_P/(m+1). Then apply Gap3. Unfold with
P562.tsum_fin_dependent_prod and P1298.scaled_integral. -/
def Gap4 : Prop :=
  Gap1 → Gap2 → Gap3 → ∀ c : FiniteChartCode, c.Separable → NuisanceLimit c

/-- By P562.referenceExperiment_atom the mass
is first stage times fibre law. First stage: normalizers are ≥ cP and ≥ cT_P (P1298.count_mean has
the lower bound in its proof), so an outer count costs C/P, and a retained sweep of length ≥ δT_P
with endpoint fixed by the rows costs C/P² by Gap2 (P562.decorated_words_sum, P1297.rawWords_
endpoint_sum); the runs give runLaw. Fibre law at o: its inverse is Σ over v in the lattice Λ' of
zero retained rows of exp(-(|o+v|²-|o|²)/2P²), at least Σ exp(-|v|²/2P²) ≥ cP^(rank Λ') by pairing v
with -v; no bound for the base point is needed. Rank count: retained coordinates are free
(clause 3 of Separable, P553.retained_surjective), so rank Λ' = rank lattice b - #chunks - 2#sweeps;
the rows contain left i iff right i by P552.realized_rows. -/
def Gap5 : Prop :=
  Gap2 → ∀ c : FiniteChartCode, c.Separable → RowDensity c

/-- Drop blocks with a retained
duration below δ'T_P: probability ≤ C δ' (Riemann sum of positiveCountMass). On the rest sum the
scaled short mass against RowDensity of the independent blocks. For fixed e, Y the rows are
o = MY + C(e+d) + c₀ and the outer counts are coordinates of Y (P553.retained_compiled), so
Σ_d ∏ runLaw ≤ 1 removes the discrepancies, and the sum over o becomes a FREE sum over all Y in ℤ^D.
It factors: a short sweep gives Σ_z ≤ Σ_{n<δT_P} positiveCountMass ≤ δT_P (n = 0 has mass zero),
another nuisance sweep ≤ C T_P, every other coordinate ≤ C P, a nuisance chunk ≤ C √P. By
D = completionRank + Σ_b rank lattice b (rank-nullity and SplitImage) all powers of P cancel
against completionScale and C(δ')·δ remains. Markov's inequality; choose δ' first, then δ. -/
def Gap6 : Prop :=
  (∀ c : FiniteChartCode, c.Separable → RowDensity c) →
    ∀ c : FiniteChartCode, c.Separable → ShortMass c

/-- The identification of the reference completion kernel. -/
theorem Gap2_plan (hB : I01.BlockReadoutBorel) (h1 : CriticalFK.P1298.Gap1)
    (h2 : CriticalFK.P1298.Gap2) (h3 : CriticalFK.P1298.Gap3) (h4 : CriticalFK.P1298.Gap4)
    (h5 : CriticalFK.P1298.Gap5) (h6 : CriticalFK.P1298.Gap6) : CriticalFK.P563.Gap2 := by
  intro Ω _ p F L hex c hc R hRp hR
  have hlim := h4 h1 h2 h3 c hc
  have hP : Tendsto p.scale atTop atTop := hex.1.1.1
  have hρ : ∀ j b, Measurable (F j c b) := fun j b => hex.2.1.1 j c b
  have hν := fun b => (hex.2.2.1 c b).1
  have hs : ∀ b, Measurable (scaleParameter c b) := fun b =>
    (scaleParameter_continuous c b).measurable
  have hdisc := discrepancy_vanishes c
  have hsupp := blocks_supported c hc
  have hpar := parameter_support hB c hc hdisc hsupp p.scale hP (fun j => F j c) hρ R hRp hR
  refine ⟨hpar, hs, fun b => have := hν b; inferInstance, ?_⟩
  exact shape_kernel hB c (ratio_limit c hc hlim) hdisc hsupp p.scale hP (fun j => F j c) hρ
    (L.reference c) hν (fun b => (hex.2.2.1 c b).2) R hRp hR
    (durations_positive hB c hc (lower_mass c hlim) (h6 (h5 h2) c hc) p.scale hP
      (fun j => F j c) hρ R hRp hR) hs hpar

end CriticalFK.P1298
