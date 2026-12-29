import CriticalFK.P1289Readers

/-! The remaining coupling problem split by physical source. A Boolean is
retained in the weak limit, so that no continuity of prefix equality is assumed. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1289
open I01 P559

/-- This includes negative query coordinates and integral turns, which the
finite reader also sends to slot zero. It does not identify only the literal
coordinate zero. -/
def ZeroSlot (u : ℝ) : Prop :=
  ∀ p : ℕ, ((cyclicSlot p u).map Fin.val).getD 0 = 0

theorem zeroSlot_of_nonpos {u : ℝ} (hu : u ≤ 0) : ZeroSlot u := by
  intro p
  have hf : ⌊u * (p : ℝ)⌋₊ = 0 := Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hu (by positivity))
  by_cases hp : 0 < p <;> simp [cyclicSlot, hp, hf]

theorem zeroSlot_nat (k : ℕ) : ZeroSlot (k : ℝ) := by
  intro p
  by_cases hp : 0 < p <;> simp [cyclicSlot, hp, ← Nat.cast_mul]

theorem not_zeroSlot_half : ¬ZeroSlot (1 / 2 : ℝ) := by
  intro h
  have h2 := h 2
  norm_num [cyclicSlot] at h2

def freshCompatible (c : FiniteChartCode) (b : Fin c.blocks) (n : ℕ)
    (x : BlockJoint c) : Prop :=
  (prefixTest n).2.1 = 0 ∧ (x.2.2.2.1 (some b) (prefixTest n).1).1 = true

def activeCompatible (c : FiniteChartCode) (b : Fin c.blocks) (n : ℕ)
    (x : BlockJoint c) : Prop :=
  ∃ q : ℕ, (prefixTest n).2.1 = q + 1 ∧ ZeroSlot (diskEntryQuery q).1 ∧
    (x.2.2.2.1 (some b) (prefixTest n).1).1 = false

/-- A compatible query of the statement is of one of the two kinds. -/
theorem jointCompatible_cases {c : FiniteChartCode} {b : Fin c.blocks} {n : ℕ} {x : BlockJoint c}
    (h : jointCompatible c b n x) : freshCompatible c b n x ∨ activeCompatible c b n x := by
  rcases h with h | ⟨h, q, hq, h0⟩
  · exact Or.inl ⟨h.2, h.1⟩
  · exact Or.inr ⟨q, hq, zeroSlot_of_nonpos h0.le, h⟩

theorem measurableSet_freshCompatible (c : FiniteChartCode) (b : Fin c.blocks) (n : ℕ) :
    MeasurableSet {x | freshCompatible c b n x} := by
  have hm : Measurable (fun x : BlockJoint c =>
      (x.2.2.2.1 (some b) (prefixTest n).1).1) := by fun_prop
  exact (MeasurableSet.const _).inter (hm (measurableSet_singleton true))

theorem measurableSet_activeCompatible (c : FiniteChartCode) (b : Fin c.blocks) (n : ℕ) :
    MeasurableSet {x | activeCompatible c b n x} := by
  have hm : Measurable (fun x : BlockJoint c =>
      (x.2.2.2.1 (some b) (prefixTest n).1).1) := by fun_prop
  unfold activeCompatible
  simp_rw [ofPred_exists]
  exact MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter
    ((MeasurableSet.const _).inter (hm (measurableSet_singleton false)))

theorem prefixAgree_zero (T U : S12.PrimaryInput) : PrefixAgree T U 0 := by
  intro s hs
  have : s = 0 := le_antisymm hs zero_le
  simp [this]

theorem jointPrefix_zero (c : FiniteChartCode) (b : Fin c.blocks) (n : ℕ)
    (ht : (prefixTest n).time = 0) (x : BlockJoint c) : jointPrefix c b n x = true := by
  simp only [jointPrefix, ht, decide_eq_true_eq]
  exact prefixAgree_zero _ _

/-- The exact graph law of the finite Boolean, after probability normalization. -/
def markedLaw {X : Type} [MeasurableSpace X] (x₀ : X) (B : X → Bool)
    (μ : Measure X) : Measure (X × Bool) :=
  (normalized x₀ μ).map fun x => (x, B x)

/-- A marked subsequential limit retains the full joint record as its first
marginal; its Boolean need not be the discontinuous Boolean of that record. -/
def MarkedLimit {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    (x₀ : X) (B : X → Bool) (μ : ℕ → Measure X) (ν : Measure X)
    (ι : ℕ → ℕ) (η : Measure (X × Bool)) : Prop :=
  IsProbabilityMeasure η ∧ η.map Prod.fst = normalized x₀ ν ∧
    S03.WeakLimit (fun j => markedLaw x₀ B (μ (ι j))) η

/-- Pure probability-space representation of a marked limit. The finite
Boolean eventually equals the limiting mark because Bool is discrete. -/
def MarkedRepresentation {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    (x₀ : X) (B : X → Bool) (μ : ℕ → Measure X) (ι : ℕ → ℕ)
    (η : Measure (X × Bool)) : Prop :=
  ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (Q : Measure Ξ)
    (Y : ℕ → Ξ → X) (Z : Ξ → X) (V : Ξ → Bool),
    IsProbabilityMeasure Q ∧ (∀ j, Measurable (Y j)) ∧ Measurable Z ∧ Measurable V ∧
    (∀ j, Q.map (Y j) = normalized x₀ (μ (ι j))) ∧
    Q.map (fun ω => (Z ω, V ω)) = η ∧
    ∀ᵐ ω ∂Q, Tendsto (fun j => Y j ω) atTop (𝓝 (Z ω)) ∧
      ∀ᶠ j in atTop, B (Y j ω) = V ω

/-- Finite fresh covariance passes to the retained Boolean using only the
continuous, discrete fresh bit. No continuity of the prefix test is used. -/
theorem marked_fresh_support (c : FiniteChartCode) (b : Fin c.blocks) (n : ℕ)
    (μ : ℕ → Measure (BlockJoint c)) (ι : ℕ → ℕ)
    (η : Measure (BlockJoint c × Bool))
    (hrep : MarkedRepresentation (emptyJoint c) (jointPrefix c b n) μ ι η)
    (hf : ∀ j, ∀ᵐ x ∂normalized (emptyJoint c) (μ j),
      freshCompatible c b n x → jointPrefix c b n x = true) :
    ∀ᵐ v ∂η, freshCompatible c b n v.1 → v.2 = true := by
  obtain ⟨Ξ, m, Q, Y, Z, V, hQ, hY, hZ, hV, hYm, hpair, hconv⟩ := hrep
  have hfinite : ∀ᵐ ω ∂Q, ∀ j,
      freshCompatible c b n (Y j ω) → jointPrefix c b n (Y j ω) = true := by
    apply ae_all_iff.2
    intro j
    have hj := hf (ι j)
    rw [← hYm j] at hj
    exact ae_of_ae_map (hY j).aemeasurable hj
  have hm : Continuous (fun x : BlockJoint c =>
      (x.2.2.2.1 (some b) (prefixTest n).1).1) := by fun_prop
  have hset : MeasurableSet {v : BlockJoint c × Bool |
      freshCompatible c b n v.1 → v.2 = true} := by
    convert ((measurableSet_freshCompatible c b n).preimage measurable_fst).compl.union
      (measurable_snd (measurableSet_singleton true)) using 1
    ext v
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage,
      mem_singleton_iff, imp_iff_not_or]
  rw [← hpair]
  apply (ae_map_iff (hZ.prodMk hV).aemeasurable hset).2
  filter_upwards [hfinite, hconv] with ω hfω hcω
  intro hcompat
  have hmode : ∀ᶠ j in atTop,
      ((Y j ω).2.2.2.1 (some b) (prefixTest n).1).1 = true :=
    (hm.continuousAt.tendsto.comp hcω.1).eventually
      ((isOpen_discrete {v : Bool | v = true}).mem_nhds hcompat.2)
  obtain ⟨j, hj, hjmark⟩ := (hmode.and hcω.2).exists
  exact hjmark.symm.trans (hfω j ⟨hcompat.1, hj⟩)

/-- Assembly of the three support assertions on a represented marked limit. -/
theorem coupling_of_marked {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    (x₀ : X) (B : X → Bool) (μ : ℕ → Measure X) (ν : Measure X)
    (ι : ℕ → ℕ) (η : Measure (X × Bool))
    (hlim : MarkedLimit x₀ B μ ν ι η)
    (hrep : MarkedRepresentation x₀ B μ ι η)
    (S A C : X → Prop)
    (hA : ∀ᵐ v ∂η, A v.1 → v.2 = true)
    (hC : ∀ᵐ v ∂η, S v.1 → C v.1 → v.2 = true)
    (hcover : ∀ᵐ x ∂normalized x₀ ν, S x → A x ∨ C x) :
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (Q : Measure Ξ)
      (Y : ℕ → Ξ → X) (Z : Ξ → X),
      IsProbabilityMeasure Q ∧ (∀ j, Measurable (Y j)) ∧ Measurable Z ∧
      (∀ j, Q.map (Y j) = normalized x₀ (μ (ι j))) ∧
      Q.map Z = normalized x₀ ν ∧
      ∀ᵐ ω ∂Q, Tendsto (fun j => Y j ω) atTop (𝓝 (Z ω)) ∧
        (S (Z ω) → ∀ᶠ j in atTop, B (Y j ω) = true) := by
  obtain ⟨Ξ, m, Q, Y, Z, V, hQ, hY, hZ, hV, hYm, hpair, hconv⟩ := hrep
  have hZm : Q.map Z = normalized x₀ ν := by
    calc Q.map Z = (Q.map (fun ω => (Z ω, V ω))).map Prod.fst := by
          rw [Measure.map_map measurable_fst (hZ.prodMk hV)]
          rfl
         _ = η.map Prod.fst := by rw [hpair]
         _ = normalized x₀ ν := hlim.2.1
  rw [← hpair] at hA hC
  have hA' := ae_of_ae_map (hZ.prodMk hV).aemeasurable hA
  have hC' := ae_of_ae_map (hZ.prodMk hV).aemeasurable hC
  rw [← hZm] at hcover
  have hcover' := ae_of_ae_map hZ.aemeasurable hcover
  refine ⟨Ξ, m, Q, Y, Z, hQ, hY, hZ, hYm, hZm, ?_⟩
  filter_upwards [hconv, hA', hC', hcover'] with ω hω hAω hCω hcω
  refine ⟨hω.1, fun hs => ?_⟩
  have hmark : V ω = true := (hcω hs).elim hAω (hCω hs)
  exact hω.2.mono fun j hj => hj.trans hmark

#print axioms coupling_of_marked
#print axioms marked_fresh_support
end CriticalFK.P1289
