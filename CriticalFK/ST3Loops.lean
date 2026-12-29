import CriticalFK.ST3Sphere
import CriticalFK.P12Frechet
import CriticalFK.P12Bottleneck
import CriticalFK.P12FrechetComplete
import CriticalFK.P12ConfigPolish
import CriticalFK.P12CurveAction
import Mathlib.Topology.ContinuousMap.Compact
/-! Unrooted, unoriented loops and locally finite multisets of nonconstant loops.
Constant loops are discarded at the collection level: page 4 matchings cannot
detect them. No simplicity assumption is imposed. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace CriticalFK.ST3
abbrev ParametrizedLoop := C(LoopCircle, Sphere)
/-- Every circle homeomorphism has degree +1 or -1. Thus this infimum includes
all circular orientation-preserving reparametrizations and reversal. -/
def rawLoopDist (η ζ : ParametrizedLoop) : ℝ :=
  sInf (Set.range fun h : LoopCircle ≃ₜ LoopCircle =>
    dist η (ζ.comp ⟨h, h.continuous⟩))
/-- Quotient by zero Fréchet distance, not just by exact reparametrization. -/
def Loop := Quot (fun η ζ : ParametrizedLoop => rawLoopDist η ζ = 0)
def loopOf : ParametrizedLoop → Loop := Quot.mk _
def dLoop (a b : Loop) : ℝ := rawLoopDist (Quot.out a) (Quot.out b)
theorem dLoop_properties :
    (∀ a, dLoop a a = 0) ∧
    (∀ a b, dLoop a b = dLoop b a) ∧
    (∀ a b c, dLoop a c ≤ dLoop a b + dLoop b c) ∧
    (∀ a b, dLoop a b = 0 → a = b) := by
  refine ⟨fun a => P12.frechet_self _, fun a b => P12.frechet_comm _ _,
    fun a b c => P12.frechet_triangle _ _ _, ?_⟩
  intro a b h
  exact (Quot.out_eq a).symm.trans ((Quot.sound (r := fun η ζ : ParametrizedLoop => rawLoopDist η ζ = 0) h).trans (Quot.out_eq b))
instance loopMetric : MetricSpace Loop where
  dist := dLoop
  dist_self := dLoop_properties.1
  dist_comm := dLoop_properties.2.1
  dist_triangle := dLoop_properties.2.2.1
  eq_of_dist_eq_zero := dLoop_properties.2.2.2 _ _
instance loopMeasurable : MeasurableSpace Loop := borel Loop
instance loopBorel : BorelSpace Loop := ⟨rfl⟩
theorem dLoop_loopOf (η ζ : ParametrizedLoop) :
    dLoop (loopOf η) (loopOf ζ) = rawLoopDist η ζ := by
  exact P12.frechet_congr (P12.frechet_out η) (P12.frechet_out ζ)
theorem loopOf_continuous : Continuous loopOf := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro η ζ
  change dLoop (loopOf η) (loopOf ζ) ≤ (1 : ℝ≥0) * dist η ζ
  rw [dLoop_loopOf]
  exact (P12.frechet_le_dist η ζ).trans_eq (by simp)
def Loop.trace (a : Loop) : Set Sphere :=
  Set.range ((Quot.out a : ParametrizedLoop) : LoopCircle → Sphere)
def Loop.diameter (a : Loop) : ℝ := Metric.diam a.trace
theorem trace_loopOf (η : ParametrizedLoop) :
    (loopOf η).trace = Set.range η := by
  exact P12.frechet_zero_range (P12.frechet_out η)
theorem diameter_lipschitz (a b : Loop) :
    |a.diameter - b.diameter| ≤ 2 * dLoop a b := by
  exact P12.frechet_diameter (Quot.out a) (Quot.out b)
/-- Simplicity means existence of an injective circle representative. -/
def Loop.IsSimple (a : Loop) : Prop :=
  ∃ η : ParametrizedLoop, loopOf η = a ∧ Function.Injective η
abbrev NonconstantLoop := {a : Loop // 0 < a.diameter}
/-- Multiplicities are finite at each nonconstant loop, with finitely many
positive-multiplicity loops above every positive diameter threshold. -/
structure LoopCollection where
  multiplicity : NonconstantLoop → ℕ
  locallyFinite : ∀ ε : ℝ, 0 < ε →
    {a | ε < a.val.diameter ∧ multiplicity a ≠ 0}.Finite
def emptyCollection : LoopCollection :=
  ⟨fun _ => 0, fun _ _ => by simp⟩
instance : Inhabited LoopCollection := ⟨emptyCollection⟩
/-- An occurrence, not just a loop value: equal loops can have distinct copies. -/
def Occurrence (Γ : LoopCollection) := {p : NonconstantLoop × ℕ // p.2 < Γ.multiplicity p.1}
def occurrenceLoop {Γ : LoopCollection} (i : Occurrence Γ) : Loop := i.val.1.val
theorem occurrence_countable (Γ : LoopCollection) : Countable (Occurrence Γ) := by
  let S : Set NonconstantLoop := {a | Γ.multiplicity a ≠ 0}
  have hs : S.Countable := by
    apply (Set.countable_iUnion (fun n : ℕ =>
      (Γ.locallyFinite (1 / ((n : ℝ) + 1)) (by positivity)).countable)).mono
    intro a ha
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt a.property
    exact Set.mem_iUnion.mpr ⟨n, hn, ha⟩
  letI : Countable S := hs.to_subtype
  let f : Occurrence Γ → S × ℕ := fun i =>
    (⟨i.val.1, Nat.ne_zero_of_lt i.property⟩, i.val.2)
  apply Function.Injective.countable (f := f)
  intro i j h
  apply Subtype.ext
  have h₁ := congrArg (fun p : S × ℕ => p.1.val) h
  have h₂ := congrArg Prod.snd h
  exact Prod.ext h₁ h₂


theorem finite_large_occurrences (Γ : LoopCollection) (ε : ℝ) (hε : 0 < ε) :
    {i : Occurrence Γ | ε < (occurrenceLoop i).diameter}.Finite := by
  let S : Set NonconstantLoop := {a | ε < a.val.diameter ∧ Γ.multiplicity a ≠ 0}
  let T : Set (Occurrence Γ) := {i | ε < (occurrenceLoop i).diameter}
  have hS : S.Finite := Γ.locallyFinite ε hε
  letI : Finite S := hS.to_subtype
  let f : T → (a : S) × Fin (Γ.multiplicity a.val) := fun i =>
    ⟨⟨i.val.val.1, i.property, Nat.ne_zero_of_lt i.val.property⟩,
      ⟨i.val.val.2, i.val.property⟩⟩
  apply Set.finite_coe_iff.mp
  apply Finite.of_injective f
  intro i j h
  apply Subtype.ext
  apply Subtype.ext
  apply Prod.ext
  · exact congrArg (fun a => a.1.val) h
  · exact congrArg (fun a => a.2.val) h


/-- A partial bijection is an equivalence between subsets of the occurrence sets. -/
structure PartialMatching (Γ Δ : LoopCollection) where
  source : Set (Occurrence Γ)
  target : Set (Occurrence Δ)
  equiv : source ≃ target

def PartialMatching.HasTolerance {Γ Δ : LoopCollection}
    (M : PartialMatching Γ Δ) (ε : ℝ) : Prop :=
  (∀ i : M.source, dLoop (occurrenceLoop i.val) (occurrenceLoop (M.equiv i).val) ≤ ε) ∧
  (∀ i, i ∉ M.source → (occurrenceLoop i).diameter ≤ ε) ∧
  (∀ j, j ∉ M.target → (occurrenceLoop j).diameter ≤ ε)

/-- Exactly the epsilon-matching from page 4, on occurrences. -/
def EpsilonMatching (ε : ℝ) (Γ Δ : LoopCollection) : Prop :=
  ∃ M : PartialMatching Γ Δ, M.HasTolerance ε

def MatchingConverges (Γ : ℕ → LoopCollection) (Δ : LoopCollection) : Prop :=
  ∀ ε > 0, ∀ᶠ n in atTop, EpsilonMatching ε (Γ n) Δ

/-- Bottleneck tolerance: deleting a loop costs half its diameter. This choice
obeys the triangle inequality because diameter/2 is 1-Lipschitz for dLoop. -/
def BottleneckMatching (ε : ℝ) (Γ Δ : LoopCollection) : Prop :=
  ∃ M : PartialMatching Γ Δ,
    (∀ i : M.source, dLoop (occurrenceLoop i.val) (occurrenceLoop (M.equiv i).val) ≤ ε) ∧
    (∀ i, i ∉ M.source → (occurrenceLoop i).diameter / 2 ≤ ε) ∧
    (∀ j, j ∉ M.target → (occurrenceLoop j).diameter / 2 ≤ ε)

def collectionDist (Γ Δ : LoopCollection) : ℝ :=
  sInf {ε : ℝ | 0 ≤ ε ∧ BottleneckMatching ε Γ Δ}

end CriticalFK.ST3

namespace CriticalFK.P12
open CriticalFK.ST3

lemma bottleneck_iff (ε : ℝ) (Γ Δ : LoopCollection) :
    BottleneckMatching ε Γ Δ ↔
      Matches (fun a : NonconstantLoop => a.val.diameter) ε Γ.multiplicity Δ.multiplicity := by
  rw [matches_iff_partial]
  constructor
  · rintro ⟨M, hM⟩
    exact ⟨M.source, M.target, M.equiv, hM⟩
  · rintro ⟨S, T, e, h⟩
    exact ⟨⟨S, T, e⟩, h⟩

lemma collectionDist_eq (Γ Δ : LoopCollection) :
    collectionDist Γ Δ = bdist (fun a : NonconstantLoop => a.val.diameter)
      Γ.multiplicity Δ.multiplicity := by
  simp only [collectionDist, bdist, bottleneck_iff]

lemma diameter_bound (a : NonconstantLoop) :
    a.val.diameter / 2 ≤ Metric.diam (Set.univ : Set Sphere) / 2 := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Metric.diam_mono (Set.subset_univ _) isCompact_univ.isBounded

end CriticalFK.P12

namespace CriticalFK.ST3

theorem collectionDist_properties :
    (∀ Γ, collectionDist Γ Γ = 0) ∧
    (∀ Γ Δ, collectionDist Γ Δ = collectionDist Δ Γ) ∧
    (∀ Γ Δ Ξ, collectionDist Γ Ξ ≤ collectionDist Γ Δ + collectionDist Δ Ξ) ∧
    (∀ Γ Δ, collectionDist Γ Δ = 0 → Γ = Δ) := by
  have hw (a b : NonconstantLoop) :
      |a.val.diameter - b.val.diameter| ≤ 2 * dist a b := diameter_lipschitz a.val b.val
  have hB : 0 ≤ Metric.diam (Set.univ : Set Sphere) / 2 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro Γ
    rw [P12.collectionDist_eq]
    exact P12.bdist_self _ _
  · intro Γ Δ
    simp only [P12.collectionDist_eq]
    exact P12.bdist_comm _ _ _
  · intro Γ Δ Ξ
    simp only [P12.collectionDist_eq]
    exact P12.bdist_triangle hw _ _ _ hB P12.diameter_bound
  · intro Γ Δ h
    rw [P12.collectionDist_eq] at h
    have he := P12.bdist_separates (fun a : NonconstantLoop => a.property) hw
      Γ.locallyFinite Δ.locallyFinite hB P12.diameter_bound h
    cases Γ
    cases Δ
    congr


instance collectionMetric : MetricSpace LoopCollection where
  dist := collectionDist
  dist_self := collectionDist_properties.1
  dist_comm := collectionDist_properties.2.1
  dist_triangle := collectionDist_properties.2.2.1
  eq_of_dist_eq_zero := collectionDist_properties.2.2.2 _ _

instance collectionMeasurable : MeasurableSpace LoopCollection := borel LoopCollection
instance collectionBorel : BorelSpace LoopCollection := ⟨rfl⟩

end CriticalFK.ST3

namespace CriticalFK.P12
open CriticalFK.ST3

lemma epsilon_dist_le (ε : ℝ) (hε : 0 ≤ ε) (Γ Δ : LoopCollection)
    (h : EpsilonMatching ε Γ Δ) : collectionDist Γ Δ ≤ ε := by
  rw [collectionDist_eq]
  apply bdist_le hε
  apply (bottleneck_iff ε Γ Δ).mp
  obtain ⟨M, hd, hS, hT⟩ := h
  exact ⟨M, hd, fun i hi => by linarith [hS i hi], fun j hj => by linarith [hT j hj]⟩

lemma dist_lt_matching (ε : ℝ) (Γ Δ : LoopCollection)
    (h : collectionDist Γ Δ < ε) : EpsilonMatching (2 * ε) Γ Δ := by
  rw [collectionDist_eq] at h
  obtain ⟨δ, hδ, hδε, hM⟩ := bdist_exists_lt
    (show 0 ≤ Metric.diam (Set.univ : Set Sphere) / 2 by positivity) diameter_bound h
  obtain ⟨M, hd, hS, hT⟩ := (bottleneck_iff δ Γ Δ).mpr hM
  exact ⟨M, fun i => by linarith [hd i],
    fun i hi => by linarith [hS i hi], fun j hj => by linarith [hT j hj]⟩

end CriticalFK.P12

namespace CriticalFK.ST3

theorem collection_tendsto_iff (Γ : ℕ → LoopCollection) (Δ : LoopCollection) :
    Tendsto Γ atTop (𝓝 Δ) ↔ MatchingConverges Γ Δ := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h ε hε
    filter_upwards [h (ε / 2) (by positivity)] with n hn
    have hmatch := P12.dist_lt_matching (ε / 2) (Γ n) Δ hn
    simpa only [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using hmatch
  · intro h ε hε
    filter_upwards [h (ε / 2) (by positivity)] with n hn
    have hd := P12.epsilon_dist_le (ε / 2) (by positivity) (Γ n) Δ hn
    exact hd.trans_lt (by linarith)


theorem matching_converges_iff_tolerances (Γ : ℕ → LoopCollection) (Δ : LoopCollection) :
    MatchingConverges Γ Δ ↔ ∃ ε : ℕ → ℝ,
      (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ n, EpsilonMatching (ε n) (Γ n) Δ := by
  constructor
  · intro h
    have hd := tendsto_iff_dist_tendsto_zero.mp ((collection_tendsto_iff Γ Δ).mpr h)
    refine ⟨fun n => 2 * (dist (Γ n) Δ + 1 / ((n : ℝ) + 1)), ?_, ?_, ?_⟩
    · intro n
      have hn : 0 ≤ dist (Γ n) Δ := dist_nonneg
      positivity
    · convert (tendsto_const_nhds.mul
        (hd.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))) using 1 <;> norm_num
    · intro n
      apply P12.dist_lt_matching
      change dist (Γ n) Δ < dist (Γ n) Δ + 1 / ((n : ℝ) + 1)
      have hp : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  · rintro ⟨ε, hε, hlim, hM⟩
    apply (collection_tendsto_iff Γ Δ).mp
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun _ => dist_nonneg)
      (fun n => P12.epsilon_dist_le (ε n) (hε n).le (Γ n) Δ (hM n)) hlim


end CriticalFK.ST3

namespace CriticalFK.P12
open CriticalFK.ST3

lemma loop_complete : CompleteSpace Loop :=
  frechet_complete loopOf (fun a => Quot.exists_rep a) dLoop_loopOf

lemma loop_secondCountable : SecondCountableTopology Loop :=
  frechet_secondCountable loopOf (fun a => Quot.exists_rep a) dLoop_loopOf

def loopWeight : Weight Loop where
  w := Loop.diameter
  nonneg _ := Metric.diam_nonneg
  lip := diameter_lipschitz
  bound := Metric.diam (Set.univ : Set Sphere)
  bound_nonneg := Metric.diam_nonneg
  le_bound a := Metric.diam_mono (Set.subset_univ a.trace) isCompact_univ.isBounded

def collectionEquiv : LoopCollection ≃ Config loopWeight where
  toFun Γ := ⟨Γ.multiplicity, Γ.locallyFinite⟩
  invFun Γ := ⟨Γ.mult, Γ.finite⟩

def collectionIsometry : LoopCollection ≃ᵢ Config loopWeight where
  toEquiv := collectionEquiv
  isometry_toFun := Isometry.of_dist_eq (fun Γ Δ => (collectionDist_eq Γ Δ).symm)

end CriticalFK.P12

namespace CriticalFK.ST3

theorem collection_polish : PolishSpace LoopCollection := by
  letI := P12.loop_complete
  letI := P12.loop_secondCountable
  have hzero : P12.loopWeight.w (loopOf (ContinuousMap.const LoopCircle (OnePoint.infty : Sphere))) = 0 := by
    change (loopOf (ContinuousMap.const LoopCircle (OnePoint.infty : Sphere))).diameter = 0
    rw [Loop.diameter, trace_loopOf]
    change Metric.diam (Set.range fun _ : LoopCircle => (OnePoint.infty : Sphere)) = 0
    rw [Set.range_const, Metric.diam_singleton]
  letI := P12.config_polish _ hzero
  exact P12.collectionIsometry.toHomeomorph.isClosedEmbedding.polishSpace

theorem collection_secondCountable : SecondCountableTopology LoopCollection := by
  letI := collection_polish
  infer_instance


/-- Counting with multiplicity, useful for Poisson Laplace functionals. -/
def loopSum (Γ : LoopCollection) (f : Loop → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' i : Occurrence Γ, f (occurrenceLoop i)

def LoopCollection.IsSimpleDisjoint (Γ : LoopCollection) : Prop :=
  (∀ i : Occurrence Γ, (occurrenceLoop i).IsSimple) ∧
  ∀ i j : Occurrence Γ, i ≠ j → Disjoint (occurrenceLoop i).trace (occurrenceLoop j).trace

/-- The action is specified through representatives, then uniquely descended. -/
def Loop.map (f : Sphere ≃ₜ Sphere) (a : Loop) : Loop :=
  loopOf ((⟨f, f.continuous⟩ : C(Sphere, Sphere)).comp (Quot.out a))

theorem loop_map_wellDefined (f : Sphere ≃ₜ Sphere) (η : ParametrizedLoop) :
    (loopOf η).map f = loopOf ((⟨f, f.continuous⟩ : C(Sphere, Sphere)).comp η) := by
  exact P12.Curve.map_of f η


def IsImageCollection (f : Sphere ≃ₜ Sphere) (Γ Δ : LoopCollection) : Prop :=
  ∃ e : Occurrence Γ ≃ Occurrence Δ,
    ∀ i, occurrenceLoop (e i) = (occurrenceLoop i).map f

end CriticalFK.ST3
namespace CriticalFK.P12
open CriticalFK.ST3

def loopEquiv (f : Sphere ≃ₜ Sphere) : NonconstantLoop ≃ NonconstantLoop := Curve.posEquiv f

lemma loopEquiv_small (f : Sphere ≃ₜ Sphere) : Config.Small (W := loopWeight) (loopEquiv f) := by
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := Curve.map_diameter_small (X := LoopCircle) f ε hε
  exact ⟨δ, hδ, fun a ha => hd a.val ha⟩

lemma loopEquiv_uniform (f : Sphere ≃ₜ Sphere) : UniformContinuous (loopEquiv f) :=
  Curve.posEquiv_uniform f

end CriticalFK.P12
namespace CriticalFK.ST3

theorem imageCollection_exists_unique (f : Sphere ≃ₜ Sphere) (Γ : LoopCollection) :
    ∃! Δ, IsImageCollection f Γ Δ := by
  let e := P12.loopEquiv f
  have he := P12.loopEquiv_small f
  let m := P12.collectionEquiv Γ
  let n := P12.Config.push (W := P12.loopWeight) e he m
  refine ⟨P12.collectionEquiv.symm n, ⟨P12.Config.pushOcc (W := P12.loopWeight) e he m, fun _ => rfl⟩, ?_⟩
  rintro Δ ⟨E, hE⟩
  apply P12.collectionEquiv.injective
  exact P12.Config.push_unique (W := P12.loopWeight) e he m (P12.collectionEquiv Δ) E
    (fun i => Subtype.ext (hE i))


def mapCollection (f : Sphere ≃ₜ Sphere) (Γ : LoopCollection) : LoopCollection :=
  (imageCollection_exists_unique f Γ).exists.choose

theorem mapCollection_spec (f : Sphere ≃ₜ Sphere) (Γ : LoopCollection) :
    IsImageCollection f Γ (mapCollection f Γ) := by
  exact (imageCollection_exists_unique f Γ).exists.choose_spec


theorem mapCollection_continuous (f : Sphere ≃ₜ Sphere) :
    Continuous (mapCollection f) := by
  let e := P12.loopEquiv f
  have he := P12.loopEquiv_small f
  let T := P12.Config.push (W := P12.loopWeight) e he
  have h (Γ : LoopCollection) : mapCollection f Γ = P12.collectionEquiv.symm (T (P12.collectionEquiv Γ)) := by
    apply (imageCollection_exists_unique f Γ).unique (mapCollection_spec f Γ)
    exact ⟨P12.Config.pushOcc (W := P12.loopWeight) e he (P12.collectionEquiv Γ), fun _ => rfl⟩
  have hc : Continuous (fun Γ => P12.collectionIsometry.symm (T (P12.collectionIsometry Γ))) :=
    P12.collectionIsometry.symm.continuous.comp
      ((P12.Config.push_continuous (W := P12.loopWeight) e he (P12.loopEquiv_uniform f)).comp
        P12.collectionIsometry.continuous)
  exact hc.congr (fun Γ => (h Γ).symm)


end CriticalFK.ST3
