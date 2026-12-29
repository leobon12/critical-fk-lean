import CriticalFK.P166CountSys
import CriticalFK.P166Two

/-! **All targets of one source on one sample space**, and the coupling of two targets. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S08 F14 P165

/-- The branches of a list of targets in one field. -/
def fieldFamily {J : Type} (z : ℝ × ℝ) (r : J → RealRequest) (p : S05.MarkedD × Fld dWin) (i : J) :
    S07.CornerPath :=
  let target := match r i with
    | none => p.1.2
    | some (a, u) => S04.boundaryLabel p.1.1.1.2.2 p.1.2
        ((if a = .left then -u else u) / (z.1 + z.2))
  S07.branchPath (S07.branchInField (p.1.1, target) 0 p.2)

lemma sameField_eq {k : ℕ} (z : ℝ × ℝ) (r : Fin k → RealRequest) :
    sameFieldFamilyLaw z r = (S07.signedInputLaw z 0).map (fieldFamily z r) := rfl
lemma countable_eq (z : ℝ × ℝ) (r : ℕ → RealRequest) :
    countableSameFieldLaw z r = (S07.signedInputLaw z 0).map (fieldFamily z r) := rfl

/-- The branches in the field are measurable (to be proved from the continuation theorem). -/
def FieldMeasurable : Prop := ∀ k z, z ∈ F04.positiveQuadrant → ∀ q : Fin k → RealRequest,
  ValidRequests z q → AEMeasurable (fieldFamily z q) (S07.signedInputLaw z 0)

section
variable (h : S07.L5_1) (hSF : SameField) (hM : FieldMeasurable)
include hM

lemma countable_aemeasurable {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant)
    {q : ℕ → RealRequest} (hq : ∀ k, ValidRequests z fun i : Fin k => q i) :
    AEMeasurable (fieldFamily z q) (S07.signedInputLaw z 0) := by
  refine aemeasurable_pi_iff.2 fun i => ?_
  exact (measurable_pi_apply (Fin.last i)).comp_aemeasurable (hM (i + 1) z hz _ (hq (i + 1)))

include hSF

/-- Finite projections of the countable family. -/
lemma countable_head {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant)
    {q : ℕ → RealRequest} (hq : ∀ k, ValidRequests z fun i : Fin k => q i) (K : ℕ) :
    (countableSameFieldLaw z q).map (head K) = realTargetTreeLaw (K + 1) z fun i : Fin K => q i := by
  rw [countable_eq, AEMeasurable.map_map_of_aemeasurable (measurable_head K).aemeasurable
    (countable_aemeasurable hM hz hq), hSF K z hz _ (hq K)]
  rfl

include h

lemma countable_prob {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant)
    {q : ℕ → RealRequest} (hq : ∀ k, ValidRequests z fun i : Fin k => q i) :
    IsProbabilityMeasure (countableSameFieldLaw z q) := by
  have h1 := real_prob h 1 hz (hq 0)
  refine ⟨?_⟩
  have := h1.measure_univ
  rwa [← countable_head hSF hM hz hq 0, Measure.map_apply (measurable_head 0) .univ, preimage_univ] at this

/-- **Countably many targets.** -/
theorem countableTargets (hp : ∀ b, IsProbabilityMeasure (peelingSequenceLaw b))
    (h2 : ∀ P b z, ConvergingStarts P b z → LocalCoupling P b z) : CountableTargetCoupling := by
  intro P b z hc r q hq
  have hz : z ∈ F04.positiveQuadrant := ⟨hc.2.2.1, hc.2.2.2.1⟩
  have hqv : ∀ k, ValidRequests z fun i : Fin k => q i := fun k => (hq k).1
  have hP := hc.1
  -- the discrete laws of all targets
  have hex : ∀ n, ∃ Q : Measure (ℕ → PeelingSequence), IsProbabilityMeasure Q ∧
      ∀ k, Q.map (fun x (i : Fin k) => x i) = finiteRouteLaw (b n) fun i : Fin k => r n i := fun n =>
    exists_projective _ (fun k => disc_prob hp _ _ _) fun k =>
      route_consistent hp (b n) fun i : Fin (k + 1) => r n i
  choose A hA1 hA2 using hex
  have hρ := countable_prob h hSF hM hz hqv
  let start : ℕ → ℕ → SideLengths := fun n i => requestStart (b n) (r n i)
  -- finite couplings along every subsequence
  have hfin : ∀ ι0 : ℕ → ℕ, StrictMono ι0 → ∀ K : ℕ, ∃ ι : ℕ → ℕ, StrictMono ι ∧
      ∃ μ : Measure ((ℕ → Fin K → PeelingSequence) × (Fin K → S07.CornerPath)),
      IsProbabilityMeasure μ ∧ (∀ n, μ.map (fun x => x.1 n) = (A (ι0 (ι n))).map (head K)) ∧
      μ.map Prod.snd = (countableSameFieldLaw z q).map (head K) ∧
      ∀ᵐ x ∂μ, ∀ i : Fin K, MarkedPreterminal ((P ∘ ι0) ∘ ι) (fun n => start (ι0 (ι n)) i)
        (fun n => x.1 n i) (x.2 i) := fun ι0 hι0 K => by
    have hT : TreeConv P b z (fun n (i : Fin K) => r n i) fun i => q i := treeConv_of hc (hq K)
    obtain ⟨ι, hι, μ, hμ, m1, m2, m3⟩ := tree_good h hp h2 K (K + 1) _ _ z _ _ (hT.sub hι0)
      (reqCount_lt _)
    refine ⟨ι, hι, μ, hμ, fun n => ?_, ?_, m3⟩
    · rw [m1 n]; exact (hA2 (ι0 (ι n)) K).symm
    · rw [m2]; exact (countable_head hSF hM hz hqv K).symm
  let S : Sys (ℕ → PeelingSequence) (ℕ → S07.CornerPath) ℕ Unit :=
    famSys start A (fun _ => countableSameFieldLaw z q) hA1 (fun _ => hρ) measurable_const
      (fun P' b' _ => ∃ ι : ℕ → ℕ, StrictMono ι ∧ P' = P ∘ ι ∧ b' = ι)
      (fun hι ⟨ι0, h0, e1, e2⟩ => ⟨ι0 ∘ _, h0.comp hι, by rw [e1]; rfl, by rw [e2]⟩)
  have happ : S.Approx := by
    rintro _ ι0 ⟨⟩ ⟨_, h0, rfl, rfl⟩ M ε hε
    exact countable_approx (P := P ∘ ι0) (fun n => hP _) (start := fun n => start (ι0 n))
      (A := fun n => A (ι0 n)) (hA := fun n => hA1 _) (hfin ι0 h0) M ε hε
  have hpast : Past P (fun (n : ℕ) (_ : ℕ) (_ : ℕ → ℕ → PeelingSequence) => n)
      (fun (_ : ℕ) (_ : ℕ → ℕ → S07.CornerPath) => ()) :=
    ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ => measurable_const, fun _ => measurable_const⟩
  let eD : ℕ → PeelingSequence := fun _ _ => none
  let eR : ℕ → S07.CornerPath := fun _ => emptyCorner
  obtain ⟨ι, hι, μ, hμ, m1, m2, m3⟩ := coupling S happ eD eR (D := ⊤) hpast
    fun i _ => .of_forall fun v ι hι w _ => ⟨ι, hι, rfl, rfl⟩
  have hone : ∀ {E : Type} [MeasurableSpace E] (e : E) (ν : Measure E) [IsProbabilityMeasure ν],
      (sequentialLaw e (fun _ _ => ν) 1).map (fun x => x 0) = ν := fun {E} _ e ν _ => by
    have hu : Measurable fun y : E => Function.update (fun _ : ℕ => e) 0 y := measurable_update _
    have h0 : Measurable fun x : ℕ → E => x 0 := measurable_pi_apply 0
    have : sequentialLaw e (fun _ _ => ν) 1 = ν.map fun y => Function.update (fun _ : ℕ => e) 0 y := by
      simp only [sequentialLaw]
      have hF : Measurable fun x : ℕ → E => ν.map fun y => Function.update x 0 y :=
        measurable_map_param (μ := fun _ => ν) measurable_const (fun _ => prob_le_one)
          (measurable_update_pair 0)
      exact Measure.dirac_bind hF _
    rw [this, Measure.map_map h0 hu]
    have e' : ((fun x : ℕ → E => x 0) ∘ fun y => Function.update (fun _ : ℕ => e) 0 y) = id := by
      funext y; simp
    rw [e', Measure.map_id]
  let X : (ℕ → ℕ → ℕ → PeelingSequence) × (ℕ → ℕ → S07.CornerPath) →
      (ℕ → ℕ → PeelingSequence) × (ℕ → S07.CornerPath) := fun x => (fun n => x.1 n 0, x.2 0)
  have h10 : ∀ n, Measurable fun x : (ℕ → ℕ → ℕ → PeelingSequence) × (ℕ → ℕ → S07.CornerPath) =>
      x.1 n 0 := fun n => (measurable_pi_apply 0).comp ((measurable_pi_apply n).comp measurable_fst)
  have h20 : Measurable fun x : (ℕ → ℕ → ℕ → PeelingSequence) × (ℕ → ℕ → S07.CornerPath) =>
      x.2 0 := (measurable_pi_apply 0).comp measurable_snd
  have hX : Measurable X := (Measurable.of_eval h10).prodMk h20
  have l1 : ∀ n, μ.map (fun x => x.1 n 0) = A (ι n) := fun n => by
    have ht : Measurable fun x : (ℕ → ℕ → ℕ → PeelingSequence) × (ℕ → ℕ → S07.CornerPath) =>
      trunc eD 1 (x.1 n) := (measurable_trunc eD 1).comp ((measurable_pi_apply n).comp measurable_fst)
    have h0 : Measurable fun x : ℕ → ℕ → PeelingSequence => x 0 := measurable_pi_apply 0
    refine Eq.trans ?_ (hone eD (A (ι n)))
    change _ = (sequentialLaw eD (fun _ _ => S.κ (ι n)) 1).map _
    rw [← m1 n 1, Measure.map_map h0 ht]
    rfl
  have l2 : μ.map (fun x => x.2 0) = countableSameFieldLaw z q := by
    have ht : Measurable fun x : (ℕ → ℕ → ℕ → PeelingSequence) × (ℕ → ℕ → S07.CornerPath) =>
      trunc eR 1 x.2 := (measurable_trunc eR 1).comp measurable_snd
    have h0 : Measurable fun x : ℕ → ℕ → S07.CornerPath => x 0 := measurable_pi_apply 0
    refine Eq.trans ?_ (hone eR (countableSameFieldLaw z q))
    change _ = (sequentialLaw eR (fun _ _ => S.κ' ()) 1).map _
    rw [← m2 1, Measure.map_map h0 ht]
    rfl
  refine ⟨ι, hι, μ.map X, inferInstance, fun n k => ?_, ?_, ?_⟩
  · have hk : Measurable fun x : (ℕ → ℕ → PeelingSequence) × (ℕ → S07.CornerPath) =>
        fun i : Fin k => x.1 n i :=
      Measurable.of_eval fun i => (measurable_pi_apply _).comp ((measurable_pi_apply n).comp measurable_fst)
    have hk' : Measurable fun (x : ℕ → PeelingSequence) (i : Fin k) => x i := measurable_head k
    rw [Measure.map_map hk hX, ← hA2 (ι n) k, ← l1 n, Measure.map_map hk' (h10 n)]
    rfl
  · rw [Measure.map_map measurable_snd hX]; exact l2
  · have hset : MeasurableSet {x : (ℕ → ℕ → PeelingSequence) × (ℕ → S07.CornerPath) | ∀ i,
        MarkedPreterminal (P ∘ ι) (fun n => requestStart (b (ι n)) (r (ι n) i))
          (fun n => x.1 n i) (x.2 i)} := by
      have := Sys.measurableSet_marked S (P ∘ ι) ι
      have e : ∀ x : (ℕ → ℕ → PeelingSequence) × (ℕ → S07.CornerPath),
          S.Marked (P ∘ ι) ι x.1 x.2 ↔ ∀ i, MarkedPreterminal (P ∘ ι)
            (fun n => requestStart (b (ι n)) (r (ι n) i)) (fun n => x.1 n i) (x.2 i) := fun x =>
        famRel_iff fun n => hP _
      simp only [e] at this; exact this
    refine (ae_map_iff hX.aemeasurable hset).2 ?_
    filter_upwards [m3] with x hx
    exact (famRel_iff fun n => hP _).1 (hx 0 (by simp))

/-- **The law of two branches in one field.** -/
theorem two_field {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) {a : F14.Side} {u : ℝ} (h0 : 0 < u)
    (h1 : u < S07.coordinate (continuumSide a) z) :
    continuumTwoTargetLaw z a u = sameFieldTwoTargetLaw z a u := by
  have hq := twoR_valid h0 h1
  have he : Measurable fun w : Fin 2 → S07.CornerPath => (w 0, w 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  rw [← real_two h hz h0 h1, hSF 2 z hz _ hq, sameField_eq,
    AEMeasurable.map_map_of_aemeasurable he.aemeasurable (hM 2 z hz _ hq)]
  rfl

theorem twoTargets (hp : ∀ b, IsProbabilityMeasure (peelingSequenceLaw b))
    (h2 : ∀ P b z, ConvergingStarts P b z → LocalCoupling P b z) : TwoTargetCoupling := by
  intro P b z hc a m u hm hlim h0 h1
  have hz : z ∈ F04.positiveQuadrant := ⟨hc.2.2.1, hc.2.2.2.1⟩
  have hr : RequestsConverge P b z (fun n => twoD a (m n)) (twoR a u) := by
    refine ⟨twoR_valid h0 h1, fun i => ?_⟩
    fin_cases i
    · exact Or.inl ⟨rfl, fun _ => rfl⟩
    · exact Or.inr ⟨a, u, m, rfl, fun n => ⟨rfl, hm n⟩, hlim⟩
  obtain ⟨ι, hι, μ, hμ, m1, m2, m3⟩ := tree_good h hp h2 2 3 P b z _ _ (treeConv_of hc hr)
    (reqCount_lt _)
  let X : (ℕ → Fin 2 → PeelingSequence) × (Fin 2 → S07.CornerPath) →
      (ℕ → PeelingSequence × PeelingSequence) × (S07.CornerPath × S07.CornerPath) :=
    fun x => (fun n => (x.1 n 0, x.1 n 1), (x.2 0, x.2 1))
  have he : ∀ {E : Type} [MeasurableSpace E], Measurable fun w : Fin 2 → E => (w 0, w 1) := by
    intro E _; exact (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hX : Measurable X := (Measurable.of_eval fun n => he.comp
    ((measurable_pi_apply n).comp measurable_fst)).prodMk (he.comp measurable_snd)
  have h10 : ∀ n, Measurable fun x : (ℕ → Fin 2 → PeelingSequence) × (Fin 2 → S07.CornerPath) =>
    x.1 n := fun n => (measurable_pi_apply n).comp measurable_fst
  have good : ∀ x, FamilyMarked (P ∘ ι) (b ∘ ι) ((fun n => twoD a (m n)) ∘ ι) x.1 x.2 ↔
      MarkedPreterminal (P ∘ ι) (b ∘ ι) (fun n => ((X x).1 n).1) (X x).2.1 ∧
      MarkedPreterminal (P ∘ ι) (fun n => redirectStart (b (ι n)) a (m (ι n)))
        (fun n => ((X x).1 n).2) (X x).2.2 := fun x => by
    refine ⟨fun H => ⟨H 0, H 1⟩, fun H i => ?_⟩
    fin_cases i
    · exact H.1
    · exact H.2
  refine ⟨ι, hι, μ.map X, inferInstance, fun n => ?_, ?_, ?_⟩
  · have hn : Measurable fun x : (ℕ → PeelingSequence × PeelingSequence) ×
        (S07.CornerPath × S07.CornerPath) => x.1 n := (measurable_pi_apply n).comp measurable_fst
    rw [Measure.map_map hn hX, ← disc_two hp]
    change _ = (targetTreeLaw 3 (b (ι n)) (twoD a (m (ι n)))).map _
    rw [← m1 n, Measure.map_map he (h10 n)]
    rfl
  · rw [Measure.map_map measurable_snd hX, ← two_field h hSF hM hz h0 h1, ← real_two h hz h0 h1, ← m2,
      Measure.map_map he measurable_snd]
    rfl
  · let Y : (ℕ → PeelingSequence × PeelingSequence) × (S07.CornerPath × S07.CornerPath) →
        (ℕ → Fin 2 → PeelingSequence) × (Fin 2 → S07.CornerPath) :=
      fun y => (fun n => ![(y.1 n).1, (y.1 n).2], ![y.2.1, y.2.2])
    have hs2 : ∀ {E : Type} [MeasurableSpace E], Measurable fun p : E × E => (![p.1, p.2] : Fin 2 → E) := by
      intro E _
      exact Measurable.of_eval fun i => by fin_cases i <;> first | exact measurable_fst | exact measurable_snd
    have hY : Measurable Y := (Measurable.of_eval fun n => hs2.comp
      ((measurable_pi_apply n).comp measurable_fst)).prodMk (hs2.comp measurable_snd)
    have hset : MeasurableSet {x : (ℕ → Fin 2 → PeelingSequence) × (Fin 2 → S07.CornerPath) |
        ∀ j, MarkedPreterminal (P ∘ ι) (fun n => requestStart (b (ι n)) (twoD a (m (ι n)) j))
          (fun n => x.1 n j) (x.2 j)} := by
      have := Sys.measurableSet_marked (treeSys h hp 2 3) (P ∘ ι)
        (fun n => (2, b (ι n), twoD a (m (ι n))))
      have e : ∀ x : (ℕ → Fin 2 → PeelingSequence) × (Fin 2 → S07.CornerPath),
          (treeSys h hp 2 3).Marked (P ∘ ι) (fun n => (2, b (ι n), twoD a (m (ι n)))) x.1 x.2 ↔
          ∀ j, MarkedPreterminal (P ∘ ι) (fun n => requestStart (b (ι n)) (twoD a (m (ι n)) j))
            (fun n => x.1 n j) (x.2 j) := fun x => by
        refine (treeSys_marked h hp 3 fun n => hc.1 _).trans (forall_congr' fun j => ?_)
        simp only [treeStart, Fin.reduceEq, ite_false]
        exact Iff.rfl
      simp only [e] at this; exact this
    refine (ae_map_iff hX.aemeasurable ?_).2 (m3.mono fun x hx => (good x).1 hx)
    have := hset.preimage hY
    refine (congrArg MeasurableSet ?_).mp this
    ext y
    exact good (Y y)
end

end CriticalFK.P166
