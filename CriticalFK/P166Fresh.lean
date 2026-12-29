import CriticalFK.P166TreeNext

/-! **Countably many fresh families.** The only thing about the common field which is used is
that the family of branches in one field has the law of the real target tree. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S08 F14 P165

variable {k : ℕ}

/-- The branches of one field have the law of the target tree. -/
def SameField : Prop := ∀ k z, z ∈ F04.positiveQuadrant → ∀ q : Fin k → RealRequest,
  ValidRequests z q → realTargetTreeLaw (k + 1) z q = sameFieldFamilyLaw z q

lemma treeConv_of {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ} {r : ℕ → Fin k → DiscreteRequest}
    {q : Fin k → RealRequest} (h1 : ConvergingStarts P b z) (h2 : RequestsConverge P b z r q) :
    TreeConv P b z r q := by
  refine ⟨h1, h2.1, fun i => ?_⟩
  rcases h2.2 i with ⟨g1, g2⟩ | ⟨a, u, h, g1, g2, g3⟩
  · rw [g1]; intro ε _; exact .of_forall fun n o ho => by
      change r n i = some o at ho; rw [g2 n] at ho; simp at ho
  · rw [g1]; exact ⟨h, .of_forall g2, g3⟩

lemma reqCount_lt (q : Fin k → RealRequest) : reqCount q < k + 1 :=
  Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin k))

def famD (b : ℕ → (ℕ → Fin k → PeelingSequence) → SideLengths)
    (r : ℕ → (ℕ → Fin k → PeelingSequence) → Fin k → DiscreteRequest) (i : ℕ)
    (w : ℕ → Fin k → PeelingSequence) : DData k := (2, b i w, r i w)
def famR (z : ℕ → (ℕ → Fin k → S07.CornerPath) → ℝ × ℝ)
    (q : ℕ → (ℕ → Fin k → S07.CornerPath) → Fin k → RealRequest) (i : ℕ)
    (v : ℕ → Fin k → S07.CornerPath) : RData k := (2, z i v, q i v)

section
variable (h : S07.L5_1) (hp : ∀ b, IsProbabilityMeasure (peelingSequenceLaw b))
  (h2 : ∀ P b z, ConvergingStarts P b z → LocalCoupling P b z) (hSF : SameField)
  {P : ℕ → ℝ} {b : ℕ → ℕ → (ℕ → Fin k → PeelingSequence) → SideLengths}
  {r : ℕ → ℕ → (ℕ → Fin k → PeelingSequence) → Fin k → DiscreteRequest}
  {z : ℕ → (ℕ → Fin k → S07.CornerPath) → ℝ × ℝ}
  {q : ℕ → (ℕ → Fin k → S07.CornerPath) → Fin k → RealRequest}
include h hp

omit h hp in
lemma fam_past (H : FreshFamilyStarts k P b r z q) :
    Past P (fun n => famD (b n) (r n)) (famR z q) := by
  refine ⟨fun n i x y hx => ?_, fun i x y hx => ?_, fun n i => ?_, fun i => ?_⟩
  · simp only [famD, (H.1 n).1 i x y hx, (H.1 n).2 i x y hx]
  · simp only [famR, H.2.1 i x y hx, H.2.2.1 i x y hx]
  · exact measurable_const.prodMk ((H.2.2.2.1 n i).1.prodMk (H.2.2.2.1 n i).2)
  · exact measurable_const.prodMk ((H.2.2.2.2.1 i).1.prodMk (H.2.2.2.2.1 i).2)

omit hp in
/-- The step law of the model equals the law in the field, for valid data. -/
lemma realLaw_field (hSF : SameField) {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant)
    {q : Fin k → RealRequest} (hq : ValidRequests z q) :
    realLaw (k + 1) (2, z, q) = sameFieldFamilyLaw z q := by
  have := real_prob h (k + 1) hz hq
  rw [← hSF k z hz q hq]
  unfold realLaw realLaw0
  simp only [Fin.reduceEq, ite_false]
  exact probize_eq _ _

lemma fam_marked (hP : ∀ n, 1 < P n) {ι : ℕ → ℕ} (i : ℕ) (w : ℕ → ℕ → Fin k → PeelingSequence)
    (v : Fin k → S07.CornerPath) :
    (treeSys h hp k (k + 1)).Marked (P ∘ ι) (fun n => famD (b (ι n)) (r (ι n)) i (w n))
      (fun n => w n i) v ↔
    FamilyMarked (P ∘ ι) (fun n => b (ι n) i (w n)) (fun n => r (ι n) i (w n)) (fun n => w n i) v := by
  refine (treeSys_marked h hp (k + 1) fun n => hP _).trans (forall_congr' fun j => ?_)
  simp only [treeStart, famD, Fin.reduceEq, ite_false]
  exact Iff.rfl

/-- The laws of the first `d` steps agree if this holds for the earlier steps. -/
lemma fam_converge (hP : ∀ n, 1 < P n) (H : FreshFamilyStarts k P b r z q) {D : ℕ∞}
    (hE : ∀ i : ℕ, (i : ℕ∞) < D → sequentialLaw deadR (fun i v => realLaw (k + 1) (famR z q i v)) i =
      sequentialLaw deadR (fun i v => sameFieldFamilyLaw (z i v) (q i v)) i) :
    StepsConverge (treeSys h hp k (k + 1)) deadR D P (fun n => famD (b n) (r n)) (famR z q) := by
  intro i hi
  change ∀ᵐ v ∂sequentialLaw deadR (fun i v => realLaw (k + 1) (famR z q i v)) i, _
  rw [hE i hi]
  filter_upwards [H.2.2.2.2.2 i] with v hv ι hι w hm
  obtain ⟨g1, g2⟩ := hv ι hι w fun j hj => (fam_marked h hp hP j w (v j)).1 (hm j hj)
  exact ⟨fun n => hP _, Or.inr (Or.inr ⟨rfl, .of_forall fun _ => rfl, treeConv_of g1 g2,
    reqCount_lt _⟩)⟩

include h2 in
/-- Almost every history of the first `d` steps gives valid data for the next step. -/
lemma fam_valid (hP : ∀ n, 1 < P n) (H : FreshFamilyStarts k P b r z q) (d : ℕ)
    (hE : ∀ i ≤ d, sequentialLaw deadR (fun i v => realLaw (k + 1) (famR z q i v)) i =
      sequentialLaw deadR (fun i v => sameFieldFamilyLaw (z i v) (q i v)) i) :
    ∀ᵐ v ∂sequentialLaw deadR (fun i v => realLaw (k + 1) (famR z q i v)) d,
      z d v ∈ F04.positiveQuadrant ∧ ValidRequests (z d v) (q d v) := by
  have h0 := countable_starts
  have h0' := countable_occurrence
  obtain ⟨ι, hι, μ, hμ, -, m2, m3⟩ := coupling (treeSys h hp k (k + 1))
    (treeSys_approx h hp h2 (tree_good h hp h2 k (k + 1))) deadD deadR (fam_past H)
    (fam_converge h hp hP H (D := d) fun i hi => hE i (by exact_mod_cast hi.le))
  have hlast := H.2.2.2.2.2 d
  change ∀ᵐ v ∂sequentialLaw deadR (fun i v => sameFieldFamilyLaw (z i v) (q i v)) d, _ at hlast
  have ht : Measurable fun x : (ℕ → ℕ → Fin k → PeelingSequence) × (ℕ → Fin k → S07.CornerPath) =>
    trunc deadR d x.2 := (measurable_trunc deadR d).comp measurable_snd
  have e : μ.map (fun x => trunc deadR d x.2) =
    sequentialLaw deadR (fun i v => realLaw (k + 1) (famR z q i v)) d := m2 d
  rw [← hE d le_rfl, ← e] at hlast
  rw [← e]
  have hset : MeasurableSet {v : ℕ → Fin k → S07.CornerPath |
      z d v ∈ F04.positiveQuadrant ∧ ValidRequests (z d v) (q d v)} :=
    (measurableSet_valid k).preimage ((H.2.2.2.2.1 d).1.prodMk (H.2.2.2.2.1 d).2)
  refine (ae_map_iff ht.aemeasurable hset).2 ?_
  filter_upwards [ae_of_ae_map ht.aemeasurable hlast, m3] with x h1 h3
  obtain ⟨g1, g2⟩ := h1 ι hι x.1 fun j hj => by
    rw [trunc_apply _ hj]
    exact (fam_marked h hp hP j x.1 _).1 (h3 j (by exact_mod_cast hj))
  exact ⟨⟨g1.2.2.1, g1.2.2.2.1⟩, g2.1⟩

include h2 hSF in
theorem fam_laws (hP : ∀ n, 1 < P n) (H : FreshFamilyStarts k P b r z q) (d : ℕ) :
    sequentialLaw deadR (fun i v => realLaw (k + 1) (famR z q i v)) d =
      sequentialLaw deadR (fun i v => sameFieldFamilyLaw (z i v) (q i v)) d := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    refine sequentialLaw_congr deadR d fun i hi => ?_
    filter_upwards [fam_valid h hp h2 hP H i fun j hj => ih j (by omega)] with v hv
    exact realLaw_field h hSF hv.1 hv.2

include h2 hSF in
/-- One coupling of all fresh families. -/
theorem fam_coupling (H : FreshFamilyStarts k P b r z q) (hP : ∀ n, 1 < P n) :
    ∃ ι : ℕ → ℕ, StrictMono ι ∧
    ∃ μ : Measure ((ℕ → ℕ → Fin k → PeelingSequence) × (ℕ → Fin k → S07.CornerPath)),
      IsProbabilityMeasure μ ∧
      (∀ n d, μ.map (fun x => trunc deadD d (x.1 n)) = sequentialLaw deadD
        (fun i w => finiteRouteLaw (b (ι n) i w) (r (ι n) i w)) d) ∧
      (∀ d, μ.map (fun x => trunc deadR d x.2) = sequentialLaw deadR
        (fun i v => sameFieldFamilyLaw (z i v) (q i v)) d) ∧
      ∀ᵐ x ∂μ, ∀ i, FamilyMarked (P ∘ ι) (fun n => b (ι n) i (x.1 n))
        (fun n => r (ι n) i (x.1 n)) (fun n => x.1 n i) (x.2 i) := by
  have h0 := countable_starts
  have h0' := countable_occurrence
  obtain ⟨ι, hι, μ, hμ, m1, m2, m3⟩ := coupling (treeSys h hp k (k + 1))
    (treeSys_approx h hp h2 (tree_good h hp h2 k (k + 1))) deadD deadR (fam_past H)
    (fam_converge h hp hP H (D := ⊤) fun i _ => fam_laws h hp h2 hSF hP H i)
  refine ⟨ι, hι, μ, hμ, fun n d => (m1 n d).trans ?_, fun d => (m2 d).trans
    (fam_laws h hp h2 hSF hP H d), ?_⟩
  · congr 1
  · filter_upwards [m3] with x hx i
    exact (fam_marked h hp hP i x.1 _).1 (hx i (by simp))
end

/-- The first start forces `1 < P n`. -/
lemma fresh_one {P : ℕ → ℝ} {b : ℕ → ℕ → (ℕ → Fin k → PeelingSequence) → SideLengths}
    {r : ℕ → ℕ → (ℕ → Fin k → PeelingSequence) → Fin k → DiscreteRequest}
    {z : ℕ → (ℕ → Fin k → S07.CornerPath) → ℝ × ℝ}
    {q : ℕ → (ℕ → Fin k → S07.CornerPath) → Fin k → RealRequest}
    (H : FreshFamilyStarts k P b r z q) (n : ℕ) : 1 < P n := by
  have h0 := H.2.2.2.2.2 0
  simp only [sequentialLaw] at h0
  obtain ⟨v, hv⟩ := h0.exists
  exact (hv id strictMono_id (fun _ _ _ _ => none) fun j hj => absurd hj (Nat.not_lt_zero j)).1.1 n

theorem countableFresh (h : S07.L5_1) (hp : ∀ b, IsProbabilityMeasure (peelingSequenceLaw b))
    (h2 : ∀ P b z, ConvergingStarts P b z → LocalCoupling P b z) (hSF : SameField) :
    CountableFreshCoupling := by
  intro k P b r z q H
  obtain ⟨ι, hι, μ, hμ, m1, m2, m3⟩ := fam_coupling h hp h2 hSF H (fresh_one H)
  refine ⟨ι, hι, μ, hμ, fun n d => ?_, fun d => ?_, m3⟩
  · have hf : Measurable fun (w : ℕ → Fin k → PeelingSequence) (i : Fin d) => w i :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    have ht : Measurable fun x : (ℕ → ℕ → Fin k → PeelingSequence) × (ℕ → Fin k → S07.CornerPath) =>
      trunc deadD d (x.1 n) := (measurable_trunc deadD d).comp ((measurable_pi_apply n).comp measurable_fst)
    change _ = (sequentialLaw deadD _ d).map _
    rw [← m1 n d, Measure.map_map hf ht]
    congr 1
    funext x i
    exact (trunc_apply _ i.2 _).symm
  · have hf : Measurable fun (w : ℕ → Fin k → S07.CornerPath) (i : Fin d) => w i :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    have ht : Measurable fun x : (ℕ → ℕ → Fin k → PeelingSequence) × (ℕ → Fin k → S07.CornerPath) =>
      trunc deadR d x.2 := (measurable_trunc deadR d).comp measurable_snd
    change _ = (sequentialLaw deadR _ d).map _
    rw [← m2 d, Measure.map_map hf ht]
    congr 1
    funext x i
    exact (trunc_apply _ i.2 _).symm

theorem finiteTree (h : S07.L5_1) (hp : ∀ b, IsProbabilityMeasure (peelingSequenceLaw b))
    (h2 : ∀ P b z, ConvergingStarts P b z → LocalCoupling P b z) (hSF : SameField) :
    FiniteRouteTreeCoupling := by
  intro k P b r z q H d
  obtain ⟨ι, hι, μ, hμ, m1, m2, m3⟩ := fam_coupling h hp h2 hSF H (fresh_one H)
  let X : (ℕ → ℕ → Fin k → PeelingSequence) × (ℕ → Fin k → S07.CornerPath) →
      (ℕ → ℕ → Fin k → PeelingSequence) × (ℕ → Fin k → S07.CornerPath) :=
    fun x => (fun n => trunc deadD d (x.1 n), trunc deadR d x.2)
  have hX : Measurable X := (Measurable.of_eval fun n => (measurable_trunc deadD d).comp
    ((measurable_pi_apply n).comp measurable_fst)).prodMk ((measurable_trunc deadR d).comp measurable_snd)
  refine ⟨ι, hι, μ.map X, inferInstance, fun n => ?_, ?_, ?_⟩
  · have hn : Measurable fun x : (ℕ → ℕ → Fin k → PeelingSequence) × (ℕ → Fin k → S07.CornerPath) =>
      x.1 n := (measurable_pi_apply n).comp measurable_fst
    rw [Measure.map_map hn hX]; exact m1 n d
  · rw [Measure.map_map measurable_snd hX]; exact m2 d
  · have hP := fresh_one H
    have h0 := countable_starts
    have h0' := countable_occurrence
    let S := treeSys h hp k (k + 1)
    have hset : MeasurableSet {x : (ℕ → ℕ → Fin k → PeelingSequence) × (ℕ → Fin k → S07.CornerPath) |
        ∀ i < d, FamilyMarked (P ∘ ι) (fun n => b (ι n) i (x.1 n))
          (fun n => r (ι n) i (x.1 n)) (fun n => x.1 n i) (x.2 i)} := by
      simp only [← fam_marked h hp hP, Sys.Marked, eventually_atTop, ofPred_forall, ofPred_exists]
      refine .iInter fun i => .iInter fun _ => .iInter fun τ => .iUnion fun N => .iInter fun n =>
        .iInter fun _ => ?_
      have hr : MeasurableSet {q : (DData k × ℕ) × (Fin k → PeelingSequence) |
          S.rel τ ((P ∘ ι) n) q.1.1 q.2 q.1.2} := by
        have : Measurable fun q : (DData k × ℕ) × (Fin k → PeelingSequence) =>
            S.rel τ ((P ∘ ι) n) q.1.1 q.2 q.1.2 :=
          measurable_from_prod_countable_right fun q =>
            measurableSet_setOfPred.1 (S.rel_meas τ ((P ∘ ι) n) q.1 q.2)
        exact measurableSet_setOfPred.2 this
      have hx : Measurable fun x : (ℕ → ℕ → Fin k → PeelingSequence) × (ℕ → Fin k → S07.CornerPath) =>
        x.1 n := (measurable_pi_apply n).comp measurable_fst
      exact hr.preimage (((((fam_past H).mb (ι n) i).comp hx).prodMk ((S.cell_meas τ).comp
        ((measurable_pi_apply i).comp measurable_snd))).prodMk ((measurable_pi_apply i).comp hx))
    refine (ae_map_iff hX.aemeasurable hset).2 ?_
    filter_upwards [m3] with x hx i hi
    have hw : ∀ n j, j < i → trunc deadD d (x.1 n) j = x.1 n j := fun n j hj =>
      trunc_apply _ (hj.trans hi) _
    have hb : ∀ n, b (ι n) i (trunc deadD d (x.1 n)) = b (ι n) i (x.1 n) := fun n =>
      (H.1 (ι n)).1 i _ _ (hw n)
    have hr : ∀ n, r (ι n) i (trunc deadD d (x.1 n)) = r (ι n) i (x.1 n) := fun n =>
      (H.1 (ι n)).2 i _ _ (hw n)
    simp only [X, hb, hr, trunc_apply _ hi]
    exact hx i

/-- Finite families from one source. -/
theorem finiteRoute (h : S07.L5_1) (hp : ∀ b, IsProbabilityMeasure (peelingSequenceLaw b))
    (h2 : ∀ P b z, ConvergingStarts P b z → LocalCoupling P b z) (hSF : SameField) :
    FiniteRouteCoupling := by
  intro k P b z hc r q hq
  obtain ⟨ι, hι, μ, hμ, m1, m2, m3⟩ := tree_good h hp h2 k (k + 1) P b z r q (treeConv_of hc hq)
    (reqCount_lt q)
  exact ⟨ι, hι, μ, hμ, m1, m2.trans (hSF k z ⟨hc.2.2.1, hc.2.2.2.1⟩ q hq.1), m3⟩

end CriticalFK.P166
