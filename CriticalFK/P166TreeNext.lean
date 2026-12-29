import CriticalFK.P166TreeStep
import CriticalFK.P166GlueMarks

/-! **The coupling theorem for finite target trees**, by induction on the number of generations. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S08 F14 P165

variable {k : ℕ}

lemma dataD_past (o : Fin k) (b : SideLengths) (r : Fin k → DiscreteRequest) :
    PastDependent (dataD o b r) := by
  intro i x y h
  cases i with
  | zero => rfl
  | succ j => simp only [dataD, h 0 (Nat.succ_pos j)]

lemma dataR_past (o : Fin k) (z : ℝ × ℝ) (q : Fin k → RealRequest) :
    PastDependent (dataR o z q) := by
  intro i x y h
  cases i with
  | zero => rfl
  | succ j => simp only [dataR, h 0 (Nat.succ_pos j)]

lemma data_past (o : Fin k) (P : ℕ → ℝ) (b : ℕ → SideLengths) (r : ℕ → Fin k → DiscreteRequest)
    (z : ℝ × ℝ) (q : Fin k → RealRequest) :
    Past P (fun n => dataD o (b n) (r n)) (dataR o z q) := by
  refine ⟨fun n => dataD_past o _ _, dataR_past o z q, fun n i => ?_, fun i => ?_⟩
  · cases i with
    | zero => exact measurable_const
    | succ j => exact (measurable_childD _ _ j).comp ((measurable_pi_apply o).comp (measurable_pi_apply 0))
  · cases i with
    | zero => exact measurable_const
    | succ j => exact (measurable_childR _ j).comp ((measurable_pi_apply o).comp (measurable_pi_apply 0))

/-- Convergence of the data of a child. -/
lemma childData_conv {P : ℕ → ℝ} {b : ℕ → SideLengths} {z : ℝ × ℝ} {r : ℕ → Fin k → DiscreteRequest}
    {q : Fin k → RealRequest} {w : ℕ → PeelingSequence} {v : S07.CornerPath} {fuel : ℕ}
    (hc : TreeConv P b z r q) (hk : reqCount q < fuel + 1) (hm : MarkedPreterminal P b w v)
    (hv : GoodParent q v) (j : ℕ) :
    TreeData fuel P (fun n => childD (b n) (r n) j (w n)) (childR q j v) := by
  refine ⟨hc.starts.1, ?_⟩
  by_cases hj : j < k
  · by_cases hl : realLeader v q ⟨j, hj⟩ = ⟨j, hj⟩ ∧ (realForkKey v (q ⟨j, hj⟩)).isSome
    · have hR : childR q j v =
          (2, childRealStart v (q ⟨j, hj⟩), childRealRequests v q ⟨j, hj⟩) := by
        unfold childR; simp only [hj, dite_true]; rw [ite_eq_left hl]
      have hD : ∀ᶠ n in atTop, childD (b n) (r n) j (w n) =
          (2, childDiscreteStart (b n) (w n) (r n ⟨j, hj⟩),
            childDiscreteRequests (b n) (w n) (r n) ⟨j, hj⟩) := by
        filter_upwards [keys hc hm hv hl.2, leaders hc hm hv hl.2] with n h1 h2
        unfold childD; simp only [hj, dite_true]; rw [ite_eq_left ⟨h2.trans hl.1, h1.1⟩]
      rw [hR]
      refine Or.inr (Or.inr ⟨rfl, hD.mono fun n h => by simp only [h], ?_, ?_⟩)
      · exact TreeConv.congr (hD.mono fun n h => by simp only [h, and_self])
          (child_conv hc hm hv hl.2)
      · have := child_card (v := v) (q := q) (l := ⟨j, hj⟩) (isSome_ne hl.2)
        unfold reqCount at hk ⊢
        exact lt_of_lt_of_le this (Nat.lt_succ_iff.1 hk)
    · left; unfold childR; simp only [hj, dite_true]; rw [ite_eq_right hl]; rfl
  · left; unfold childR; simp only [hj, dite_false]; rfl

theorem tree_zero (h : S07.L5_1) (hp : ∀ b, IsProbabilityMeasure (peelingSequenceLaw b)) (fuel : ℕ) :
    TreeGood 0 fuel := by
  intro P b z r q hc _
  have h1 := disc_prob (k := 0) hp fuel
  have h2 := real_prob h fuel (z := z) ⟨hc.starts.2.2.1, hc.starts.2.2.2.1⟩ hc.valid
  have hu : ∀ {E : Type} [MeasurableSpace E] (μ ν : Measure (Fin 0 → E)) [IsProbabilityMeasure μ]
      [IsProbabilityMeasure ν], μ = ν := fun μ ν _ _ => by
    ext s _
    rcases Subsingleton.eq_empty_or_singleton (Set.subsingleton_of_subsingleton (s := s)) with rfl | ⟨a, rfl⟩
    · simp
    · have : ({a} : Set (Fin 0 → _)) = univ := Set.eq_univ_of_forall fun x => Subsingleton.elim _ _
      rw [this, measure_univ, measure_univ]
  refine ⟨id, strictMono_id, Measure.dirac (fun _ => deadD, deadR), inferInstance, fun n => ?_, ?_,
    .of_forall fun x i => i.elim0⟩
  · have hn : Measurable fun x : (ℕ → Fin 0 → PeelingSequence) × (Fin 0 → S07.CornerPath) => x.1 n :=
      (measurable_pi_apply n).comp measurable_fst
    have := h1 (b (id n)) (r (id n))
    exact hu _ _
  · exact hu _ _

/-- **One more generation.** -/
theorem tree_next (h : S07.L5_1) (hp : ∀ b, IsProbabilityMeasure (peelingSequenceLaw b))
    (h2 : ∀ P b z, ConvergingStarts P b z → LocalCoupling P b z) {fuel : ℕ} (o : Fin k)
    (H : TreeGood k fuel) : TreeGood k (fuel + 1) := by
  intro P b z r q hc hk
  have hz : z ∈ F04.positiveQuadrant := ⟨hc.starts.2.2.1, hc.starts.2.2.2.1⟩
  have hP := hc.starts.1
  have h0 := countable_starts
  have h0' := countable_occurrence
  let S := treeSys h hp k fuel
  have hroot : ∀ (ι : ℕ → ℕ) (w : ℕ → ℕ → Fin k → PeelingSequence) (v : Fin k → S07.CornerPath),
      S.Marked (P ∘ ι) (fun n => dataD o (b (ι n)) (r (ι n)) 0 (w n)) (fun n => w n 0) v →
      MarkedPreterminal (P ∘ ι) (b ∘ ι) (fun n => w n 0 o) (v o) := fun ι w v hm => by
    have := (treeSys_marked h hp fuel fun n => hP _).1 hm o
    exact marked_congr (.of_forall fun n => by simp [treeStart, dataD]) (.of_forall fun _ => rfl) this
  have hconv : StepsConverge S deadR ⊤ P (fun n => dataD o (b n) (r n)) (dataR o z q) := by
    intro i _
    cases i with
    | zero =>
      refine .of_forall fun v ι hι w _ => ?_
      exact ⟨fun n => hP _, Or.inr (Or.inl ⟨rfl, .of_forall fun _ => rfl, ConvStarts_sub hι hc.starts⟩)⟩
    | succ j =>
      have hg := good_ae h hz hc.valid
      rw [← law_first h o fuel hz q j] at hg
      have hm0 : Measurable fun x : ℕ → Fin k → S07.CornerPath => x 0 o :=
        (measurable_pi_apply o).comp (measurable_pi_apply 0)
      filter_upwards [ae_of_ae_map hm0.aemeasurable hg] with v hv ι hι w hm
      exact childData_conv (hc.sub hι) hk (hroot ι w _ (hm 0 (Nat.succ_pos j))) hv j
  obtain ⟨ι, hι, μ, hμ, m1, m2, m3⟩ := coupling S (treeSys_approx h hp h2 H) deadD deadR
    (data_past o P b r z q) hconv
  let X : (ℕ → ℕ → Fin k → PeelingSequence) × (ℕ → Fin k → S07.CornerPath) →
      (ℕ → Fin k → PeelingSequence) × (Fin k → S07.CornerPath) :=
    fun x => (fun n => glueD o (b (ι n)) (r (ι n)) (x.1 n), glueR o q x.2)
  have hX : Measurable X := (Measurable.of_eval fun n => (measurable_glueD o _ _).comp
    ((measurable_pi_apply n).comp measurable_fst)).prodMk ((measurable_glueR o q).comp measurable_snd)
  have hreal : μ.map (fun x => glueR o q x.2) = realTargetTreeLaw (fuel + 1) z q := by
    rw [← law_glueR h o fuel hz hc.valid]
    have := m2 (k + 1)
    have ht : Measurable fun x : (ℕ → ℕ → Fin k → PeelingSequence) × (ℕ → Fin k → S07.CornerPath) =>
      trunc deadR (k + 1) x.2 := (measurable_trunc deadR (k + 1)).comp measurable_snd
    change _ = (sequentialLaw deadR (fun i v => S.κ' (dataR o z q i v)) (k + 1)).map _
    rw [← this, Measure.map_map (measurable_glueR o q) ht]
    congr 1
    funext x
    exact (glueR_trunc o q x.2).symm
  refine ⟨ι, hι, μ.map X, inferInstance, fun n => ?_, ?_, ?_⟩
  · have hn : Measurable fun x : (ℕ → Fin k → PeelingSequence) × (Fin k → S07.CornerPath) => x.1 n :=
      (measurable_pi_apply n).comp measurable_fst
    have ht : Measurable fun x : (ℕ → ℕ → Fin k → PeelingSequence) × (ℕ → Fin k → S07.CornerPath) =>
      trunc deadD (k + 1) (x.1 n) :=
      (measurable_trunc deadD (k + 1)).comp ((measurable_pi_apply n).comp measurable_fst)
    rw [Measure.map_map hn hX, ← law_glueD hp o fuel]
    change _ = (sequentialLaw deadD (fun i w => S.κ (dataD o (b (ι n)) (r (ι n)) i w)) (k + 1)).map _
    rw [← m1 n (k + 1), Measure.map_map (measurable_glueD o _ _) ht]
    congr 1
    funext x
    exact (glueD_trunc o _ _ (x.1 n)).symm
  · rw [Measure.map_map measurable_snd hX]; exact hreal
  · have hset : MeasurableSet {x : (ℕ → Fin k → PeelingSequence) × (Fin k → S07.CornerPath) |
        FamilyMarked (P ∘ ι) (b ∘ ι) (r ∘ ι) x.1 x.2} := by
      have := Sys.measurableSet_marked S (P ∘ ι) (fun n => (2, b (ι n), r (ι n)))
      have e : ∀ x : (ℕ → Fin k → PeelingSequence) × (Fin k → S07.CornerPath),
          FamilyMarked (P ∘ ι) (b ∘ ι) (r ∘ ι) x.1 x.2 ↔
            S.Marked (P ∘ ι) (fun n => (2, b (ι n), r (ι n))) x.1 x.2 := fun x => by
        refine Iff.trans ?_ (treeSys_marked h hp fuel fun n => hP _).symm
        refine forall_congr' fun j => ?_
        simp [treeStart]
        exact Iff.rfl
      simp only [e]; exact this
    refine (ae_map_iff hX.aemeasurable hset).2 ?_
    have hg := good_ae h hz hc.valid
    rw [← law_first h o fuel hz q 0] at hg
    have hm0 : Measurable fun x : ℕ → Fin k → S07.CornerPath => x 0 o :=
      (measurable_pi_apply o).comp (measurable_pi_apply 0)
    have hg := ae_of_ae_map hm0.aemeasurable hg
    change ∀ᵐ x ∂sequentialLaw deadR (fun i v => S.κ' (dataR o z q i v)) 1, _ at hg
    rw [← m2 1] at hg
    have ht : Measurable fun x : (ℕ → ℕ → Fin k → PeelingSequence) × (ℕ → Fin k → S07.CornerPath) =>
      trunc deadR 1 x.2 := (measurable_trunc deadR 1).comp measurable_snd
    filter_upwards [ae_of_ae_map ht.aemeasurable hg, m3] with x hv hm
    rw [trunc_apply _ Nat.one_pos] at hv
    have hr := hroot ι x.1 _ (hm 0 (by simp))
    have hcι := hc.sub hι
    refine glue_marked hcι hr hv (W := fun n l => x.1 n (l + 1)) (C := fun l => x.2 (l + 1))
      fun l hl1 hl2 i => ?_
    have h3 := (treeSys_marked h hp fuel fun n => hP _).1 (hm (l + 1) (by simp)) i
    refine marked_congr ?_ (.of_forall fun _ => rfl) h3
    filter_upwards [keys hcι hr hv hl2, leaders hcι hr hv hl2] with n g1 g2
    have : childD (b (ι n)) (r (ι n)) l (x.1 n 0 o) =
        (2, childDiscreteStart (b (ι n)) (x.1 n 0 o) (r (ι n) l),
          childDiscreteRequests (b (ι n)) (x.1 n 0 o) (r (ι n)) l) := by
      unfold childD; simp only [l.2, dite_true, Fin.eta]; exact ite_eq_left ⟨g2.trans hl1, g1.1⟩
    simp only [treeStart, dataD, this]
    simp

/-- **Finite target trees converge.** -/
theorem tree_good (h : S07.L5_1) (hp : ∀ b, IsProbabilityMeasure (peelingSequenceLaw b))
    (h2 : ∀ P b z, ConvergingStarts P b z → LocalCoupling P b z) (k fuel : ℕ) : TreeGood k fuel := by
  cases k with
  | zero => exact tree_zero h hp fuel
  | succ k =>
    induction fuel with
    | zero => intro P b z r q _ hk; exact absurd hk (Nat.not_lt_zero _)
    | succ fuel ih => exact tree_next h hp h2 0 ih

end CriticalFK.P166
