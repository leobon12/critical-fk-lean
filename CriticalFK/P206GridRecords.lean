import CriticalFK.P206GridProjection
import CriticalFK.P206RealCollar

/-! The completed sigma algebras of buffered grid remainders decrease.
All decoder choices range over a countable family of deterministic grids. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
namespace CriticalFK.P206
open S10 Lib LQGMetric InteractingSLE.GFF N25_1Fin

def GridCompatible (n m : ℕ) (D E : Fam) : Prop :=
  ZBAdmissible (offc ⊤ n D.1) ∧ ZBAdmissible (offc ⊤ m E.1) ∧
  (points (outsideOpens (offc ⊤ m E.1) ⊤)).Nonempty ∧
  outsideOpens (offc ⊤ m E.1) ⊤ ≤ outsideOpens (offc ⊤ n D.1) ⊤ ∧
  ∃ ε : ℝ, 0 < ε ∧ Metric.thickening ε (points (offc ⊤ m E.1))ᶜ ⊆
    points (outsideOpens (offc ⊤ n D.1) ⊤)

theorem pairGrid_compatible {r : PairRecord} {s : Side} (hr : ValidPair r s)
    {n m : ℕ} (hnm : n + 2 ≤ m) :
    GridCompatible n m (pairGridIndex s n r) (pairGridIndex s m r) := by
  unfold GridCompatible
  rw [pairGridIndex_domain, pairGridIndex_domain, ← gridCollar_outside,
    ← gridCollar_outside]
  exact ⟨pair_gridInterior_admissible hr n, pair_gridInterior_admissible hr m,
    gridCollar_nonempty (admissible_compl_nonempty (P207.pairDomain_admissible hr)) m,
    gridCollar_antitone _ ((Nat.le_add_right n 2).trans hnm), gridInterior_buffer _ hnm⟩

theorem fixed_grid_remainder_decoder (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B)
    {n m : ℕ} {D E : Fam} (h : GridCompatible n m D E) :
    ∃ f : PlaneField → PlaneField, Measurable f ∧
      ∀ᵐ x ∂doubleLaw p q B,
        f (x.lift - gridMap n D x.1.rep) = x.lift - gridMap m E x.1.rep := by
  obtain ⟨P, hP⟩ := gridMap_projection n D h.1
  obtain ⟨Q, hQ⟩ := gridMap_projection m E h.2.1
  rw [hP, hQ]
  obtain ⟨ε, hε, he⟩ := h.2.2.2.2
  apply real_remainder_decoder hB hL p q B hball h.2.1 P Q hε he
    h.2.2.1 h.2.2.2.1 _ le_rfl
  exact Set.disjoint_left.mpr fun z hz hc => hz.2 hc

def pairGridRecord (s : Side) (n : ℕ) (x : DoubleSample) : PairRecord × PlaneField :=
  (initialRecord x, x.lift - pairGridNoise s n (initialRecord x) x.1.rep)

theorem pairGridRecord_aemeasurable (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B) (s : Side) (n : ℕ) :
    AEMeasurable (pairGridRecord s n) (doubleLaw p q B) := by
  have hR : AEMeasurable initialRecord (doubleLaw p q B) :=
    P205.measurable_outer.aemeasurable.prodMk
      (P205.measurable_observed.aemeasurable.prodMk (P205.double_level hB hL p q hball))
  have hsub : Measurable (fun y : PlaneField × PlaneField => y.1 - y.2) :=
    measurable_distOn_iff.mpr fun φ =>
      ((measurable_distOn_apply φ).comp measurable_fst).sub
        ((measurable_distOn_apply φ).comp measurable_snd)
  have hM : AEMeasurable
      (fun x : DoubleSample => x.lift - pairGridNoise s n (initialRecord x) x.1.rep)
      (doubleLaw p q B) := Measurable.comp_aemeasurable
    (g := fun y : PlaneField × PlaneField => y.1 - y.2)
    (f := fun x : DoubleSample => (x.lift, pairGridNoise s n (initialRecord x) x.1.rep))
    hsub ((P205.outer_lift hB hL p q hball).prodMk
      (pairGridNoise_aemeasurable hB hL p q B hball s n))
  exact hR.prodMk hM

theorem pairGridRecord_decoder (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B) (s : Side)
    {n m : ℕ} (hnm : n + 2 ≤ m) :
    ∃ f : PairRecord × PlaneField → PairRecord × PlaneField, Measurable f ∧
      ∀ᵐ x ∂doubleLaw p q B, ValidPair (initialRecord x) s →
        f (pairGridRecord s n x) = pairGridRecord s m x := by
  classical
  have hex : ∀ i : Fam × Fam, ∃ f : PlaneField → PlaneField, Measurable f ∧
      (GridCompatible n m i.1 i.2 → ∀ᵐ x ∂doubleLaw p q B,
        f (x.lift - gridMap n i.1 x.1.rep) = x.lift - gridMap m i.2 x.1.rep) := by
    intro i
    by_cases h : GridCompatible n m i.1 i.2
    · obtain ⟨f, hf, he⟩ := fixed_grid_remainder_decoder hB hL p q B hball h
      exact ⟨f, hf, fun _ => he⟩
    · exact ⟨fun _ => 0, measurable_const, fun hi => (h hi).elim⟩
  choose f hf he using hex
  let index : PairRecord → Fam × Fam := fun r => (pairGridIndex s n r, pairGridIndex s m r)
  have hi : ∀ i, MeasurableSet {r | index r = i} := by
    intro i
    change MeasurableSet {r | (pairGridIndex s n r, pairGridIndex s m r) = i}
    simp only [Prod.ext_iff, setOf_and]
    exact (pair_grid_selection_measurable s n i.1).inter
      (pair_grid_selection_measurable s m i.2)
  let F : PairRecord × PlaneField → PairRecord × PlaneField := fun y =>
    (y.1, f (index y.1) y.2)
  have hF : Measurable F := measurable_fst.prodMk (measurable_countable_selection
    (fun i => measurable_fst (hi i)) (fun i => (hf i).comp measurable_snd))
  have he' : ∀ i, ∀ᵐ x ∂doubleLaw p q B, GridCompatible n m i.1 i.2 →
      f i (x.lift - gridMap n i.1 x.1.rep) = x.lift - gridMap m i.2 x.1.rep := by
    intro i
    by_cases hi : GridCompatible n m i.1 i.2
    · exact (he i hi).mono fun _ hx _ => hx
    · exact ae_of_all _ fun _ h => (hi h).elim
  refine ⟨F, hF, ?_⟩
  filter_upwards [ae_all_iff.mpr he'] with x hx hr
  exact Prod.ext rfl (hx (index (initialRecord x)) (pairGrid_compatible hr hnm))

theorem pairGridRecord_readSigma_le (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B) (s : Side)
    {μ : Measure DoubleSample} (hμ : μ ≪ doubleLaw p q B)
    (hv : ∀ᵐ x ∂μ, ValidPair (initialRecord x) s)
    {n m : ℕ} (hnm : n + 2 ≤ m) :
    readSigma μ (pairGridRecord s m) ≤ readSigma μ (pairGridRecord s n) := by
  obtain ⟨f, hf, he⟩ := pairGridRecord_decoder hB hL p q B hball s hnm
  apply N30_2Ker.readSigma_mono hf
  filter_upwards [hμ.ae_le he, hv] with x hx hvx
  exact hx hvx

theorem pairGridRecord_readSigma_antitone (hB : S10.U6_1b) (hL : S10.L6_2_initial)
    (p q : Bool) (B : Window) (hball : CoordinateBall B) (s : Side)
    {μ : Measure DoubleSample} (hμ : μ ≪ doubleLaw p q B)
    (hv : ∀ᵐ x ∂μ, ValidPair (initialRecord x) s) :
    Antitone (fun n => readSigma μ (pairGridRecord s (2 * n))) := by
  apply antitone_nat_of_succ_le
  intro n
  exact pairGridRecord_readSigma_le hB hL p q B hball s hμ hv (by omega)

end CriticalFK.P206
