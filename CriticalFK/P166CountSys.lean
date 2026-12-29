import CriticalFK.P166Fresh
import CriticalFK.P166Consistent
import CriticalFK.P166Projective
import MoT.S06P6A

/-! **Countably many targets of one source.** The finite couplings are extended to all targets
on both sides; only the approximate couplings of the finitely many tests are needed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Classical
namespace CriticalFK.P166
open S08 F14 P165

/-- Extend a coupling of two images to a coupling, when the cost reads the images only. -/
theorem extend_coupling {X Y X' Y' : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] [MeasurableSpace X'] [StandardBorelSpace X']
    [MeasurableSpace Y'] [StandardBorelSpace Y'] {α : Measure X} {β : Measure Y}
    [IsProbabilityMeasure α] [IsProbabilityMeasure β] {f : X → X'} {g : Y → Y'} (hf : Measurable f)
    (hg : Measurable g) {σ : Measure (X' × Y')} (h1 : σ.map Prod.fst = α.map f)
    (h2 : σ.map Prod.snd = β.map g) {F : X' × Y' → ℝ≥0∞} (hF : Measurable F) :
    ∃ σ' : Measure (X × Y), σ'.map Prod.fst = α ∧ σ'.map Prod.snd = β ∧
      ∫⁻ x, F (f x.1, g x.2) ∂σ' = ∫⁻ x, F x ∂σ := by
  have hσ : IsProbabilityMeasure σ := by
    refine ⟨?_⟩
    rw [← preimage_univ (f := Prod.fst), ← Measure.map_apply measurable_fst .univ, h1,
      Measure.map_apply hf .univ, preimage_univ, measure_univ]
  have hne : Nonempty (X' × Y') := σ.nonempty_of_neZero
  obtain ⟨x0, y0⟩ := hne
  let D : X' × Y' → (X' × Y') × (X' × Y') := fun x => ((x.1, y0), (x0, x.2))
  have hD : Measurable D := (measurable_fst.prodMk measurable_const).prodMk
    (measurable_const.prodMk measurable_snd)
  let g1 : X → X' × Y' := fun x => (f x, y0)
  let g2 : Y → X' × Y' := fun y => (x0, g y)
  have hg1 : Measurable g1 := hf.prodMk measurable_const
  have hg2 : Measurable g2 := measurable_const.prodMk hg
  have i1 : Measurable fun x : X' => (x, y0) := measurable_id.prodMk measurable_const
  have i2 : Measurable fun y : Y' => (x0, y) := measurable_const.prodMk measurable_id
  have hl : IsProbabilityMeasure (σ.map D) := inferInstance
  have e1 : (σ.map D).map Prod.fst = α.map g1 := by
    rw [Measure.map_map measurable_fst hD]
    change σ.map ((fun x : X' => (x, y0)) ∘ Prod.fst) = α.map ((fun x : X' => (x, y0)) ∘ f)
    rw [← Measure.map_map i1 measurable_fst, h1, Measure.map_map i1 hf]
  have e2 : (σ.map D).map Prod.snd = β.map g2 := by
    rw [Measure.map_map measurable_snd hD]
    change σ.map ((fun y : Y' => (x0, y)) ∘ Prod.snd) = β.map ((fun y : Y' => (x0, y)) ∘ g)
    rw [← Measure.map_map i2 measurable_snd, h2, Measure.map_map i2 hg]
  obtain ⟨σ', -, m1, m2, m3⟩ := MoT.S06P6.exists_glue hg1 hg2 e1 e2
  refine ⟨σ', m1, m2, ?_⟩
  let G : (X' × Y') × (X' × Y') → ℝ≥0∞ := fun p => F (p.1.1, p.2.2)
  have hG : Measurable G := hF.comp (measurable_fst.fst.prodMk measurable_snd.snd)
  have a1 : ∫⁻ p, G p ∂σ'.map (Prod.map g1 g2) = ∫⁻ x, F (f x.1, g x.2) ∂σ' :=
    lintegral_map hG (hg1.prodMap hg2)
  have a2 : ∫⁻ p, G p ∂σ.map D = ∫⁻ x, F x ∂σ := lintegral_map hG hD
  rw [← a1, m3, a2]

/-- Place of the target which is read by a test. -/
def testPlace (τ : ℕ) : ℕ :=
  match Encodable.decode (α := ℕ × Bool × ℕ × ℕ) τ with
  | none => 0
  | some (j, _, _) => j

lemma famCell_congr {τ : ℕ} {v v' : ℕ → S07.CornerPath} (h : v (testPlace τ) = v' (testPlace τ)) :
    famCell τ v = famCell τ v' := by
  unfold famCell; unfold testPlace at h
  rcases hd : Encodable.decode (α := ℕ × Bool × ℕ × ℕ) τ with _ | ⟨j, _ | _, m⟩
  · rfl
  · rw [hd] at h; simp only at h ⊢; rw [h]
  · rw [hd] at h; simp only at h ⊢; rw [h]

lemma famRel_congr {τ : ℕ} {P : ℝ} {b : ℕ → SideLengths} {w w' : ℕ → PeelingSequence} {i : ℕ}
    (h : w (testPlace τ) = w' (testPlace τ)) : famRel τ P b w i ↔ famRel τ P b w' i := by
  unfold famRel; unfold testPlace at h
  rcases hd : Encodable.decode (α := ℕ × Bool × ℕ × ℕ) τ with _ | ⟨j, _ | _, m⟩
  · rfl
  · rw [hd] at h; simp only at h ⊢; rw [h]
  · rw [hd] at h; simp only at h ⊢; rw [h]

/-- Extend a finite family by dead routes. -/
def ext {E : Type} (e : E) (K : ℕ) (x : Fin K → E) : ℕ → E := fun j => if h : j < K then x ⟨j, h⟩ else e

lemma measurable_ext {E : Type} [MeasurableSpace E] (e : E) (K : ℕ) : Measurable (ext e K) := by
  refine Measurable.of_eval fun j => ?_
  by_cases h : j < K
  · simp only [ext, h, dite_true]; exact measurable_pi_apply _
  · simp only [ext, h, dite_false]; exact measurable_const

def head {E : Type} (K : ℕ) (x : ℕ → E) : Fin K → E := fun i => x i

lemma measurable_head {E : Type} [MeasurableSpace E] (K : ℕ) :
    Measurable (head K : (ℕ → E) → _) := Measurable.of_eval fun _ => measurable_pi_apply _

lemma ext_head {E : Type} (e : E) (K : ℕ) (x : ℕ → E) {j : ℕ} (h : j < K) :
    ext e K (head K x) j = x j := by simp [ext, head, h]

/-- Approximate couplings of all targets from couplings of finitely many. -/
theorem countable_approx {P : ℕ → ℝ} (hP : ∀ n, 1 < P n) {start : ℕ → ℕ → SideLengths}
    {A : ℕ → Measure (ℕ → PeelingSequence)} {ρ : Measure (ℕ → S07.CornerPath)}
    [hA : ∀ n, IsProbabilityMeasure (A n)] [IsProbabilityMeasure ρ]
    (H : ∀ K : ℕ, ∃ ι : ℕ → ℕ, StrictMono ι ∧
      ∃ μ : Measure ((ℕ → Fin K → PeelingSequence) × (Fin K → S07.CornerPath)),
      IsProbabilityMeasure μ ∧ (∀ n, μ.map (fun x => x.1 n) = (A (ι n)).map (head K)) ∧
      μ.map Prod.snd = ρ.map (head K) ∧
      ∀ᵐ x ∂μ, ∀ i : Fin K, MarkedPreterminal (P ∘ ι) (fun n => start (ι n) i)
        (fun n => x.1 n i) (x.2 i)) (M : ℕ) (ε : ℝ≥0∞) (hε : ε ≠ 0) :
    ∃ n, ∃ σ : Measure ((ℕ → PeelingSequence) × (ℕ → ℕ)), σ.map Prod.fst = A n ∧
      σ.map Prod.snd = ρ.map (fun v τ => famCell τ v) ∧
      ∫⁻ x, ∑ τ ∈ Finset.range M,
        (if famRel τ (P n) (start n) x.1 (x.2 τ) then 0 else 1 : ℝ≥0∞) ∂σ ≤ ε := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ τ < M, testPlace τ < K :=
    ⟨(Finset.range M).sup testPlace + 1, fun τ hτ => Nat.lt_succ_of_le
      (Finset.le_sup (f := testPlace) (Finset.mem_range.2 hτ))⟩
  obtain ⟨ι, hι, μ, hμ, m1, m2, m3⟩ := H K
  let eD : PeelingSequence := fun _ => none
  have hw : ∀ n, Measurable fun x : (ℕ → Fin K → PeelingSequence) × (Fin K → S07.CornerPath) =>
      ext eD K (x.1 n) := fun n => (measurable_ext eD K).comp ((measurable_pi_apply n).comp measurable_fst)
  have hv : Measurable fun x : (ℕ → Fin K → PeelingSequence) × (Fin K → S07.CornerPath) =>
      ext emptyCorner K x.2 := (measurable_ext _ K).comp measurable_snd
  have hcells : Measurable fun (v : ℕ → S07.CornerPath) (τ : ℕ) => famCell τ v :=
    Measurable.of_eval fun τ => measurable_famCell τ
  -- the cost
  let C : ℕ → (ℕ → PeelingSequence) × (ℕ → ℕ) → ℝ≥0∞ := fun n x => ∑ τ ∈ Finset.range M,
    (if famRel τ (P n) (start n) x.1 (x.2 τ) then 0 else 1 : ℝ≥0∞)
  have hC : ∀ n, Measurable (C n) := fun n => Finset.measurable_fun_sum _ fun τ _ => by
    have hs : MeasurableSet {x : (ℕ → PeelingSequence) × (ℕ → ℕ) |
        famRel τ (P n) (start n) x.1 (x.2 τ)} := by
      have : {x : (ℕ → PeelingSequence) × (ℕ → ℕ) | famRel τ (P n) (start n) x.1 (x.2 τ)} =
          ⋃ i : ℕ, {x | x.2 τ = i} ∩ {x | famRel τ (P n) (start n) x.1 i} := by
        ext x; simp
      have hτ : Measurable fun x : (ℕ → PeelingSequence) × (ℕ → ℕ) => x.2 τ :=
        (measurable_pi_apply τ).comp measurable_snd
      rw [this]
      exact .iUnion fun i => MeasurableSet.inter (hτ (measurableSet_singleton i))
        ((measurableSet_famRel τ (P n) (start n) i).preimage measurable_fst)
    exact Measurable.ite hs measurable_const measurable_const
  let X : ℕ → (ℕ → Fin K → PeelingSequence) × (Fin K → S07.CornerPath) →
    (ℕ → PeelingSequence) × (ℕ → ℕ) := fun n x =>
      (ext eD K (x.1 n), fun τ => famCell τ (ext emptyCorner K x.2))
  have hX : ∀ n, Measurable (X n) := fun n => (hw n).prodMk (hcells.comp hv)
  have hlim : Tendsto (fun n => ∫⁻ x, C (ι n) (X n x) ∂μ) atTop (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun _ => (M : ℝ≥0∞))
      (fun n => (hC (ι n)).comp (hX n)) (fun n => .of_forall fun x => ?_) (by simp) ?_
    · calc C (ι n) (X n x) ≤ ∑ τ ∈ Finset.range M, 1 := Finset.sum_le_sum fun τ _ => by
            split_ifs <;> simp
        _ = M := by simp
    · filter_upwards [m3] with x hx
      have hall : ∀ j, MarkedPreterminal (P ∘ ι) (fun n => start (ι n) j)
          (fun n => ext eD K (x.1 n) j) (ext emptyCorner K x.2 j) := fun j => by
        by_cases hj : j < K
        · simp only [ext, hj, dite_true]; exact hx ⟨j, hj⟩
        · simp only [ext, hj, dite_false]; exact empty_marked _ _ _
      have hrel := (famRel_iff (P := P ∘ ι) (fun n => hP _) (b := fun n => start (ι n))
        (w := fun n => ext eD K (x.1 n)) (v := ext emptyCorner K x.2)).2 hall
      have : ∀ᶠ n in atTop, ∀ τ ∈ Finset.range M, famRel τ ((P ∘ ι) n) (start (ι n))
          (ext eD K (x.1 n)) (famCell τ (ext emptyCorner K x.2)) :=
        (Filter.eventually_all_finset _).2 fun τ _ => hrel τ
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [this] with n hn
      refine (Finset.sum_eq_zero fun τ hτ => ?_).symm
      exact ite_eq_left (hn τ hτ)
  rw [lintegral_zero] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const (pos_iff_ne_zero.2 hε)).exists
  -- extension to all targets
  have hc0 : Measurable (trunc (0 : ℕ) M) := measurable_trunc 0 M
  have hY : Measurable fun x => ((X n x).1, trunc (0 : ℕ) M (X n x).2) :=
    (hX n).fst.prodMk (hc0.comp (hX n).snd)
  have hf : Measurable fun w : ℕ → PeelingSequence => ext eD K (head K w) :=
    (measurable_ext eD K).comp (measurable_head K)
  have hve : Measurable fun v : ℕ → S07.CornerPath => ext emptyCorner K (head K v) :=
    (measurable_ext _ K).comp (measurable_head K)
  have hxn : Measurable fun x : (ℕ → Fin K → PeelingSequence) × (Fin K → S07.CornerPath) => x.1 n :=
    (measurable_pi_apply n).comp measurable_fst
  have q1 : (μ.map fun x => ((X n x).1, trunc (0 : ℕ) M (X n x).2)).map Prod.fst =
      (A (ι n)).map fun w => ext eD K (head K w) := by
    rw [Measure.map_map measurable_fst hY]
    change μ.map (ext eD K ∘ fun x => x.1 n) = (A (ι n)).map (ext eD K ∘ head K)
    rw [← Measure.map_map (measurable_ext eD K) hxn, m1 n,
      Measure.map_map (measurable_ext eD K) (measurable_head K)]
  have hT : ∀ v : ℕ → S07.CornerPath, trunc (0 : ℕ) M (fun τ => famCell τ (ext emptyCorner K (head K v))) =
      trunc (0 : ℕ) M fun τ => famCell τ v := fun v => by
    funext τ
    by_cases hτ : τ < M
    · rw [trunc_apply _ hτ, trunc_apply _ hτ]
      exact famCell_congr (ext_head _ K v (hK τ hτ))
    · simp [trunc, hτ]
  let T : (Fin K → S07.CornerPath) → ℕ → ℕ := fun v =>
    trunc (0 : ℕ) M fun τ => famCell τ (ext emptyCorner K v)
  have hTm : Measurable T := hc0.comp (hcells.comp (measurable_ext _ K))
  have q2 : (μ.map fun x => ((X n x).1, trunc (0 : ℕ) M (X n x).2)).map Prod.snd =
      (ρ.map fun v τ => famCell τ v).map (trunc (0 : ℕ) M) := by
    rw [Measure.map_map measurable_snd hY]
    change μ.map (T ∘ Prod.snd) = _
    rw [← Measure.map_map hTm measurable_snd, m2, Measure.map_map hTm (measurable_head K),
      Measure.map_map hc0 hcells]
    congr 1
    funext v
    exact hT v
  obtain ⟨σ, s1, s2, s3⟩ := extend_coupling hf hc0 q1 q2 (hC (ι n))
  refine ⟨ι n, σ, s1, s2, ?_⟩
  have e1 : ∀ x : (ℕ → PeelingSequence) × (ℕ → ℕ), C (ι n) (ext eD K (head K x.1), trunc 0 M x.2) =
      C (ι n) x := fun x => Finset.sum_congr rfl fun τ hτ => by
    have hτ := Finset.mem_range.1 hτ
    simp only [trunc_apply _ hτ]
    rw [famRel_congr (ext_head eD K x.1 (hK τ hτ))]
  have e2 : ∀ x, C (ι n) ((X n x).1, trunc 0 M (X n x).2) = C (ι n) (X n x) := fun x =>
    Finset.sum_congr rfl fun τ hτ => by simp only [trunc_apply _ (Finset.mem_range.1 hτ)]
  simp only [e1] at s3
  change ∫⁻ x, C (ι n) x ∂σ ≤ ε
  rw [s3, lintegral_map (hC (ι n)) hY]
  simp only [e2]
  exact hn.le

end CriticalFK.P166
