import CriticalFK.P567Local
import CriticalFK.P570Basic

/-! P567: the private success test of a shell, its conditional probability, and its local law Ψ. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P567
open I01

variable {Ω : Type} [MeasurableSpace Ω]

/-- Success of the shell c: the fields in the ring are regular and some compartment j has a successful proposal at a
height of the finite list. -/
def shellTest (Reg : Set (S15.LocalPair shellWindow)) (M : ℕ) (H : Finset ℚ)
    (E : S15.GridCode → Fin M → Set (OrdinaryFieldSample Ω)) (c : S15.GridCode) : Set (ShellTest Ω) :=
  {v | Safe c ∧ zoom c v.1 ∈ Reg ∧ ∃ j : Fin M, ∃ b ∈ H, v.2 (j, b) ∈ E c j}

theorem shellTest_measurable {Reg : Set (S15.LocalPair shellWindow)} (hR : MeasurableSet Reg) {M : ℕ} {H : Finset ℚ}
    {E : S15.GridCode → Fin M → Set (OrdinaryFieldSample Ω)} (hE : ∀ c j, MeasurableSet (E c j)) (c : S15.GridCode) :
    MeasurableSet (shellTest Reg M H E c) := by
  have h1 : MeasurableSet {v : ShellTest Ω | zoom c v.1 ∈ Reg} := (P1450.zoom_measurable c).comp measurable_fst hR
  have h2 : MeasurableSet {v : ShellTest Ω | ∃ j : Fin M, ∃ b ∈ H, v.2 (j, b) ∈ E c j} := by
    have : {v : ShellTest Ω | ∃ j : Fin M, ∃ b ∈ H, v.2 (j, b) ∈ E c j} =
        ⋃ j : Fin M, ⋃ b ∈ H, {v : ShellTest Ω | v.2 (j, b) ∈ E c j} := by ext v; simp
    rw [this]
    exact MeasurableSet.iUnion fun j => Finset.measurableSet_biUnion _ fun b _ =>
      ((measurable_pi_apply _).comp measurable_snd) (hE c j)
  exact (MeasurableSet.const _).inter (h1.inter h2)

/-- Independent draws: the probability that no compartment succeeds is a finite product. -/
theorem no_success {A : Type*} [MeasurableSpace A] (ν : ℕ × ℚ → Measure A) [∀ k, IsProbabilityMeasure (ν k)] (M : ℕ)
    (H : Finset ℚ) {E : Fin M → Set A} (hE : ∀ j, MeasurableSet (E j)) :
    Measure.infinitePi ν {f | ¬ ∃ j : Fin M, ∃ b ∈ H, f (j, b) ∈ E j} = ∏ j : Fin M, ∏ b ∈ H, (1 - ν (j, b) (E j)) := by
  let S : Finset (ℕ × ℚ) := ((Finset.univ : Finset (Fin M)).map Fin.valEmbedding) ×ˢ H
  let t : ℕ × ℚ → Set A := fun k => if h : k.1 < M then (E ⟨k.1, h⟩)ᶜ else univ
  have ht : ∀ k ∈ S, MeasurableSet (t k) := fun k _ => by
    by_cases h : k.1 < M
    · simp only [t, h, dite_true]; exact (hE _).compl
    · simp only [t, h, dite_false]; exact MeasurableSet.univ
  have e : {f : ℕ × ℚ → A | ¬ ∃ j : Fin M, ∃ b ∈ H, f (j, b) ∈ E j} = Set.pi S t := by
    ext f
    simp only [mem_ofPred_eq, not_exists, not_and, Set.mem_pi]
    constructor
    · rintro h ⟨n, b⟩ hk
      obtain ⟨h1, h2⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hk)
      obtain ⟨j, -, hj⟩ := Finset.mem_map.1 h1
      have hn : n < M := by rw [← show (j : ℕ) = n from hj]; exact j.2
      simp only [t, hn, dite_true]
      exact h ⟨n, hn⟩ b h2
    · intro h j b hb
      have := h (j, b) (Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_map.2 ⟨j, Finset.mem_univ _, rfl⟩, hb⟩))
      simpa only [t, j.2, dite_true, Fin.eta, mem_compl_iff] using this
  rw [e, Measure.infinitePi_pi _ ht, Finset.prod_product, Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun b _ => ?_
  have : t ((j:ℕ), b) = (E j)ᶜ := by simp only [t, j.2, dite_true]
  change ν ((j:ℕ), b) (t ((j:ℕ), b)) = _
  rw [this, prob_compl_eq_one_sub (hE j)]

/-- The local law of success: χ i is the law of a compartment at the raised label. -/
def localLaw (Reg : Set (S15.LocalPair shellWindow)) {M : ℕ} (z : Fin M → ℂ) (s : ℝ) (m : ℕ) (H : Finset ℚ)
    (χ : ℤ → S15.LocalPair nest → ℝ≥0∞) (i : ℤ) : S15.LocalPair shellWindow → ℝ≥0∞ :=
  Reg.indicator fun v => 1 - ∏ j, ∏ b ∈ H, (1 - χ (i + m) (inner (z j) s (m * Real.log 2 + b) v))

theorem localLaw_measurable {Reg : Set (S15.LocalPair shellWindow)} (hR : MeasurableSet Reg) {M : ℕ} {z : Fin M → ℂ}
    {s : ℝ} (hs : 0 < s) (hz : ∀ j, Metric.closedBall (z j) (8 * s) ⊆ ring) (m : ℕ) (H : Finset ℚ)
    {χ : ℤ → S15.LocalPair nest → ℝ≥0∞} (hχ : ∀ l, Measurable (χ l)) (i : ℤ) :
    Measurable (localLaw Reg z s m H χ i) := by
  refine Measurable.indicator (measurable_const.sub ?_) hR
  exact Finset.measurable_fun_prod _ fun j _ => Finset.measurable_fun_prod _ fun b _ =>
    measurable_const.sub ((hχ _).comp (inner_measurable hs (hz j) _))

/-- A property of the fields which holds almost surely holds for the raised fields. -/
theorem shift_ae {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {p : FieldPair → Prop} (h : ∀ᵐ F ∂fieldLaw x, p F)
    (b : ℝ) : ∀ᵐ F ∂fieldLaw x, p (shift F.1 b, F.2) := by
  have hf := P513.measurable_ordinaryFields x hx.2.2.2.1 hx.2.2.2.2.1
  have hm : Measurable fun F : FieldPair => (shift F.1 b, F.2) :=
    (P02.measurable_shift.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd
  have h1 := P513.OrdinaryHeightQuasiInvariant_of Ω x hx b
  have h2 : (fieldLaw x).map (fun F : FieldPair => (shift F.1 b, F.2)) ≪ fieldLaw x := by
    unfold fieldLaw at *
    rw [Measure.map_map hm hf]; exact h1
  exact ae_of_ae_map hm.aemeasurable (h2.ae_le h)

/-- The conditional success probability is the local law of the zoomed fields. -/
theorem chance_eq {x : OrdinaryData Ω} [StandardBorelSpace Ω] (hx : IsOrdinaryExtraction x) {y : ShellSystem Ω}
    {Reg : Set (S15.LocalPair shellWindow)} {M : ℕ} {z : Fin M → ℂ} {s : ℝ} (hs : 0 < s)
    (hz : ∀ j, Metric.closedBall (z j) (8 * s) ⊆ ring) {m : ℕ} {H : Finset ℚ} {χ : ℤ → S15.LocalPair nest → ℝ≥0∞}
    {E : S15.GridCode → Fin M → Set (OrdinaryFieldSample Ω)} (hE : ∀ c j, MeasurableSet (E c j))
    (hy : ∀ c, y.test c = shellTest Reg M H E c) {c : S15.GridCode} (hc : Safe c)
    (hχ : ∀ j, ∀ᵐ F ∂fieldLaw x, ordinaryGivenFields x F (E c j) =
      χ ((actualShell c).label + m) (S15.zoomPair nest (sub (actualShell c) (z j) s m).center
        (sub (actualShell c) (z j) s m).radius (((actualShell c).label + m : ℤ) * Real.log 2) F.1 F.2)) :
    ∀ᵐ F ∂fieldLaw x, y.chance x c F = localLaw Reg z s m H χ (actualShell c).label (zoom c F) := by
  have hK : IsMarkovKernel (ordinaryGivenFields x) := (P513.OrdinaryGivenFields_of Ω x hx).1
  have h1 : ∀ᵐ F ∂fieldLaw x, ∀ j, ∀ b : ℚ, ordinaryGivenFields x (shift F.1 b, F.2) (E c j) =
      χ ((actualShell c).label + m) (inner (z j) s (m * Real.log 2 + b) (zoom c F)) := by
    refine ae_all_iff.2 fun j => ae_all_iff.2 fun b => ?_
    filter_upwards [shift_ae hx (hχ j) b] with F hF
    rw [hF]
    exact congrArg _ (chance_read hs (hz j) c m b F)
  filter_upwards [h1] with F hF
  unfold ShellSystem.chance localLaw
  rw [hy]
  by_cases hR : zoom c F ∈ Reg
  · rw [indicator_of_mem hR]
    have e : {pool : ShellPool Ω | (F, pool) ∈ shellTest Reg M H E c} =
        {f | ¬ ∃ j : Fin M, ∃ b ∈ H, f (j, b) ∈ E c j}ᶜ := by
      ext f; simp only [shellTest, mem_ofPred_eq, mem_compl_iff, not_not]
      exact ⟨fun h => h.2.2, fun h => ⟨hc, hR, h⟩⟩
    have hm : MeasurableSet {f : ShellPool Ω | ¬ ∃ j : Fin M, ∃ b ∈ H, f (j, b) ∈ E c j} := by
      have : {f : ShellPool Ω | ∃ j : Fin M, ∃ b ∈ H, f (j, b) ∈ E c j} =
          ⋃ j : Fin M, ⋃ b ∈ H, {f : ShellPool Ω | f (j, b) ∈ E c j} := by ext v; simp
      refine MeasurableSet.compl (s := {f : ShellPool Ω | ∃ j : Fin M, ∃ b ∈ H, f (j, b) ∈ E c j}) ?_
      rw [this]
      exact MeasurableSet.iUnion fun j => Finset.measurableSet_biUnion _ fun b _ => (measurable_pi_apply _) (hE c j)
    rw [e, prob_compl_eq_one_sub hm, no_success _ M H (hE c)]
    congr 1
    exact Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun b _ => by rw [hF j b]
  · rw [indicator_of_notMem hR]
    have e : {pool : ShellPool Ω | (F, pool) ∈ shellTest Reg M H E c} = ∅ := by
      ext f; simp only [shellTest, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h => hR h.2.1
    rw [e, measure_empty]

/-- Failure in the prototype place: the fields are not regular, or all compartments fail. -/
theorem failure_le {x : OrdinaryData Ω} (hx : IsOrdinaryExtraction x) {Reg : Set (S15.LocalPair shellWindow)}
    (hR : MeasurableSet Reg) {M : ℕ} {z : Fin M → ℂ} {s : ℝ} (hs : 0 < s)
    (hz : ∀ j, Metric.closedBall (z j) (8 * s) ⊆ ring) {m : ℕ} {H : Finset ℚ} {χ : ℤ → S15.LocalPair nest → ℝ≥0∞} {i : ℤ}
    (hχ : ∀ l, Measurable (χ l)) {q : ℝ}
    (hq : 0 ≤ q) (h1 : fieldLaw x {F | S15.zoomPair shellWindow 10 1 0 F.1 F.2 ∉ Reg} ≤ ENNReal.ofReal (q/2))
    (h2 : ∫⁻ F, ∏ j, ∏ b ∈ H, (1 - χ (i + m) (S15.zoomPair nest (10 + z j) s (m * Real.log 2) (shift F.1 (b:ℝ)) F.2))
      ∂fieldLaw x ≤ ENNReal.ofReal (q/2)) :
    ∫⁻ ω, (1 - localLaw Reg z s m H χ i (S15.zoomPair shellWindow prototypeShell.center prototypeShell.radius 0
      (x.field ω.1) ω.2.1)) ∂ordinaryFieldLaw x ≤ ENNReal.ofReal q := by
  have hf := P513.measurable_ordinaryFields x hx.2.2.2.1 hx.2.2.2.2.1
  have hz0 : Measurable fun F : FieldPair => S15.zoomPair shellWindow 10 1 0 F.1 F.2 :=
    P519.zoomPair_measurable shellWindow _ one_pos _
  have hg : Measurable fun F : FieldPair => 1 - localLaw Reg z s m H χ i (S15.zoomPair shellWindow 10 1 0 F.1 F.2) :=
    measurable_const.sub ((localLaw_measurable hR hs hz m H hχ i).comp hz0)
  have e : ∫⁻ ω, (1 - localLaw Reg z s m H χ i (S15.zoomPair shellWindow prototypeShell.center prototypeShell.radius 0
      (x.field ω.1) ω.2.1)) ∂ordinaryFieldLaw x =
      ∫⁻ F, (1 - localLaw Reg z s m H χ i (S15.zoomPair shellWindow 10 1 0 F.1 F.2)) ∂fieldLaw x :=
    (lintegral_map hg hf).symm
  rw [e]
  have hB : MeasurableSet {F : FieldPair | S15.zoomPair shellWindow 10 1 0 F.1 F.2 ∉ Reg} := hz0 hR.compl
  have key : ∀ F : FieldPair, 1 - localLaw Reg z s m H χ i (S15.zoomPair shellWindow 10 1 0 F.1 F.2) ≤
      {F : FieldPair | S15.zoomPair shellWindow 10 1 0 F.1 F.2 ∉ Reg}.indicator 1 F +
        ∏ j, ∏ b ∈ H, (1 - χ (i + m) (S15.zoomPair nest (10 + z j) s (m * Real.log 2) (shift F.1 (b:ℝ)) F.2)) := by
    intro F
    by_cases h : S15.zoomPair shellWindow 10 1 0 F.1 F.2 ∈ Reg
    · unfold localLaw
      rw [indicator_of_mem h, indicator_of_notMem (by simpa using h), zero_add]
      have e2 : ∀ j, ∀ b ∈ H, S15.zoomPair nest (10 + z j) s (m * Real.log 2) (shift F.1 (b:ℝ)) F.2 =
          inner (z j) s (m * Real.log 2 + b) (S15.zoomPair shellWindow 10 1 0 F.1 F.2) := fun j b _ => by
        rw [inner_zoom hs (hz j) _ one_pos, zoom_shift _ _ hs]; simp
      rw [Finset.prod_congr rfl fun j _ => Finset.prod_congr rfl fun b hb => by rw [← e2 j b hb]]
      exact tsub_tsub_le
    · rw [indicator_of_mem (by exact h)]
      exact tsub_le_self.trans (le_add_right le_rfl)
  refine (lintegral_mono key).trans ?_
  rw [lintegral_add_left (measurable_one.indicator hB), lintegral_indicator_one hB]
  refine (add_le_add h1 h2).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end CriticalFK.P567
