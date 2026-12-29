import CriticalFK.P472Insert
import CriticalFK.P472Split
import CriticalFK.P184Stops
import CriticalFK.P184Time
import CriticalFK.S44Bridge
import CriticalFK.S44StatementsContacts

/-! P472, part 7: **at the time of every cut the remaining disk is a good critical surface**, for a sample space `μ` whose branch has the
marked law of its past (`MarkedPastLaw`) and regular lengths. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P472
open CriticalFK.S05 P114 S07
open P88 (GoodLen)

theorem J_prob4 {z : ℝ × ℝ} (hz : z ∈ F04.positiveQuadrant) : IsProbabilityMeasure (S05.J 2 z) :=
  P101.J_prob limit4 (Or.inr rfl) (add_pos hz.1 hz.2) _

theorem meas_quad : MeasurableSet F04.positiveQuadrant :=
  (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_lt measurable_const measurable_snd)

/-- The value of the lengths at a time is read from the stopped path. -/
theorem stopped_val (τ : E → ℝ≥0) {A : Set Split} (hA : MeasurableSet A) : MeasurableSet[lengthStopPast τ] {e : E | e.lengths.val (τ e) ∈ A} := by
  let _ : MeasurableSpace E := lengthStopPast τ
  have h1 : Measurable fun e : E => (τ e, stoppedPath e.lengths (τ e)) := comap_measurable _
  have h2 : Measurable fun e : E => e.lengths.val (τ e) := by
    refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (e : E) => stoppedPath e.lengths (τ e) (n : ℝ≥0))
      (fun n => (measurable_pi_apply _).comp h1.snd) (tendsto_pi_nhds.2 fun e => ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge (τ e)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    show e.lengths.val (τ e) = e.lengths.val (min _ _)
    rw [min_eq_right (hN.trans (by exact_mod_cast hn))]
  exact h2 hA

theorem past_val (t : ℝ≥0) {A : Set Split} (hA : MeasurableSet A) : MeasurableSet[lengthPast t] {e : E | e.lengths.val t ∈ A} := by
  refine ⟨{z | z t ∈ A}, (measurable_pi_apply t) hA, ?_⟩
  ext e
  show stoppedPath e.lengths t t ∈ A ↔ e.lengths.val t ∈ A
  have : stoppedPath e.lengths t t = e.lengths.val t := by show e.lengths.val (min t t) = _; rw [min_self]
  rw [this]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → CriticalBranch}

/-- What is asked of the lengths. -/
def Lens (b : CriticalBranch) : Prop := MatchedJumps b ∧ CornerRegular (branchPath b) ∧ IntrinsicClock (branchPath b)

theorem regular_iff {b : CriticalBranch} (h : CornerRegular (branchPath b)) (t : ℝ≥0) :
    b.exploration.lengths.val t ∈ F04.positiveQuadrant ↔ S05.Survives b.exploration t := by
  refine ⟨fun hq => ?_, h.2.2.2.1 t⟩
  by_contra hn
  have h1 : b.exploration.lengths.val t = 0 := h.2.2.2.2.2.1 t (not_lt.1 hn)
  rw [h1] at hq
  exact lt_irrefl _ hq.1

/-! ### The split of the remaining disk -/

/-- The value `1` at good disks whose split lies in `B`. -/
def bT (B : Set Split) (d : S05.MarkedD) : ℝ≥0∞ := if MOk d ∧ sp d ∈ B then 1 else 0

theorem bT_meas {B : Set Split} (hB : MeasurableSet B) : Measurable (bT B) :=
  Measurable.ite (MOk_meas.inter (sp_meas hB)) measurable_const measurable_const
theorem bT_le (B : Set Split) (d : S05.MarkedD) : bT B d ≤ 1 := by unfold bT; split_ifs <;> simp
theorem bT_ne {B : Set Split} {d : S05.MarkedD} (h : bT B d ≠ 0) : MOk d ∧ sp d ∈ B := by
  by_contra k; exact h (by unfold bT; rw [ite_eq_right k])
theorem bT_inv (B : Set Split) : S05.MarkInvariant 2 (bT B) := by
  intro d d' f hd hd' hf hc hs _ hb
  obtain ⟨h1, h2⟩ := mok_inv hd hd' hf hc hs hb
  unfold bT
  have : (MOk d ∧ sp d ∈ B) ↔ (MOk d' ∧ sp d' ∈ B) :=
    ⟨fun ⟨a, b⟩ => ⟨h1.1 a, h2 a ▸ b⟩, fun ⟨a, b⟩ => ⟨h1.2 a, by rw [h2 (h1.2 a)]; exact b⟩⟩
  by_cases h : MOk d ∧ sp d ∈ B
  · rw [ite_eq_left h, ite_eq_left (this.1 h)]
  · rw [ite_eq_right h, ite_eq_right fun k => h (this.2 k)]

/-- The remaining disk at the time `t` is good and has the split of the length path. -/
def HasSplit (b : CriticalBranch) (t : ℝ≥0) : Prop :=
  ∃ c, b.exploration.remaining t = some c ∧ DOk c.disk.1 ∧ sp (c.disk, c.target) = b.exploration.lengths.val t

/-- One event of the past. -/
theorem at_event [IsFiniteMeasure μ] (hm : AEMeasurable X μ) (hc : ∀ᵐ ω ∂μ, Lens (X ω)) {τ : E → ℝ≥0} {past : Unit → MeasurableSpace E}
    (hle : past () ≤ (inferInstance : MeasurableSpace E)) (hP : MarkedFactorizationOn 2 μ (fun ω => (X ω).exploration) τ (past ()))
    (hV : ∀ {A : Set Split}, MeasurableSet A → MeasurableSet[past ()] {e : E | e.lengths.val (τ e) ∈ A}) {B : Set Split} (hB : MeasurableSet B) :
    ∀ᵐ ω ∂μ, (X ω).exploration.lengths.val (τ (X ω).exploration) ∈ F04.positiveQuadrant ∩ B →
      ∃ c, (X ω).exploration.remaining (τ (X ω).exploration) = some c ∧ MOk (c.disk, c.target) ∧ sp (c.disk, c.target) ∈ B := by
  let K : Set E := {e | e.lengths.val (τ e) ∈ F04.positiveQuadrant ∩ B}
  have hKq : MeasurableSet (F04.positiveQuadrant ∩ B) := meas_quad.inter hB
  have hX : AEMeasurable (fun ω => (X ω).exploration) μ := P231.measurable_explore.comp_aemeasurable hm
  have hKm : MeasurableSet K := hle _ (hV hKq)
  have hKn : NullMeasurableSet ((fun ω => (X ω).exploration) ⁻¹' K) μ := hX.nullMeasurable hKm
  have key := hP 0 (fun _ i => i.elim0) (by let _ := past (); exact Measurable.of_eval fun i => i.elim0)
    (fun _ => Function.injective_of_subsingleton _) (bT B) (bT_meas hB) (bT_inv B) (bT_le B) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) K (hV hKq) (hc.mono fun ω h hK => ⟨(regular_iff h.2.1 _).1 hK.1, fun i => i.elim0⟩)
  simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one] at key
  have hr : (∫⁻ ω in (fun ω => (X ω).exploration) ⁻¹' K, (∫⁻ d, bT B d ∂J 2 ((X ω).exploration.lengths.val (τ (X ω).exploration))) ∂μ) =
      ∫⁻ _ in (fun ω => (X ω).exploration) ⁻¹' K, 1 ∂μ := by
    refine lintegral_congr_ae ((ae_restrict_iff'₀ hKn).2 (ae_of_all _ fun ω hω => ?_))
    have := J_prob4 hω.1
    refine (lintegral_congr_ae (g := fun _ => 1) ((J_split hω.1).mono fun d hd => ?_)).trans (by rw [lintegral_one, measure_univ])
    exact ite_eq_left ⟨hd.1, by rw [hd.2]; exact hω.2⟩
  have hone := ae_eq_of_ae_le_of_lintegral_le (μ := μ.restrict ((fun ω => (X ω).exploration) ⁻¹' K))
    (ae_of_all _ fun ω => (show postValue (X ω).exploration (τ (X ω).exploration) (bT B) ≤ 1 by
      unfold postValue; split; exacts [zero_le, bT_le _ _])) (by
    rw [key, hr, lintegral_one]; exact measure_ne_top _ _) aemeasurable_const (by rw [key, hr])
  filter_upwards [(ae_restrict_iff'₀ hKn).1 hone] with ω h1 h2
  have h3 := h1 h2
  unfold postValue at h3
  split at h3
  · exact absurd h3 zero_ne_one
  · rename_i c hc
    exact ⟨c, hc, bT_ne (by rw [h3]; exact one_ne_zero)⟩

/-- **The split of the remaining disk is the value of the length path**, at one time of the past. -/
theorem at_time [IsFiniteMeasure μ] (hm : AEMeasurable X μ) (hc : ∀ᵐ ω ∂μ, Lens (X ω)) {τ : E → ℝ≥0} {past : Unit → MeasurableSpace E}
    (hle : past () ≤ (inferInstance : MeasurableSpace E)) (hP : MarkedFactorizationOn 2 μ (fun ω => (X ω).exploration) τ (past ()))
    (hV : ∀ {A : Set Split}, MeasurableSet A → MeasurableSet[past ()] {e : E | e.lengths.val (τ e) ∈ A}) :
    ∀ᵐ ω ∂μ, Survives (X ω).exploration (τ (X ω).exploration) → HasSplit (X ω) (τ (X ω).exploration) := by
  have h1 : ∀ q : ℚ, ∀ᵐ ω ∂μ, (X ω).exploration.lengths.val (τ (X ω).exploration) ∈ F04.positiveQuadrant ∩ {z | (q : ℝ) ≤ z.1} →
      ∃ c, (X ω).exploration.remaining (τ (X ω).exploration) = some c ∧ MOk (c.disk, c.target) ∧ (q : ℝ) ≤ (sp (c.disk, c.target)).1 :=
    fun q => at_event hm hc hle hP hV (measurableSet_le measurable_const measurable_fst)
  have h2 : ∀ q : ℚ, ∀ᵐ ω ∂μ, (X ω).exploration.lengths.val (τ (X ω).exploration) ∈ F04.positiveQuadrant ∩ {z | z.1 ≤ (q : ℝ)} →
      ∃ c, (X ω).exploration.remaining (τ (X ω).exploration) = some c ∧ MOk (c.disk, c.target) ∧ (sp (c.disk, c.target)).1 ≤ (q : ℝ) :=
    fun q => at_event hm hc hle hP hV (measurableSet_le measurable_fst measurable_const)
  have h3 : ∀ q : ℚ, ∀ᵐ ω ∂μ, (X ω).exploration.lengths.val (τ (X ω).exploration) ∈ F04.positiveQuadrant ∩ {z | (q : ℝ) ≤ z.2} →
      ∃ c, (X ω).exploration.remaining (τ (X ω).exploration) = some c ∧ MOk (c.disk, c.target) ∧ (q : ℝ) ≤ (sp (c.disk, c.target)).2 :=
    fun q => at_event hm hc hle hP hV (measurableSet_le measurable_const measurable_snd)
  have h4 : ∀ q : ℚ, ∀ᵐ ω ∂μ, (X ω).exploration.lengths.val (τ (X ω).exploration) ∈ F04.positiveQuadrant ∩ {z | z.2 ≤ (q : ℝ)} →
      ∃ c, (X ω).exploration.remaining (τ (X ω).exploration) = some c ∧ MOk (c.disk, c.target) ∧ (sp (c.disk, c.target)).2 ≤ (q : ℝ) :=
    fun q => at_event hm hc hle hP hV (measurableSet_le measurable_snd measurable_const)
  filter_upwards [hc, ae_all_iff.2 h1, ae_all_iff.2 h2, ae_all_iff.2 h3, ae_all_iff.2 h4] with ω k0 k1 k2 k3 k4 hs
  set z := (X ω).exploration.lengths.val (τ (X ω).exploration) with hz
  have hq : z ∈ F04.positiveQuadrant := (regular_iff k0.2.1 _).2 hs
  obtain ⟨q0, hq0⟩ := exists_rat_lt z.1
  obtain ⟨c, hc1, hc2, -⟩ := k1 q0 ⟨hq, hq0.le⟩
  have un : ∀ {P : Component S05.D → Prop}, (∃ c', (X ω).exploration.remaining (τ (X ω).exploration) = some c' ∧ P c') → P c := fun {P} ⟨c', e, h⟩ => by
    obtain rfl : c = c' := Option.some.inj (hc1.symm.trans e)
    exact h
  refine ⟨c, hc1, hc2.1, Prod.ext (le_antisymm ?_ ?_) (le_antisymm ?_ ?_)⟩
  · refine le_of_forall_lt_rat_imp_le fun q hq' => ?_
    exact (un (k2 q ⟨hq, hq'.le⟩)).2
  · refine le_of_forall_rat_lt_imp_le fun q hq' => ?_
    exact (un (k1 q ⟨hq, hq'.le⟩)).2
  · refine le_of_forall_lt_rat_imp_le fun q hq' => ?_
    exact (un (k4 q ⟨hq, hq'.le⟩)).2
  · refine le_of_forall_rat_lt_imp_le fun q hq' => ?_
    exact (un (k3 q ⟨hq, hq'.le⟩)).2

/-- One stopping time. -/
theorem at_stop [IsFiniteMeasure μ] (hm : AEMeasurable X μ) (hP : MarkedPastLaw μ X) (hc : ∀ᵐ ω ∂μ, Lens (X ω)) {τ : E → ℝ≥0}
    (hτm : Measurable τ) (hτ : IsLengthStop τ)
    (hs : ∀ᵐ ω ∂μ, Survives (X ω).exploration (τ (X ω).exploration) → SelectedJump (X ω).exploration (τ (X ω).exploration)) :
    ∀ᵐ ω ∂μ, Survives (X ω).exploration (τ (X ω).exploration) → HasSplit (X ω) (τ (X ω).exploration) := by
  have hle : lengthStopPast τ ≤ (inferInstance : MeasurableSpace E) := by
    refine Measurable.comap_le (hτm.prodMk ?_)
    refine Measurable.of_eval fun s => ?_
    exact P104.measurable_eval measurable_lengths (measurable_const.min hτm)
  exact at_time (past := fun _ => lengthStopPast τ) hm hc hle (hP.2 τ hτ hs) (stopped_val τ)

/-- One time. -/
theorem at_fixed [IsFiniteMeasure μ] (hm : AEMeasurable X μ) (hP : MarkedPastLaw μ X) (hc : ∀ᵐ ω ∂μ, Lens (X ω)) (t : ℝ≥0) :
    ∀ᵐ ω ∂μ, Survives (X ω).exploration t → HasSplit (X ω) t := by
  have hle : lengthPast t ≤ (inferInstance : MeasurableSpace E) := by
    refine Measurable.comap_le ?_
    refine Measurable.of_eval fun s => ?_
    exact P104.measurable_eval measurable_lengths measurable_const
  exact at_time (τ := fun _ => t) (past := fun _ => lengthPast t) hm hc hle (hP.1 t) (past_val t)

theorem stop_of {T0 : LengthPath → ℝ≥0} (h : ∀ t, MeasurableSet[prefixSigma t] {z | T0 z ≤ t}) :
    IsLengthStop fun e : E => T0 e.lengths := by
  intro t
  have h1 : ∀ u : {u : ℝ≥0 // t < u}, MeasurableSet[lengthPast u.val] {e : E | T0 e.lengths ≤ t} := fun u => by
    obtain ⟨S, hS, e⟩ := h t
    have hc : Measurable fun w : ℝ≥0 → Split => fun s : ℝ≥0 => w (min s t) := Measurable.of_eval fun s => measurable_pi_apply _
    refine ⟨(fun w : ℝ≥0 → Split => fun s : ℝ≥0 => w (min s t)) ⁻¹' S, hc hS, ?_⟩
    ext x
    have e2 : (fun s : ℝ≥0 => stoppedPath x.lengths u.val (min s t)) = stoppedPath x.lengths t := by
      funext s
      show x.lengths.val (min (min s t) u.val) = x.lengths.val (min s t)
      rw [min_eq_left ((min_le_right s t).trans u.2.le)]
    show (fun s : ℝ≥0 => stoppedPath x.lengths u.val (min s t)) ∈ S ↔ T0 x.lengths ≤ t
    rw [e2]
    exact Set.ext_iff.1 e x.lengths
  rw [lengthRightPast, MeasurableSpace.measurableSet_iInf]
  exact h1

/-- Between two times before the end there is a jump. -/
theorem active {b : CriticalBranch} (h : Lens b) {u v : ℝ≥0} (huv : u < v) (hv : Survives b.exploration v) :
    ∃ i, ∃ w ∈ Ioc u v, sideValue (jump b.exploration.lengths w) i ≠ 0 := by
  by_contra hno
  push Not at hno
  obtain ⟨hf, hl⟩ := h.2.2 v hv S07.Side.left
  have hpos : (0 : ℝ) < ((v : ℝ) - u) / 3 := by have := NNReal.coe_lt_coe.2 huv; linarith
  obtain ⟨n, hn⟩ := (hl _ hpos).exists
  have e : S07.positiveCount (branchPath b) S07.Side.left ((1 / 2 : ℝ) ^ n) v = S07.positiveCount (branchPath b) S07.Side.left ((1 / 2 : ℝ) ^ n) u := by
    unfold S07.positiveCount
    congr 2
    ext m
    constructor
    · rintro ⟨j, j1, j2, j3, j4⟩
      refine ⟨j, j1, j2, not_lt.1 fun k => ?_, j4⟩
      have h1 := hno (toBool S07.Side.left) j.1 ⟨k, j3⟩
      have h2 := P184.jump_eq (branchPath b) S07.Side.left j.1
      change sideValue (jump b.exploration.lengths j.1) (toBool S07.Side.left) = _ at h2
      rw [h1] at h2; rw [← h2] at j4
      exact absurd j4 (not_lt.2 (by positivity))
    · rintro ⟨j, j1, j2, j3, j4⟩
      exact ⟨j, j1, j2, j3.trans huv.le, j4⟩
  have h1 := hn v le_rfl
  have h2 := hn u huv.le
  rw [e] at h1
  rw [abs_lt] at h1 h2
  linarith [h1.1, h1.2, h2.1, h2.2]

theorem selected {b : CriticalBranch} (h : Lens b) {t : ℝ≥0} (hs : Survives b.exploration t) {i : Bool}
    (hi : sideValue (jump b.exploration.lengths t) i ≠ 0) : SelectedJump b.exploration t := by
  obtain ⟨a, rfl⟩ : ∃ a, toBool a = i := by cases i; exacts [⟨S07.Side.left, rfl⟩, ⟨S07.Side.right, rfl⟩]
  have h2 := P184.jump_eq (branchPath b) a t
  change sideValue (jump b.exploration.lengths t) (toBool a) = _ at h2
  have h0 : 0 < t := pos_iff_ne_zero.2 fun k => hi (by rw [k]; exact P114.jump_at_zero _ _)
  obtain ⟨n, ⟨c, hc, h3, -⟩, -⟩ := h.1.2 (t, a) ⟨h0, hs, by rw [h2] at hi; exact hi⟩
  exact ⟨n, c, hc, h3⟩

/-- **All cut times and the time zero.** -/
theorem all_states [IsFiniteMeasure μ] (hm : AEMeasurable X μ) (hP : MarkedPastLaw μ X) (hc : ∀ᵐ ω ∂μ, Lens (X ω)) :
    ∀ᵐ ω ∂μ, HasSplit (X ω) 0 ∧
      ∀ n c, (X ω).exploration.offspring n = some c → Survives (X ω).exploration c.time → HasSplit (X ω) c.time := by
  have hX : AEMeasurable (fun ω => (X ω).exploration) μ := P231.measurable_explore.comp_aemeasurable hm
  let ν : Measure E := μ.map fun ω => (X ω).exploration
  have hact : ∀ L a b : ℝ≥0, a < b → b ≤ L → ∀ᵐ e ∂ν, Survives e L → ∃ i, ∃ u ∈ Ioc a b, sideValue (jump e.lengths u) i ≠ 0 := by
    intro L a b hab hbL
    have hset : MeasurableSet {e : E | Survives e L → ∃ i, ∃ u ∈ Ioc a b, sideValue (jump e.lengths u) i ≠ 0} := by
      have : {e : E | Survives e L → ∃ i, ∃ u ∈ Ioc a b, sideValue (jump e.lengths u) i ≠ 0} =
          (⋂ n : ℕ, quiet L a b (1 / ((n : ℝ) + 1)))ᶜ := by
        ext e
        simp only [mem_ofPred_eq, mem_compl_iff, mem_iInter]
        constructor
        · intro h hq
          obtain ⟨i, u, hu, hne⟩ := h (hq 0).1
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 hne)
          exact (hq n).2 ⟨i, u, hu, hn⟩
        · intro h hs
          by_contra hno
          refine h fun n => ⟨hs, fun ⟨i, u, hu, hi⟩ => hno ⟨i, u, hu, ?_⟩⟩
          exact abs_pos.1 ((Nat.one_div_pos_of_nat (α := ℝ)).trans hi)
      rw [this]
      exact (MeasurableSet.iInter fun n => measurableSet_quiet L a b Nat.one_div_pos_of_nat).compl
    refine (ae_map_iff hX hset).2 (hc.mono fun ω h hs => active h hab ?_)
    exact lt_of_le_of_lt (ENNReal.coe_le_coe.2 hbL) hs
  have hsel : ∀ T : E → ℝ≥0, Measurable T → (∀ᵐ e ∂ν, Survives e (T e) → ∃ i, sideValue (jump e.lengths (T e)) i ≠ 0) →
      ∀ᵐ e ∂ν, Survives e (T e) → SelectedJump e (T e) := by
    intro T hT hj
    have hs1 : MeasurableSet {e : E | Survives e (T e)} := measurableSet_lt (measurable_coe_nnreal_ennreal.comp hT) measurable_lifetime
    have hset : MeasurableSet {e : E | Survives e (T e) → SelectedJump e (T e)} := by
      have : {e : E | Survives e (T e) → SelectedJump e (T e)} = {e : E | Survives e (T e)}ᶜ ∪ {e | SelectedJump e (T e)} := by
        ext e; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; tauto
      rw [this]
      exact hs1.compl.union (measurableSet_selected hT)
    refine (ae_map_iff hX hset).2 ?_
    filter_upwards [ae_of_ae_map hX hj, hc] with ω h1 h2 hs
    obtain ⟨i, hi⟩ := h1 hs
    exact selected h2 hs hi
  have hfin : IsFiniteMeasure ν := ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ]; exact measure_lt_top _ _⟩
  have hstates := fun j : ℚ × ℕ × ℕ => exists_state hact hsel (j.1 : ℝ).toNNReal j.2.1 (Nat.one_div_pos_of_nat (α := ℝ) (n := j.2.2))
  choose T hadm hfirst using hstates
  have h1 : ∀ j : ℚ × ℕ × ℕ, ∀ᵐ ω ∂μ, (j.1 : ℝ).toNNReal < (j.2.1 : ℝ≥0) → Survives (X ω).exploration (T j (X ω).exploration) →
      HasSplit (X ω) (T j (X ω).exploration) := fun j => by
    by_cases hj : (j.1 : ℝ).toNNReal < (j.2.1 : ℝ≥0)
    · obtain ⟨⟨⟨T0, hT0, hT1⟩, -, hT3⟩, -⟩ := hfirst j hj
      have hTm : Measurable (T j) := by
        rw [hT1]
        exact measurable_of_Iic fun t => measurable_lengths (prefix_le t _ (hT0 t))
      refine (at_stop hm hP hc hTm (by rw [hT1]; exact stop_of hT0) (ae_of_ae_map hX hT3)).mono fun ω h _ => h
    · exact ae_of_all _ fun ω h => absurd h hj
  filter_upwards [ae_all_iff.2 h1, at_fixed hm hP hc 0, hc] with ω k1 k2 k3
  have hs0 : Survives (X ω).exploration 0 := by exact_mod_cast k3.2.1.1
  refine ⟨k2 hs0, fun n c hn hs => ?_⟩
  · obtain ⟨a, ha, hj, hp, -⟩ := k3.1.1 n c hn
    have hj2 := P184.jump_eq (branchPath (X ω)) a c.time
    change sideValue (jump (X ω).exploration.lengths c.time) (toBool a) = _ at hj2
    have hne : 0 < |sideValue (jump (X ω).exploration.lengths c.time) (toBool a)| := abs_pos.2 (by rw [hj2]; exact hj.2.2)
    obtain ⟨m, hm'⟩ := exists_nat_one_div_lt hne
    obtain ⟨N, hN⟩ := exists_nat_ge c.time
    obtain ⟨q, hq, hmin⟩ := exists_rat_before (X ω).exploration.lengths hj.1 N (Nat.one_div_pos_of_nat (α := ℝ) (n := m))
    have e := (hfirst (q, N, m) (hq.trans_le hN)).2 (X ω).exploration c.time (toBool a) ⟨hq, hN⟩ hm' hmin
    have := k1 (q, N, m) (hq.trans_le hN)
    rw [e] at this
    exact this hs

end CriticalFK.P472
