import CriticalFK.P114Stopped
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! P104: events and selections of the completed stopped past, on the event that the dyadic time above
the stopping time has a given value, are events and selections of the raw past up to null sets. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace CriticalFK.P104
open S05

section Versions
variable {Ω : Type} {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] {P : Measure Ω}

theorem null_version {S : Set Ω} (h : MeasurableSet[nullCompletion P m] S) :
    ∃ S', MeasurableSet[m] S' ∧ ∀ᵐ x ∂P, x ∈ S ↔ x ∈ S' := by
  have h1 : nullCompletion P m ≤ eventuallyMeasurableSpace m (ae P) := by
    refine sup_le le_eventuallyMeasurableSpace (MeasurableSpace.generateFrom_le fun A hA => ?_)
    refine ⟨∅, @MeasurableSet.empty _ m, Filter.eventuallyEqSet_iff.2 ?_⟩
    have : ∀ᵐ x ∂P, x ∉ A := measure_eq_zero_iff_ae_notMem.1 hA
    exact this.mono fun x hx => ⟨fun k => (hx k).elim, fun k => k.elim⟩
  obtain ⟨S', h2, h3⟩ := h1 _ h
  exact ⟨S', h2, Filter.eventuallyEqSet_iff.1 h3⟩

/-- A function whose events have versions has a version. -/
theorem fun_version {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {f : Ω → Y}
    (h : ∀ B, MeasurableSet B → ∃ S', MeasurableSet[m] S' ∧ ∀ᵐ x ∂P, f x ∈ B ↔ x ∈ S') :
    ∃ f' : Ω → Y, Measurable[m] f' ∧ ∀ᵐ x ∂P, f x = f' x := by
  classical
  have hE : MeasurableEmbedding (MeasurableSpace.mapNatBool Y) :=
    (MeasurableSpace.measurable_mapNatBool Y).measurableEmbedding (MeasurableSpace.injective_mapNatBool Y)
  obtain ⟨g', hg', hg⟩ := hE.exists_measurable_extend (measurable_id (α := Y)) fun _ => inferInstance
  choose T hT hf using fun n => h _ (MeasurableSpace.measurableSet_natGeneratingSequence (α := Y) n)
  let g : Ω → ℕ → Bool := fun x n => decide (x ∈ T n)
  have hgm : Measurable[m] g := by
    refine @measurable_pi_iff _ _ _ m _ _ |>.2 fun n => ?_
    refine @measurable_to_bool _ m _ ?_
    convert hT n using 1
    ext x; simp [g]
  refine ⟨g' ∘ g, hg'.comp hgm, ?_⟩
  filter_upwards [ae_all_iff.2 hf] with x hx
  have : g x = MeasurableSpace.mapNatBool Y (f x) := by
    funext n; exact decide_eq_decide.2 (hx n).symm
  show f x = g' (g x)
  rw [this]; exact (congrFun hg (f x)).symm

end Versions

variable {P : Measure E} {τ : E → ℝ≥0}

/-- The generating family of the stopped past is a sigma-algebra. -/
theorem stop_event (hτ : IsCompletedLengthStop P τ) {A : Set E} (hA : MeasurableSet[completedStopPast P τ] A) (t : ℝ≥0) :
    MeasurableSet[completedLengthPast P t] (A ∩ {e | τ e ≤ t}) := by
  let S : MeasurableSpace E :=
    { MeasurableSet' := fun A => ∀ t, MeasurableSet[completedLengthPast P t] (A ∩ {e | τ e ≤ t})
      measurableSet_empty := fun t => by rw [empty_inter]; exact @MeasurableSet.empty _ (completedLengthPast P t)
      measurableSet_compl := fun A hA t => by
        have : Aᶜ ∩ {e | τ e ≤ t} = {e | τ e ≤ t} \ (A ∩ {e | τ e ≤ t}) := by
          ext e; simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff]; tauto
        rw [this]; exact @MeasurableSet.diff _ (completedLengthPast P t) _ _ (hτ t) (hA t)
      measurableSet_iUnion := fun f hf t => by
        rw [iUnion_inter]; exact @MeasurableSet.iUnion _ _ (completedLengthPast P t) _ _ fun i => hf i t }
  exact (MeasurableSpace.generateFrom_le (m := S) fun A hA => hA) _ hA t

/-- The dyadic values. -/
def tk (N k : ℕ) : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ N

theorem dyadic_eq (N : ℕ) (t : ℝ≥0) : dyadicAbove N t = tk N ⌈(2 : ℝ) ^ N * (t : ℝ)⌉₊ := rfl

theorem tk_inj {N j k : ℕ} (h : tk N j = tk N k) : j = k := by
  unfold tk at h
  rw [div_left_inj' (by positivity)] at h
  exact Nat.succ_injective (by exact_mod_cast h)

theorem ceil_iff {N k : ℕ} {t : ℝ≥0} : ⌈(2 : ℝ) ^ N * (t : ℝ)⌉₊ ≤ k ↔ t ≤ (k : ℝ≥0) / (2 : ℝ≥0) ^ N := by
  rw [Nat.ceil_le, le_div_iff₀ (by positivity), ← NNReal.coe_le_coe, mul_comm]; push_cast; exact Iff.rfl

theorem lt_dyadic (N : ℕ) (t : ℝ≥0) : t < dyadicAbove N t := by
  refine (ceil_iff.1 (le_refl ⌈(2 : ℝ) ^ N * (t : ℝ)⌉₊)).trans_lt ?_
  rw [dyadic_eq]; unfold tk
  exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_self _) (by positivity)

theorem dyadic_le (N : ℕ) (t : ℝ≥0) : dyadicAbove N t ≤ t + 2 / 2 ^ N := by
  rw [dyadic_eq]; unfold tk
  rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity), ← NNReal.coe_le_coe]
  push_cast
  have := (Nat.ceil_lt_add_one (a := (2 : ℝ) ^ N * (t : ℝ)) (by positivity)).le
  linarith

theorem tendsto_dyadic (t : ℝ≥0) : Tendsto (fun N => dyadicAbove N t) atTop (𝓝 t) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun N => (lt_dyadic N t).le) fun N => dyadic_le N t
  have h := (P114.tendsto_step.const_mul 2).const_add t
  simpa [div_eq_mul_inv] using h

/-- The part of the space where the dyadic time has its `k`-th value. -/
def slice (τ : E → ℝ≥0) (N k : ℕ) : Set E := {e | dyadicAbove N (τ e) = tk N k}

theorem slice_iff {N k : ℕ} {e : E} : e ∈ slice τ N k ↔ ⌈(2 : ℝ) ^ N * (τ e : ℝ)⌉₊ = k :=
  ⟨fun h => tk_inj h, fun h => by show dyadicAbove N (τ e) = _; rw [dyadic_eq, h]⟩

theorem slice_past (hτ : IsCompletedLengthStop P τ) {A : Set E} (hA : MeasurableSet[completedStopPast P τ] A) (N k : ℕ) :
    MeasurableSet[nullCompletion P (lengthPast (tk N k))] (A ∩ slice τ N k) := by
  let m : MeasurableSpace E := nullCompletion P (lengthPast (tk N k))
  have h1 : ∀ j ≤ k, MeasurableSet[m] (A ∩ {e | τ e ≤ (j : ℝ≥0) / (2 : ℝ≥0) ^ N}) := fun j hj => by
    have h2 := MeasurableSpace.measurableSet_iInf.1 (stop_event hτ hA ((j : ℝ≥0) / (2 : ℝ≥0) ^ N))
    refine h2 ⟨tk N k, ?_⟩
    exact div_lt_div_of_pos_right (by exact_mod_cast Nat.lt_succ_of_le hj) (by positivity)
  have e : A ∩ slice τ N k = (A ∩ {e | τ e ≤ (k : ℝ≥0) / (2 : ℝ≥0) ^ N}) \ ⋃ j : Fin k, (A ∩ {e | τ e ≤ (j : ℕ) / (2 : ℝ≥0) ^ N}) := by
    ext e
    simp only [mem_inter_iff, slice_iff, Set.mem_sdiff, mem_iUnion, mem_ofPred_eq, ← ceil_iff]
    constructor
    · rintro ⟨h, h2⟩
      exact ⟨⟨h, h2.le⟩, fun ⟨j, _, h3⟩ => by have := j.2; omega⟩
    · rintro ⟨⟨h, h2⟩, h3⟩
      refine ⟨h, le_antisymm h2 (not_lt.1 fun h4 => h3 ⟨⟨_, h4⟩, h, le_rfl⟩)⟩
  rw [e]
  exact @MeasurableSet.diff _ m _ _ (h1 k le_rfl) (@MeasurableSet.iUnion _ _ m _ _ fun j => h1 j j.2.le)

/-- Versions on one slice. -/
theorem slice_pick (hτ : IsCompletedLengthStop P τ) {n : ℕ} {pick : E → Fin n → ℝ≥0 × Bool}
    (hp : Measurable[completedStopPast P τ] pick) (hinj : ∀ e, Function.Injective (pick e)) (N k : ℕ) :
    ∃ pick' : E → Fin n → ℝ≥0 × Bool, Measurable[lengthPast (tk N k)] pick' ∧ (∀ e, Function.Injective (pick' e)) ∧
      ∀ᵐ e ∂P, e ∈ slice τ N k → pick e = pick' e := by
  classical
  let p0 : Fin n → ℝ≥0 × Bool := fun i => ((i : ℕ), true)
  have h0 : Function.Injective p0 := fun i j h => Fin.ext (Nat.cast_injective (R := ℝ≥0) (congrArg Prod.fst h))
  let f : E → Fin n → ℝ≥0 × Bool := fun e => if e ∈ slice τ N k then pick e else p0
  obtain ⟨f', h1, h2⟩ := fun_version (P := P) (m := lengthPast (tk N k)) (f := f) fun B hB => by
    have a1 := slice_past hτ (hp hB) N k
    have a2 := slice_past hτ (@MeasurableSet.univ _ (completedStopPast P τ)) N k
    have a3 : MeasurableSet[nullCompletion P (lengthPast (tk N k))] ((pick ⁻¹' B ∩ slice τ N k) ∪ ((univ ∩ slice τ N k)ᶜ ∩ {_e | p0 ∈ B})) :=
      @MeasurableSet.union _ (nullCompletion P (lengthPast (tk N k))) _ _ a1 (@MeasurableSet.inter _ (nullCompletion P (lengthPast (tk N k))) _ _
        (@MeasurableSet.compl _ _ (nullCompletion P (lengthPast (tk N k))) a2) (@MeasurableSet.const _ (nullCompletion P (lengthPast (tk N k))) _))
    obtain ⟨S', b1, b2⟩ := null_version a3
    refine ⟨S', b1, b2.mono fun e he => ?_⟩
    rw [← he]
    by_cases hs : e ∈ slice τ N k <;> simp [f, hs]
  have hI : MeasurableSet {v : Fin n → ℝ≥0 × Bool | Function.Injective v} := by
    have : {v : Fin n → ℝ≥0 × Bool | Function.Injective v} = ⋂ i, ⋂ j, {v | v i = v j → i = j} := by
      ext v; simp [Function.Injective]
    rw [this]
    refine .iInter fun i => .iInter fun j => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [hij, imp_false]
      exact (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)).compl
  let r : (Fin n → ℝ≥0 × Bool) → Fin n → ℝ≥0 × Bool := fun v => if Function.Injective v then v else p0
  have hr : Measurable r := Measurable.ite hI measurable_id measurable_const
  refine ⟨r ∘ f', hr.comp h1, fun e => ?_, h2.mono fun e he hs => ?_⟩
  · show Function.Injective (if _ then _ else _)
    split_ifs with h; exacts [h, h0]
  · have h3 : pick e = f' e := by rw [← he]; simp [f, hs]
    show _ = if _ then _ else _
    rw [← h3, ite_eq_left (hinj e)]

theorem lengthPast_le (t : ℝ≥0) : lengthPast t ≤ (inferInstance : MeasurableSpace E) := by
  refine Measurable.comap_le (measurable_pi_iff.2 fun s => ?_)
  exact (measurable_pi_apply (min s t)).comp (measurable_subtype_coe.comp P114.measurable_lengths)

/-- Measurability up to null sets. -/
theorem nullCompletion_ae {S : Set E} {t : ℝ≥0} (h : MeasurableSet[nullCompletion P (lengthPast t)] S) : NullMeasurableSet S P := by
  obtain ⟨S', h1, h2⟩ := null_version h
  exact (lengthPast_le t _ h1).nullMeasurableSet.congr (Filter.eventuallyEqSet_iff.2 (h2.mono fun _ h => h.symm))

theorem iUnion_slice (N : ℕ) : ⋃ k, slice τ N k = univ := eq_univ_of_forall fun _ => mem_iUnion.2 ⟨_, slice_iff.2 rfl⟩

theorem disjoint_slice (N : ℕ) : Pairwise (Function.onFun Disjoint (slice τ N)) := fun j k h =>
  disjoint_left.2 fun e h1 h2 => h (by rw [← slice_iff.1 h1, ← slice_iff.1 h2])

theorem past_null (hτ : IsCompletedLengthStop P τ) {A : Set E} (hA : MeasurableSet[completedStopPast P τ] A) : NullMeasurableSet A P := by
  have : A = ⋃ k, A ∩ slice τ 0 k := by rw [← inter_iUnion, iUnion_slice, inter_univ]
  rw [this]
  exact .iUnion fun k => nullCompletion_ae (slice_past hτ hA 0 k)

theorem past_ae (hτ : IsCompletedLengthStop P τ) {Y : Type*} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] {f : E → Y}
    (hf : Measurable[completedStopPast P τ] f) : AEMeasurable f P := by
  obtain ⟨f', h1, h2⟩ := fun_version (P := P) (m := (inferInstance : MeasurableSpace E)) (f := f) fun B hB => by
    obtain ⟨S, -, h1, h2⟩ := (past_null hτ (hf hB)).exists_measurable_superset_ae_eq
    exact ⟨S, h1, (Filter.eventuallyEqSet_iff.1 h2).mono fun _ h => h.symm⟩
  exact ⟨f', h1, h2⟩

theorem stop_measurable (hτ : IsCompletedLengthStop P τ) : Measurable[completedStopPast P τ] τ := by
  refine P114.meas_Iic _ fun s => MeasurableSpace.measurableSet_generateFrom fun t => ?_
  have h1 := hτ (min s t)
  have : τ ⁻¹' Iic s ∩ {e | τ e ≤ t} = {e | τ e ≤ min s t} := by ext e; simp
  rw [this]
  refine MeasurableSpace.measurableSet_iInf.2 fun u => ?_
  exact MeasurableSpace.measurableSet_iInf.1 h1 ⟨u.val, (min_le_right _ _).trans_lt u.2⟩

end CriticalFK.P104
