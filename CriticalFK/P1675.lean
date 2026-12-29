import CriticalFK.P1645Plan
import CriticalFK.P1311Law
import CriticalFK.P1153Jump
import CriticalFK.P145Selection
import CriticalFK.P1644Corner
import MoT.Pf.S18_N7ma

/-! P1675: measurability up to null sets of the infima between two cuts (`P1645.Gap2`).
The time of the jump of rank `r` is before `t` if and only if there are `r + 1` jumps before `t`: one projection of a measurable set.
The infimum between two cuts is a measurable function of the path and the cuts. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1675
open P1153 P1645

/-! Joint evaluation. -/

/-- One side as a path of the raw type. -/
def rawSide (w : S12.SidePath) (s : F14.Side) : S07.RawPath :=
  ⟨fun t => (sideVal w s t, 0), by
    have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => (u (ix s), (0 : ℝ))) := by fun_prop
    refine ⟨fun t => h0.continuousAt.comp_continuousWithinAt (w.cadlag.1 t), fun t => ?_⟩
    obtain ⟨l, hl⟩ := w.cadlag.2 t
    exact ⟨_, (h0.tendsto l).comp hl⟩⟩

theorem cadlag_val (w : S12.SidePath) (s : F14.Side) : IsCadlag (sideVal w s) :=
  w.cadlag.continuous_comp (g := fun u : EuclideanSpace ℝ (Fin 2) => u (ix s)) (by fun_prop)

theorem rawSide_measurable (s : F14.Side) : Measurable fun w => rawSide w s :=
  (Measurable.of_eval fun t => (P661.eval_measurable t (ix s)).prodMk measurable_const).subtype_mk

theorem val_measurable (s : F14.Side) : Measurable fun q : S12.SidePath × ℝ≥0 => sideVal q.1 s q.2 :=
  (P142.measurable_side_joint .left).comp
    ((measurable_const (a := (0 : ℝ≥0∞))).prodMk ((rawSide_measurable s).comp measurable_fst) |>.prodMk measurable_snd)

theorem left_measurable (s : F14.Side) :
    Measurable fun q : S12.SidePath × ℝ≥0 => Function.leftLim (sideVal q.1 s) q.2 :=
  (P142.measurable_left_joint .left).comp
    ((measurable_const (a := (0 : ℝ≥0∞))).prodMk ((rawSide_measurable s).comp measurable_fst) |>.prodMk measurable_snd)

/-! The infimum between two cuts. -/

theorem lowSet_bdd (w : S12.SidePath) (s : F14.Side) (c c' : Cut) : BddBelow (lowSet w s c c') := by
  refine ((MoT.S33J1.bdd (cadlag_val w s) c.1 c'.1).union
    (bddBelow_singleton (a := Function.leftLim (sideVal w s) c.1))).mono ?_
  rintro x (⟨r, h1, h2, -, rfl⟩ | ⟨-, -, rfl⟩)
  · exact .inl ⟨r, ⟨h1, h2⟩, rfl⟩
  · exact .inr rfl

/-- "The window is not empty". -/
def Open (c c' : Cut) : Prop := c.1 < c'.1 ∨ c.1 = c'.1 ∧ (c'.2 = true ∨ c.2 = false)

theorem open_iff (w : S12.SidePath) (s : F14.Side) (c c' : Cut) : (lowSet w s c c').Nonempty ↔ Open c c' := by
  constructor
  · rintro ⟨x, ⟨r, h1, h2, h3, -⟩ | ⟨h1, h2, -⟩⟩
    · rcases (h1.trans h2).lt_or_eq with h | h
      · exact .inl h
      · exact .inr ⟨h, .inl (h3 (le_antisymm h2 (h ▸ h1)))⟩
    · rcases h2.lt_or_eq with h | h
      · exact .inl h
      · exact .inr ⟨h, .inr h1⟩
  · rintro (h | ⟨h, h' | h'⟩)
    · exact ⟨_, .inl ⟨c.1, le_rfl, h.le, fun e => absurd e h.ne, rfl⟩⟩
    · exact ⟨_, .inl ⟨c.1, le_rfl, h.le, fun _ => h', rfl⟩⟩
    · exact ⟨_, .inr ⟨h', h.le, rfl⟩⟩

/-- A rational time. -/
def rat (q : ℚ) : ℝ≥0 := (q : ℝ).toNNReal

theorem exists_rat {a b : ℝ≥0} (h : a < b) : ∃ q : ℚ, a < rat q ∧ rat q < b := by
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show (a : ℝ) < b from h)
  have h0 : (0 : ℝ) ≤ q := a.2.trans h1.le
  exact ⟨q, (Real.lt_toNNReal_iff_coe_lt).2 h1, (Real.toNNReal_lt_iff_lt_coe h0).2 h2⟩

/-- A value below `x` in the window: at a rational time, at an end, or the left limit at the first end. -/
theorem below_iff (w : S12.SidePath) (s : F14.Side) (c c' : Cut) (x : ℝ) :
    (∃ y ∈ lowSet w s c c', y < x) ↔
      (∃ q : ℚ, c.1 ≤ rat q ∧ rat q < c'.1 ∧ sideVal w s (rat q) < x) ∨
      (c'.2 = true ∧ c.1 ≤ c'.1 ∧ sideVal w s c'.1 < x) ∨
      (c.2 = false ∧ c.1 ≤ c'.1 ∧ Function.leftLim (sideVal w s) c.1 < x) := by
  constructor
  · rintro ⟨y, ⟨r, h1, h2, h3, rfl⟩ | ⟨h1, h2, rfl⟩, hy⟩
    · rcases h2.lt_or_eq with h | h
      · have hc : ContinuousWithinAt (sideVal w s) (Ioi r) r := (cadlag_val w s).1 r
        have : ∀ᶠ u in 𝓝[>] r, sideVal w s u < x := hc.eventually_lt_const hy
        obtain ⟨u, hu, hs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' h).1 this
        obtain ⟨q, q1, q2⟩ := exists_rat (lt_min hu h)
        exact .inl ⟨q, h1.trans q1.le, q2.trans_le (min_le_right _ _), hs ⟨q1, q2.trans_le (min_le_left _ _)⟩⟩
      · subst h
        exact .inr (.inl ⟨h3 rfl, h1, hy⟩)
    · exact .inr (.inr ⟨h1, h2, hy⟩)
  · rintro (⟨q, h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨_, .inl ⟨_, h1, h2.le, fun e => absurd e h2.ne, rfl⟩, h3⟩
    · exact ⟨_, .inl ⟨_, h2, le_rfl, fun _ => h1, rfl⟩, h3⟩
    · exact ⟨_, .inr ⟨h1, h2, rfl⟩, h3⟩

theorem lowLim_lt (w : S12.SidePath) (s : F14.Side) (c c' : Cut) (x : ℝ) :
    lowLim w s c c' < x ↔ (∃ y ∈ lowSet w s c c', y < x) ∨ (¬ Open c c' ∧ 0 < x) := by
  by_cases h : Open c c'
  · have hn := (open_iff w s c c').2 h
    simp only [h, not_true, false_and, or_false]
    exact csInf_lt_iff (lowSet_bdd w s c c') hn
  · have he : lowSet w s c c' = ∅ := not_nonempty_iff_eq_empty.1 (mt (open_iff w s c c').1 h)
    simp [lowLim, he, h]

/-- The infimum between two cuts is a measurable function of the path and the cuts. -/
theorem lowLim_measurable (s : F14.Side) : Measurable fun q : S12.SidePath × Cut × Cut => lowLim q.1 s q.2.1 q.2.2 := by
  have ma : Measurable fun q : S12.SidePath × Cut × Cut => q.2.1.1 := measurable_snd.fst.fst
  have mb : Measurable fun q : S12.SidePath × Cut × Cut => q.2.1.2 := measurable_snd.fst.snd
  have ma' : Measurable fun q : S12.SidePath × Cut × Cut => q.2.2.1 := measurable_snd.snd.fst
  have mb' : Measurable fun q : S12.SidePath × Cut × Cut => q.2.2.2 := measurable_snd.snd.snd
  have hb : ∀ b, MeasurableSet {q : S12.SidePath × Cut × Cut | q.2.1.2 = b} := fun b => mb (measurableSet_singleton b)
  have hb' : ∀ b, MeasurableSet {q : S12.SidePath × Cut × Cut | q.2.2.2 = b} := fun b => mb' (measurableSet_singleton b)
  have hle := measurableSet_le ma ma'
  refine measurable_of_Iio fun x => ?_
  have hO : MeasurableSet {q : S12.SidePath × Cut × Cut | Open q.2.1 q.2.2} :=
    (measurableSet_lt ma ma').union ((measurableSet_eq_fun ma ma').inter ((hb' true).union (hb false)))
  have e : (fun q : S12.SidePath × Cut × Cut => lowLim q.1 s q.2.1 q.2.2) ⁻¹' Iio x =
      ((⋃ r : ℚ, {q | q.2.1.1 ≤ rat r} ∩ ({q | rat r < q.2.2.1} ∩ {q | sideVal q.1 s (rat r) < x})) ∪
        (({q | q.2.2.2 = true} ∩ ({q | q.2.1.1 ≤ q.2.2.1} ∩ {q | sideVal q.1 s q.2.2.1 < x})) ∪
          ({q | q.2.1.2 = false} ∩ ({q | q.2.1.1 ≤ q.2.2.1} ∩ {q | Function.leftLim (sideVal q.1 s) q.2.1.1 < x})))) ∪
        ({q | Open q.2.1 q.2.2}ᶜ ∩ {_q | 0 < x}) := by
    ext q
    simp only [mem_preimage, mem_Iio, lowLim_lt, below_iff, mem_union, mem_iUnion, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
  rw [e]
  refine .union (.union (.iUnion fun r => ?_) (.union ?_ ?_)) (hO.compl.inter (.const _))
  · exact (measurableSet_le ma measurable_const).inter ((measurableSet_lt measurable_const ma').inter
      (measurableSet_lt ((val_measurable s).comp (measurable_fst.prodMk measurable_const)) measurable_const))
  · exact (hb' true).inter (hle.inter (measurableSet_lt ((val_measurable s).comp (measurable_fst.prodMk ma')) measurable_const))
  · exact (hb false).inter (hle.inter (measurableSet_lt ((left_measurable s).comp (measurable_fst.prodMk ma)) measurable_const))

/-! The time of a jump of given rank. -/

/-- A jump of kind `f` above `κ`. -/
def Big (w : S12.SidePath) (κ : ℚ) (f : Bool) (τ : ℝ≥0) : Prop := (κ : ℝ) < |G w τ| ∧ decide (0 < G w τ) = f

theorem big_measurable (κ : ℚ) (f : Bool) : MeasurableSet {q : S12.SidePath × ℝ≥0 | Big q.1 κ f q.2} := by
  have h : MeasurableSet {q : S12.SidePath × ℝ≥0 | 0 < G q.1 q.2} := measurableSet_lt measurable_const P1311.G_measurable
  refine (measurableSet_lt measurable_const P1311.G_measurable.abs).inter ?_
  change MeasurableSet {q : S12.SidePath × ℝ≥0 | decide (0 < G q.1 q.2) = f}
  cases f
  · convert h.compl using 1
    ext q; simp
  · convert h using 1
    ext q; simp

theorem big_finite (w : S12.SidePath) {κ : ℚ} (hκ : 0 < κ) (f : Bool) (t : ℝ≥0) : {σ | σ < t ∧ Big w κ f σ}.Finite :=
  (finite_big w t (show (0 : ℝ) < κ by exact_mod_cast hκ)).subset fun _ h => ⟨h.1.le, h.2.1.le⟩

/-- `r + 1` jumps before `t`. -/
def Many (w : S12.SidePath) (κ : ℚ) (f : Bool) (r : ℕ) (t : ℝ≥0) : Prop :=
  ∃ y : Fin (r + 1) → ℝ≥0, StrictMono y ∧ ∀ i, y i < t ∧ Big w κ f (y i)

theorem isRank_iff (w : S12.SidePath) (κ : ℚ) (f : Bool) (r : ℕ) (τ : ℝ≥0) :
    IsRank w κ f r τ ↔ 0 < κ ∧ Big w κ f τ ∧ {σ | σ < τ ∧ Big w κ f σ}.ncard = r := by
  simp only [IsRank, Big, and_assoc]

theorem rank_unique {w : S12.SidePath} {κ : ℚ} {f : Bool} {r : ℕ} {τ τ' : ℝ≥0} (h : IsRank w κ f r τ)
    (h' : IsRank w κ f r τ') : τ = τ' := by
  have key : ∀ {a b : ℝ≥0}, IsRank w κ f r a → IsRank w κ f r b → ¬ a < b := by
    intro a b ha hb hab
    rw [isRank_iff] at ha hb
    have : {σ | σ < a ∧ Big w κ f σ}.ncard < {σ | σ < b ∧ Big w κ f σ}.ncard :=
      ncard_lt_ncard ⟨fun σ hσ => ⟨hσ.1.trans hab, hσ.2⟩, fun hs => lt_irrefl a (hs ⟨hab, ha.2.1⟩).1⟩ (big_finite w hb.1 f b)
    omega
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

/-- A jump of rank `r` before `t` exists if and only if there are `r + 1` jumps before `t`. -/
theorem many_iff (w : S12.SidePath) {κ : ℚ} (hκ : 0 < κ) (f : Bool) (r : ℕ) (t : ℝ≥0) :
    (∃ τ < t, IsRank w κ f r τ) ↔ Many w κ f r t := by
  constructor
  · rintro ⟨τ, hτ, h⟩
    rw [isRank_iff] at h
    have hf := big_finite w hκ f τ
    have hc : (insert τ hf.toFinset).card = r + 1 := by
      rw [Finset.card_insert_of_notMem (by simp), ← ncard_eq_toFinset_card _ hf, h.2.2]
    refine ⟨(insert τ hf.toFinset).orderEmbOfFin hc, (Finset.orderEmbOfFin _ hc).strictMono, fun i => ?_⟩
    have hm := Finset.orderEmbOfFin_mem _ hc i
    rw [Finset.mem_insert, Finite.mem_toFinset] at hm
    rcases hm with e | e
    · rw [e]; exact ⟨hτ, h.2.1⟩
    · exact ⟨e.1.trans hτ, e.2⟩
  · rintro ⟨y, hy, hB⟩
    have hf := big_finite w hκ f t
    have hsub : Finset.univ.image y ⊆ hf.toFinset := fun σ hσ => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hσ
      exact hf.mem_toFinset.2 (hB i)
    have hc : r < hf.toFinset.card := by
      have := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hy.injective, Finset.card_fin] at this
      omega
    let o := hf.toFinset.orderIsoOfFin rfl
    let k : Fin hf.toFinset.card := ⟨r, hc⟩
    have hk := hf.mem_toFinset.1 (o k).2
    refine ⟨o k, hk.1, (isRank_iff ..).2 ⟨hκ, hk.2, ?_⟩⟩
    have e : {σ | σ < (o k : ℝ≥0) ∧ Big w κ f σ} = (fun i => (o i : ℝ≥0)) '' Iio k := by
      ext σ
      constructor
      · intro hσ
        have hm : σ ∈ hf.toFinset := hf.mem_toFinset.2 ⟨hσ.1.trans hk.1, hσ.2⟩
        refine ⟨o.symm ⟨σ, hm⟩, ?_, by simp⟩
        rw [mem_Iio, OrderIso.symm_apply_lt]
        exact hσ.1
      · rintro ⟨i, hi, rfl⟩
        exact ⟨o.strictMono hi, (hf.mem_toFinset.1 (o i).2).2⟩
    rw [e, ncard_image_of_injective _ (fun a b h => o.injective (Subtype.ext h)), ← Finset.coe_Iio, ncard_coe_finset, Fin.card_Iio]

theorem exists_iff (w : S12.SidePath) {κ : ℚ} (hκ : 0 < κ) (f : Bool) (r : ℕ) :
    (∃ τ, IsRank w κ f r τ) ↔ ∃ n : ℕ, Many w κ f r n := by
  constructor
  · rintro ⟨τ, h⟩
    obtain ⟨n, hn⟩ := exists_nat_gt τ
    exact ⟨n, (many_iff w hκ f r n).1 ⟨τ, hn, h⟩⟩
  · rintro ⟨n, h⟩
    obtain ⟨τ, -, h⟩ := (many_iff w hκ f r n).2 h
    exact ⟨τ, h⟩

theorem rankTime_lt (w : S12.SidePath) {κ : ℚ} (hκ : 0 < κ) (f : Bool) (r : ℕ) (t : ℝ≥0) :
    rankTime w κ f r < t ↔ Many w κ f r t ∨ (¬ (∃ n : ℕ, Many w κ f r n) ∧ 0 < t) := by
  rw [← many_iff w hκ, ← exists_iff w hκ]
  by_cases h : ∃ τ, IsRank w κ f r τ
  · have hr : IsRank w κ f r (rankTime w κ f r) := by
      rw [rankTime, dite_eq_left h]; exact h.choose_spec
    simp only [h, not_true, false_and, or_false]
    exact ⟨fun ht => ⟨_, ht, hr⟩, fun ⟨τ, ht, hτ⟩ => rank_unique hτ hr ▸ ht⟩
  · have : ¬ ∃ τ < t, IsRank w κ f r τ := fun ⟨τ, _, h'⟩ => h ⟨τ, h'⟩
    simp [rankTime, h, this]

section Law
variable {X : Type} [MeasurableSpace X] (μ : Measure X) [SFinite μ] {w : X → S12.SidePath}

theorem many_null (hw : Measurable w) (κ : ℚ) (f : Bool) (r : ℕ) (t : ℝ≥0) : NullMeasurableSet {x | Many (w x) κ f r t} μ := by
  refine MoT.Pf.S18_N7m.nullMeasurableSet_proj (Y := Fin (r + 1) → ℝ≥0) μ
    (E := {q | StrictMono q.2 ∧ ∀ i, q.2 i < t ∧ Big (w q.1) κ f (q.2 i)}) ?_
  have hy : ∀ i, Measurable fun q : X × (Fin (r + 1) → ℝ≥0) => q.2 i := fun i => (measurable_pi_apply i).comp measurable_snd
  have e : {q : X × (Fin (r + 1) → ℝ≥0) | StrictMono q.2 ∧ ∀ i, q.2 i < t ∧ Big (w q.1) κ f (q.2 i)} =
      (⋂ i, ⋂ j, ⋂ _ : i < j, {q | q.2 i < q.2 j}) ∩ ⋂ i, ({q | q.2 i < t} ∩ {q | Big (w q.1) κ f (q.2 i)}) := by
    ext q
    simp only [StrictMono, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [e]
  refine .inter (.iInter fun i => .iInter fun j => .iInter fun _ => measurableSet_lt (hy i) (hy j)) (.iInter fun i => ?_)
  exact (measurableSet_lt (hy i) measurable_const).inter
    (((hw.comp measurable_fst).prodMk (hy i)) (big_measurable κ f))

theorem exists_null (hw : Measurable w) (κ : ℚ) (f : Bool) (r : ℕ) :
    NullMeasurableSet {x | 0 < κ ∧ ∃ τ, IsRank (w x) κ f r τ} μ := by
  by_cases hκ : 0 < κ
  · have e : {x | 0 < κ ∧ ∃ τ, IsRank (w x) κ f r τ} = ⋃ n : ℕ, {x | Many (w x) κ f r n} := by
      ext x
      simp only [mem_ofPred_eq, hκ, true_and, exists_iff (w x) hκ, mem_iUnion]
    rw [e]
    exact .iUnion fun n => many_null μ hw κ f r n
  · simp [hκ]

theorem rankTime_null (hw : Measurable w) (κ : ℚ) (f : Bool) (r : ℕ) : AEMeasurable (fun x => rankTime (w x) κ f r) μ := by
  by_cases hκ : 0 < κ
  · refine NullMeasurable.aemeasurable (measurable_of_Iio (δ := NullMeasurableSpace X μ) fun t => ?_)
    have e : (fun x => rankTime (w x) κ f r) ⁻¹' Iio t =
        {x | Many (w x) κ f r t} ∪ ((⋃ n : ℕ, {x | Many (w x) κ f r n})ᶜ ∩ {_x | 0 < t}) := by
      ext x
      simp only [mem_preimage, mem_Iio, rankTime_lt (w x) hκ, mem_union, mem_inter_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq]
    change NullMeasurableSet ((fun x => rankTime (w x) κ f r) ⁻¹' Iio t) μ
    rw [e]
    exact (many_null μ hw κ f r t).union
      ((NullMeasurableSet.iUnion fun n : ℕ => many_null μ hw κ f r n).compl.inter (MeasurableSet.const _).nullMeasurableSet)
  · have : (fun x => rankTime (w x) κ f r) = fun _ => 0 := by
      ext x
      rw [rankTime, dite_eq_right fun ⟨τ, h⟩ => hκ h.1]
    rw [this]
    exact aemeasurable_const

omit [SFinite μ] in
/-- A set given by a condition on the path and a name is measurable up to null sets if it is so for fixed names of jumps, and measurable for times. -/
theorem spec_null {σ : X → Spec} (hσ : Measurable σ) {A : X → Spec → Prop} (h1 : MeasurableSet {q : X × ℝ≥0 | A q.1 (.inl q.2)})
    (h2 : ∀ p, NullMeasurableSet {x | A x (.inr p)} μ) : NullMeasurableSet {x | A x (σ x)} μ := by
  have m1 : Measurable fun x => (σ x).elim id fun _ => (0 : ℝ≥0) := (measurable_id.sumElim measurable_const).comp hσ
  have e : {x | A x (σ x)} = (σ ⁻¹' range Sum.inl ∩ (fun x => (x, (σ x).elim id fun _ => (0 : ℝ≥0))) ⁻¹' {q | A q.1 (.inl q.2)}) ∪
      ⋃ p, (σ ⁻¹' (Sum.inr '' {p}) ∩ {x | A x (.inr p)}) := by
    ext x
    simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_preimage, mem_iUnion, image_singleton, mem_singleton_iff, mem_range]
    cases h : σ x with
    | inl t => simp
    | inr p => simp
  rw [e]
  exact ((hσ measurableSet_range_inl).inter ((measurable_id.prodMk m1) h1)).nullMeasurableSet.union
    (.iUnion fun p => (hσ ((measurableSet_singleton p).inr_image)).nullMeasurableSet.inter (h2 p))

theorem good_null (hw : Measurable w) {σ : X → Spec} (hσ : Measurable σ) : NullMeasurableSet {x | GoodSpec (w x) (σ x)} μ := by
  refine spec_null μ (A := fun x p => GoodSpec (w x) p) hσ ?_ fun ⟨κ, f, r, _⟩ => exists_null μ hw κ f r
  have m : Measurable fun q : X × ℝ≥0 => tot (w q.1) q.2 :=
    ((val_measurable .left).add (val_measurable .right)).comp ((hw.comp measurable_fst).prodMk measurable_snd)
  exact measurableSet_lt measurable_const m

theorem cut_null (hw : Measurable w) {σ : X → Spec} (hσ : Measurable σ) : AEMeasurable (fun x => cutOf (w x) (σ x)) μ := by
  refine NullMeasurable.aemeasurable fun S hS => ?_
  refine spec_null μ (A := fun x p => cutOf (w x) p ∈ S) hσ ((measurable_snd.prodMk measurable_const) hS) fun ⟨κ, f, r, b⟩ => ?_
  exact ((rankTime_null μ hw κ f r).prodMk aemeasurable_const).nullMeasurable hS

end Law

/-- **`P1645.Gap2`**: the infima between cuts, "the cut is good" and the time of a cut are measurable up to null sets. -/
theorem Gap2_of : CriticalFK.P1645.Gap2 := fun _ _ μ _ _ _ _ hw hσ hσ' =>
  ⟨fun s => ((lowLim_measurable s).comp_aemeasurable
      (hw.aemeasurable.prodMk ((cut_null μ hw hσ).prodMk (cut_null μ hw hσ')))).nullMeasurable,
    good_null μ hw hσ, (measurable_fst.comp_aemeasurable (cut_null μ hw hσ)).nullMeasurable⟩

#print axioms Gap2_of
end CriticalFK.P1675
