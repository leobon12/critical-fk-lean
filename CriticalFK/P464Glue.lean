import CriticalFK.P464Cut

/-! P464, `Q13_grid`, 9: **`Cut.glue`**: independent splittings of the cells of a splitting. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib CriticalFK.P25
open scoped ENNReal
namespace CriticalFK.P464

variable {X ι : Type} {Y κ : ι → Type}

/-- Existence of a glued cell. -/
def gA (A : ι → Set X) (A' : ∀ i, κ i → Set (Y i)) : (Σ i, κ i) → Set (X × ∀ i, Y i) :=
  fun q => {p | p.1 ∈ A q.1 ∧ p.2 q.1 ∈ A' q.1 q.2}

/-- The glued chart. -/
def gF (F : ι → X → ℂ → ℂ) (F' : ∀ i, κ i → Y i → ℂ → ℂ) : (Σ i, κ i) → (X × ∀ i, Y i) → ℂ → ℂ :=
  fun q p => F q.1 p.1 ∘ F' q.1 q.2 (p.2 q.1)

/-- The glued data. -/
def gu (u' : ∀ i, κ i → ℂ → ℝ) : (Σ i, κ i) → ℂ → ℝ := fun q => u' q.1 q.2

variable {A : ι → Set X} {F : ι → X → ℂ → ℂ} {u : ι → ℂ → ℝ} {B : ℝ}
  {A' : ∀ i, κ i → Set (Y i)} {F' : ∀ i, κ i → Y i → ℂ → ℂ} {u' : ∀ i, κ i → ℂ → ℝ}

theorem gcel_mem {x : X} {y : ∀ i, Y i} {i : ι} {k : κ i} {z : ℂ} :
    z ∈ cel (gA A A') (gF F F') (x, y) ⟨i, k⟩ ↔ x ∈ A i ∧ z ∈ F i x '' cel (A' i) (F' i) (y i) k := by
  constructor
  · rintro ⟨⟨h1, h2⟩, w, hw, rfl⟩
    exact ⟨h1, _, ⟨h2, w, hw, rfl⟩, rfl⟩
  · rintro ⟨h1, _, ⟨h2, w, hw, rfl⟩, rfl⟩
    exact ⟨⟨h1, h2⟩, w, hw, rfl⟩

/-- The new region in the cell `i`. -/
def gE (A : ι → Set X) (F : ι → X → ℂ → ℂ) (A' : ∀ i, κ i → Set (Y i)) (F' : ∀ i, κ i → Y i → ℂ → ℂ) (x : X) (i : ι) (y : Y i) : Set ℂ :=
  {z | x ∈ A i ∧ z ∈ F i x '' rgn (A' i) (F' i) y}

theorem grgn_eq (x : X) (y : ∀ i, Y i) : rgn (gA A A') (gF F F') (x, y) = ⋃ i, gE A F A' F' x i (y i) := by
  ext z
  simp only [rgn, mem_iUnion]
  constructor
  · rintro ⟨⟨i, k⟩, h⟩
    obtain ⟨h1, w, hw, e⟩ := gcel_mem.1 h
    exact ⟨i, h1, w, mem_iUnion.2 ⟨k, hw⟩, e⟩
  · rintro ⟨i, h1, w, hw, e⟩
    obtain ⟨k, hk⟩ := mem_iUnion.1 hw
    exact ⟨⟨i, k⟩, gcel_mem.2 ⟨h1, w, hk, e⟩⟩

variable [MeasurableSpace X] [∀ i, MeasurableSpace (Y i)]

theorem glue_cls (h : Cls A F u B) (h' : ∀ i, Cls (A' i) (F' i) (u' i) B) : Cls (gA A A') (gF F F') (gu u') B where
  mA q := (measurable_fst (h.mA q.1)).inter ((measurable_pi_apply q.1).comp measurable_snd ((h' q.1).mA q.2))
  wk q p := (h.wk _ _).comp ((h' _).wk _ _)
  mF q z hz := by
    have h1 := w_joint (h.wk q.1) (h.mF q.1)
    have h2 : Measurable fun p : X × ∀ i, Y i => (p.1, (⟨F' q.1 q.2 (p.2 q.1) z, ((h' q.1).wk q.2 _).maps hz⟩ : H)) :=
      measurable_fst.prodMk ((((h' q.1).mF q.2 z hz).comp ((measurable_pi_apply q.1).comp measurable_snd)).subtype_mk)
    exact h1.comp h2
  dj := by
    rintro ⟨x, y⟩ ⟨i, k⟩ ⟨j, l⟩ hij ⟨h1, h2⟩ ⟨h3, h4⟩
    refine disjoint_left.2 fun z hz hz' => ?_
    by_cases e : i = j
    · subst e
      have hkl : k ≠ l := fun e => hij (by rw [e])
      have := (h.wk i x).disj ((h' i).wk k (y i)).V_sub ((h' i).wk l (y i)).V_sub ((h' i).dj (y i) k l hkl h2 h4)
      rw [← Vw_comp, ← Vw_comp] at this
      exact disjoint_left.1 this hz hz'
    · obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨w', hw', e'⟩ := hz'
      refine disjoint_left.1 (h.dj x i j e h1 h3) ⟨_, ((h' i).wk k (y i)).maps hw, rfl⟩ ?_
      exact ⟨_, ((h' j).wk l (y j)).maps hw', e'⟩
  mu q := (h' _).mu _
  bu q := (h' _).bu _
  B0 := h.B0

/-- The new data in the cell `i`. -/
theorem glue_val (h : Cls A F u B) (h' : ∀ i, Cls (A' i) (F' i) (u' i) B) {x : X} {y : ∀ i, Y i} {i : ι} {z : ℂ}
    (hz : z ∈ gE A F A' F' x i (y i)) :
    val (gA A A') (gF F F') (gu u') (x, y) z = val (A' i) (F' i) (u' i) (y i) (ivw (F i x) z) := by
  obtain ⟨h1, w, hw, rfl⟩ := hz
  obtain ⟨k, hk⟩ := mem_iUnion.1 hw
  have hwH := (h' i).cel_sub _ _ hk
  rw [(h.wk i x).iv_co hwH, (h' i).val_eq hk, (glue_cls h h').val_eq (i := ⟨i, k⟩) (gcel_mem.2 ⟨h1, w, hk, rfl⟩)]
  show u' i k _ = _
  congr 1
  refine (ivw_comp (h.wk i x) ((h' i).wk k (y i)) ?_).trans ?_
  · obtain ⟨-, w', hw', rfl⟩ := hk; exact ⟨w', hw', rfl⟩
  · rw [(h.wk i x).iv_co hwH]

variable [StandardBorelSpace X] [∀ i, StandardBorelSpace (Y i)] [Countable ι] [∀ i, Countable (κ i)]
  {ν : ∀ i, Measure (Y i)}

omit [StandardBorelSpace X] in
/-- **The old character is the mean of the new one**, for every old sample. -/
theorem glue_fib (h : Cls A F u B) (hm : ∀ x, Measurable (val A F u x)) [∀ i, IsProbabilityMeasure (ν i)]
    (h' : ∀ i, Cut (ν i) (A' i) (F' i) (u' i) (u i) B) (hm' : ∀ p, Measurable (val (gA A A') (gF F F') (gu u') p)) (x : X) (Φ : HTest) :
    ∫ y, gc (rgn (gA A A') (gF F F') (x, y)) (val (gA A A') (gF F F') (gu u') (x, y)) Φ ∂Measure.infinitePi ν =
      gc (rgn A F x) (val A F u x) Φ := by
  have hc' := fun i => (h' i).toCls
  simp only [grgn_eq]
  have key := forest ν (E := fun i y => gE A F A' F' x i y) (C := fun i => cel A F x i) (h.cel_open x) (h.cel_sub x) (h.cel_disj x)
    (fun i y => ⟨by
      by_cases hx : x ∈ A i
      · convert (h.wk i x).open_image ((hc' i).op y) ((hc' i).sub y) using 1
        ext z; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      · convert isOpen_empty using 1
        exact eq_empty_of_forall_notMem fun z hz => hx hz.1,
      fun z hz => ⟨hz.1, (image_mono ((hc' i).sub y)) hz.2⟩⟩)
    (m := fun y z => val (gA A A') (gF F F') (gu u') (x, y) z)
    (v := fun i y z => val (A' i) (F' i) (u' i) y (ivw (F i x) z))
    (fun y i z hz => glue_val h hc' hz) (m0 := val A F u x) Φ
    (ae_of_all _ fun y => (glue_cls h hc').intg hm' _ _ _) (h.intg hm _ _ _) (fun i => by
      by_cases hx : x ∈ A i
      · have := (h' i).prob
        have h1 := pushW (h.wk i x) (μ := ν i) (D := rgn (A' i) (F' i)) (m := val (A' i) (F' i) (u' i)) (m0 := u i) (B := B)
          (ae_of_all _ fun y => ⟨(hc' i).op y, (hc' i).sub y, (hc' i).mval.comp measurable_prodMk_left, fun z _ => (hc' i).val_le y z⟩)
          (h.mu i) (h.bu i) (fun Ψ => ⟨((hc' i).mgc Ψ).aestronglyMeasurable, (h' i).id Ψ⟩) Φ
        have e1 : ∀ y, gE A F A' F' x i y = F i x '' rgn (A' i) (F' i) y := fun y => by
          ext z; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
        simp only [e1]
        refine ⟨h1.1, h1.2.trans ?_⟩
        rw [cel_of hx]
        exact gc_congr (h.wk i x).V_open (fun z hz => (h.val_eq (by rw [cel_of hx]; exact hz)).symm) Φ
      · have e1 : ∀ y, gE A F A' F' x i y = ∅ := fun y => eq_empty_of_forall_notMem fun z hz => hx hz.1
        simp only [e1, gc_empty, cel_not hx, integral_const, probReal_univ, one_smul]
        exact ⟨aestronglyMeasurable_const, trivial⟩)
  exact key.2

/-- **Gluing.** -/
theorem Cut.glue {μ : Measure X} {u0 : ℂ → ℝ} (h : Cut μ A F u u0 B) (h' : ∀ i, Cut (ν i) (A' i) (F' i) (u' i) (u i) B)
    [IsProbabilityMeasure μ] [∀ i, IsProbabilityMeasure (ν i)] :
    Cut (μ.prod (Measure.infinitePi ν)) (gA A A') (gF F F') (gu u') u0 B := by
  have hg := glue_cls h.toCls fun i => (h' i).toCls
  have hm : ∀ x, Measurable (val A F u x) := fun x => h.mval.comp measurable_prodMk_left
  have hm' : ∀ p, Measurable (val (gA A A') (gF F F') (gu u') p) := fun x => hg.mval.comp measurable_prodMk_left
  refine { hg with prob := inferInstance, mu0 := h.mu0, bu0 := h.bu0, hit := fun z hz => ?_, id := fun Φ => ?_ }
  · have hM : MeasurableSet {p : X × ∀ i, Y i | z ∈ rgn (gA A A') (gF F F') p} := by
      have := hg.comp (isCompact_singleton (x := z))
      simpa only [singleton_subset_iff] using this
    refine (Measure.ae_prod_iff_ae_ae hM).2 ?_
    filter_upwards [h.hit z hz] with x hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    have h1 := (measurePreserving_eval_infinitePi ν i).quasiMeasurePreserving.ae ((h' i).hit _ (ivw_mem hi.2).1)
    filter_upwards [h1] with y hy
    rw [grgn_eq]
    exact mem_iUnion.2 ⟨i, hi.1, _, hy, (ivw_mem hi.2).2⟩
  · have hi : Integrable (fun p : X × ∀ i, Y i => gc (rgn (gA A A') (gF F F') p) (val (gA A A') (gF F F') (gu u') p) Φ) (μ.prod (Measure.infinitePi ν)) :=
      Integrable.of_bound (hg.mgc Φ).aestronglyMeasurable 1 (ae_of_all _ fun p => norm_gc (hg.op p) (hg.sub p) _ _)
    rw [integral_prod _ hi]
    simp only [glue_fib h.toCls hm h' hm']
    exact h.id Φ

end CriticalFK.P464
