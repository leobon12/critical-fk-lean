import CriticalFK.P30Sph
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! P1315: maps which multiply arclength by a factor and area by its square; a local property. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal
namespace CriticalFK.P1315

section General
variable {X Y Z : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- `g` multiplies arclength on `S` by `lam` and area by `lam ^ 2`. -/
structure Sim (A : Measure X) (B : Measure Y) (g : X → Y) (S : Set X) (lam : X → ℝ≥0∞) : Prop where
  meas : Measurable lam
  pos : ∀ x ∈ S, lam x ≠ 0
  fin : ∀ x ∈ S, lam x ≠ ∞
  img : ∀ E ⊆ S, MeasurableSet E → MeasurableSet (g '' E)
  len : ∀ E ⊆ S, MeasurableSet E →
    Measure.hausdorffMeasure 1 (g '' E) = ∫⁻ x in E, lam x ∂Measure.hausdorffMeasure 1
  area : ∀ E ⊆ S, MeasurableSet E → B (g '' E) = ∫⁻ x in E, lam x ^ 2 ∂A

variable {A : Measure X} {B : Measure Y} {C : Measure Z} {g : X → Y} {k : Y → Z} {S T : Set X}
  {lam : X → ℝ≥0∞} {mu : Y → ℝ≥0∞}

theorem Sim.mono (h : Sim A B g S lam) (hT : T ⊆ S) : Sim A B g T lam :=
  ⟨h.meas, fun x hx => h.pos x (hT hx), fun x hx => h.fin x (hT hx),
    fun E hE => h.img E (hE.trans hT), fun E hE => h.len E (hE.trans hT),
    fun E hE => h.area E (hE.trans hT)⟩

theorem Sim.congr {g' : X → Y} (h : Sim A B g S lam) (he : EqOn g g' S) : Sim A B g' S lam := by
  have hi : ∀ E ⊆ S, g' '' E = g '' E := fun E hE => image_congr fun x hx => (he (hE hx)).symm
  exact ⟨h.meas, h.pos, h.fin, fun E hE hm => by rw [hi E hE]; exact h.img E hE hm,
    fun E hE hm => by rw [hi E hE]; exact h.len E hE hm,
    fun E hE hm => by rw [hi E hE]; exact h.area E hE hm⟩

omit [MetricSpace X] [BorelSpace X] [MetricSpace Y] [BorelSpace Y] in
/-- Change of variables for one measure. -/
theorem change {μ : Measure X} {ν : Measure Y} {w : X → ℝ≥0∞} (hw : Measurable w)
    (hg : Measurable g) (hS : MeasurableSet S)
    (h : ∀ E ⊆ S, MeasurableSet E → ν (g '' E) = ∫⁻ x in E, w x ∂μ)
    {F : Y → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ y in g '' S, F y ∂ν = ∫⁻ x in S, F (g x) * w x ∂μ := by
  have h1 : ν.restrict (g '' S) = ((μ.restrict S).withDensity w).map g := by
    ext D hD
    rw [Measure.map_apply hg hD, withDensity_apply _ (hg hD), Measure.restrict_apply hD,
      Measure.restrict_restrict (hg hD), ← h _ inter_subset_right ((hg hD).inter hS),
      image_preimage_inter]
  rw [h1, lintegral_map hF hg]
  refine (lintegral_withDensity_eq_lintegral_mul _ hw (hF.comp hg)).trans ?_
  exact lintegral_congr fun x => mul_comm _ _

theorem Sim.comp (h : Sim A B g S lam) (h' : Sim B C k (g '' S) mu) (hg : Measurable g) :
    Sim A C (k ∘ g) S (fun x => mu (g x) * lam x) := by
  refine ⟨(h'.meas.comp hg).mul h.meas, fun x hx => mul_ne_zero (h'.pos _ ⟨x, hx, rfl⟩) (h.pos x hx),
    fun x hx => ENNReal.mul_ne_top (h'.fin _ ⟨x, hx, rfl⟩) (h.fin x hx), fun E hE hm => ?_,
    fun E hE hm => ?_, fun E hE hm => ?_⟩
  · rw [image_comp]; exact h'.img _ (image_mono hE) (h.img E hE hm)
  · rw [image_comp, h'.len _ (image_mono hE) (h.img E hE hm)]
    exact change h.meas hg hm (fun D hD => h.len D (hD.trans hE)) h'.meas
  · rw [image_comp, h'.area _ (image_mono hE) (h.img E hE hm),
      change (h.meas.pow_const 2) hg hm (fun D hD => h.area D (hD.trans hE)) (h'.meas.pow_const 2)]
    exact lintegral_congr fun x => (mul_pow _ _ 2).symm

theorem Sim.of_chart {A : Measure X} {B : Measure Y} {S : Set X} {T : Set Y} (c : P30.ConfChart A B S T) :
    Sim A B c.g S c.lam := by
  have hi : ∀ E ⊆ S, c.g '' E = T ∩ c.h ⁻¹' E := by
    intro E hE; ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨c.gmem x (hE hx), by rw [mem_preimage, c.hgx x (hE hx)]; exact hx⟩
    · rintro ⟨hy, hx⟩; exact ⟨c.h y, hx, c.ghy y hy⟩
  have hm : ∀ E ⊆ S, MeasurableSet E → MeasurableSet (c.g '' E) := fun E hE h => by
    rw [hi E hE]; exact c.hT.inter (c.hh h)
  have key : ∀ (ν : Measure Y) (μ : Measure X) (w : X → ℝ≥0∞),
      (∀ F : Y → ℝ≥0∞, Measurable F → ∫⁻ y in T, F y ∂ν = ∫⁻ x in S, F (c.g x) * w x ∂μ) →
      ∀ E ⊆ S, MeasurableSet E → ν (c.g '' E) = ∫⁻ x in E, w x ∂μ := by
    intro ν μ w h E hE hE'
    have h1 := h ((c.g '' E).indicator 1) (measurable_one.indicator (hm E hE hE'))
    rw [lintegral_indicator_one (hm E hE hE'), Measure.restrict_apply (hm E hE hE'),
      inter_eq_left.2 (by rw [hi E hE]; exact inter_subset_left)] at h1
    rw [h1]
    have h2 : ∀ x ∈ S, (c.g '' E).indicator (1 : Y → ℝ≥0∞) (c.g x) * w x = E.indicator w x := by
      intro x hx
      by_cases hxE : x ∈ E
      · rw [indicator_of_mem (mem_image_of_mem c.g hxE), indicator_of_mem hxE, Pi.one_apply, one_mul]
      · have hn : c.g x ∉ c.g '' E := by
          rintro ⟨x', hx', he⟩
          exact hxE (by rw [← c.hgx x hx, ← he, c.hgx x' (hE hx')]; exact hx')
        rw [indicator_of_notMem hn, indicator_of_notMem hxE, zero_mul]
    rw [setLIntegral_congr_fun c.hS h2, lintegral_indicator hE',
      Measure.restrict_restrict hE', inter_eq_left.2 hE]
  exact ⟨c.hlam, c.pos, c.fin, hm, key _ _ _ c.len, key _ _ _ c.area⟩

/-- Countable gluing. -/
theorem Sim.glue {V : ℕ → Set X} (hV : ∀ n, MeasurableSet (V n))
    (hc : S ⊆ ⋃ n, V n) (hi : InjOn g S) (h : ∀ n, ∃ l, Sim A B g (S ∩ V n) l) :
    ∃ l, Sim A B g S l := by
  classical
  choose l hl using h
  let W : ℕ → Set X := disjointed V
  have hW : ∀ n, MeasurableSet (W n) := fun n => MeasurableSet.disjointed hV n
  have hd : Pairwise (Function.onFun Disjoint W) := disjoint_disjointed V
  let L : X → ℝ≥0∞ := fun x => ∑' n, (W n).indicator (l n) x
  have hL : ∀ n, ∀ x ∈ W n, L x = l n x := by
    intro n x hx
    refine (tsum_eq_single n fun m hm => ?_).trans (indicator_of_mem hx _)
    exact indicator_of_notMem (fun h' => disjoint_left.1 (hd hm) h' hx) _
  have hW' : ∀ x ∈ S, ∃ n, x ∈ W n := fun x hx => by
    have := hc hx; rw [← iUnion_disjointed] at this; exact mem_iUnion.1 this
  have hsub : ∀ n, S ∩ W n ⊆ S ∩ V n := fun n => inter_subset_inter_right _ (disjointed_subset V n)
  have hu : ∀ E ⊆ S, E = ⋃ n, E ∩ W n := fun E hE => by
    rw [← inter_iUnion, eq_comm, inter_eq_left]
    intro x hx; exact mem_iUnion.2 (hW' x (hE hx))
  have himg : ∀ E ⊆ S, MeasurableSet E → ∀ n, MeasurableSet (g '' (E ∩ W n)) := fun E hE hm n =>
    (hl n).img _ ((inter_subset_inter_left _ hE).trans (hsub n)) (hm.inter (hW n))
  have hdi : ∀ E ⊆ S, Pairwise (Function.onFun Disjoint fun n => g '' (E ∩ W n)) := by
    intro E hE m n hmn
    refine disjoint_left.2 ?_
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, e⟩
    have := hi (hE hb.1) (hE ha.1) e
    exact disjoint_left.1 (hd hmn) ha.2 (this ▸ hb.2)
  have sum : ∀ (ν : Measure Y) (μ : Measure X) (p : ℝ≥0∞ → ℝ≥0∞),
      (∀ n, ∀ E ⊆ S ∩ V n, MeasurableSet E → ν (g '' E) = ∫⁻ x in E, p (l n x) ∂μ) →
      ∀ E ⊆ S, MeasurableSet E → ν (g '' E) = ∫⁻ x in E, p (L x) ∂μ := by
    intro ν μ p h E hE hm
    conv_lhs => rw [hu E hE, image_iUnion, measure_iUnion (hdi E hE) (himg E hE hm)]
    conv_rhs => rw [hu E hE]
    rw [lintegral_iUnion (fun n => hm.inter (hW n)) (fun m n hmn =>
      (hd hmn).mono inter_subset_right inter_subset_right)]
    refine tsum_congr fun n => ?_
    rw [h n _ ((inter_subset_inter_left _ hE).trans (hsub n)) (hm.inter (hW n))]
    exact setLIntegral_congr_fun (hm.inter (hW n)) fun x hx => by simp only [hL n x hx.2]
  refine ⟨L, ?_, fun x hx => ?_, fun x hx => ?_, fun E hE hm => ?_, ?_, ?_⟩
  · exact Measurable.tsum fun n => (hl n).meas.indicator (hW n)
  · obtain ⟨n, hn⟩ := hW' x hx; rw [hL n x hn]; exact (hl n).pos x (hsub n ⟨hx, hn⟩)
  · obtain ⟨n, hn⟩ := hW' x hx; rw [hL n x hn]; exact (hl n).fin x (hsub n ⟨hx, hn⟩)
  · rw [hu E hE, image_iUnion]; exact MeasurableSet.iUnion (himg E hE hm)
  · exact sum _ _ id fun n => (hl n).len
  · exact sum _ _ (· ^ 2) fun n => (hl n).area

omit [MetricSpace X] [BorelSpace X] in
theorem cnt_null {μ : Measure X} (h : ∀ x, μ {x} = 0) {D : Set X} (hD : D.Countable) : μ D = 0 := by
  rw [← biUnion_of_singleton D]
  exact (measure_biUnion_null_iff hD).2 fun x _ => h x

/-- Local form: near every point off a countable set of area zero. -/
theorem Sim.of_local [SecondCountableTopology X] {D : Set X} (hD : D.Countable)
    (hA : ∀ x, A {x} = 0) (hB : ∀ y, B {y} = 0) (hi : InjOn g S)
    (h : ∀ x ∈ S \ D, ∃ V, IsOpen V ∧ x ∈ V ∧ ∃ l, Sim A B g (S ∩ V) l) :
    ∃ l, Sim A B g S l := by
  classical
  have hnull : ∃ l, Sim A B g (S ∩ D) l := by
    refine ⟨fun _ => 1, measurable_const, fun _ _ => one_ne_zero, fun _ _ => ENNReal.one_ne_top,
      fun E hE _ => ((hD.mono (hE.trans inter_subset_right)).image g).measurableSet,
      fun E hE _ => ?_, fun E hE _ => ?_⟩
    · have hE' := hD.mono (hE.trans inter_subset_right)
      rw [P30.hausdorff_countable (hE'.image g), setLIntegral_measure_zero _ _
        (P30.hausdorff_countable hE')]
    · have hE' := hD.mono (hE.trans inter_subset_right)
      rw [cnt_null hB (hE'.image g), setLIntegral_measure_zero _ _ (cnt_null hA hE')]
  have h' : ∀ x, ∃ V, IsOpen V ∧ (x ∈ S \ D → x ∈ V) ∧ ∃ l, Sim A B g (S ∩ V) l := by
    intro x
    by_cases hx : x ∈ S \ D
    · obtain ⟨V, h1, h2, h3⟩ := h x hx; exact ⟨V, h1, fun _ => h2, h3⟩
    · refine ⟨∅, isOpen_empty, fun h => absurd h hx, ?_⟩
      obtain ⟨l, hl⟩ := hnull; exact ⟨l, hl.mono (by simp)⟩
  choose V hV hxV hs using h'
  obtain ⟨t, htc, ht⟩ := TopologicalSpace.isOpen_iUnion_countable V hV
  obtain ⟨u, hu⟩ : ∃ u : ℕ → Option X, t ⊆ {x | some x ∈ range u} := by
    rcases t.eq_empty_or_nonempty with rfl | hne
    · exact ⟨fun _ => none, empty_subset _⟩
    · obtain ⟨u, rfl⟩ := htc.exists_eq_range hne
      exact ⟨fun n => some (u n), by rintro _ ⟨n, rfl⟩; exact ⟨n, rfl⟩⟩
  let W : ℕ → Set X := fun n => match n with
    | 0 => D
    | n + 1 => match u n with
      | none => ∅
      | some x => V x
  refine Sim.glue (V := W) (fun n => ?_) (fun x hx => ?_) hi fun n => ?_
  · rcases n with _ | n
    · exact hD.measurableSet
    · change MeasurableSet (match u n with | none => ∅ | some x => V x)
      cases u n
      · exact MeasurableSet.empty
      · exact (hV _).measurableSet
  · by_cases hxD : x ∈ D
    · exact mem_iUnion.2 ⟨0, hxD⟩
    · have h1 : x ∈ ⋃ i ∈ t, V i := by rw [ht]; exact mem_iUnion.2 ⟨x, hxV x ⟨hx, hxD⟩⟩
      obtain ⟨y, hy, h2⟩ := mem_iUnion₂.1 h1
      obtain ⟨n, hn⟩ := hu hy
      refine mem_iUnion.2 ⟨n + 1, ?_⟩
      change x ∈ (match u n with | none => ∅ | some x => V x)
      rw [hn]; exact h2
  · rcases n with _ | n
    · exact hnull
    · change ∃ l, Sim A B g (S ∩ (match u n with | none => ∅ | some x => V x)) l
      cases u n
      · obtain ⟨l, hl⟩ := hnull; exact ⟨l, hl.mono (by simp)⟩
      · exact hs _

/-- Back to a chart, for a map which is measurable and injective on `S`. -/
theorem Sim.chart [Nonempty X] (h : Sim A B g S lam) (hS : MeasurableSet S) (hi : InjOn g S)
    [Nonempty Y] (hg : ContinuousOn g S) :
    ∃ c : P30.ConfChart A B S (g '' S), ∀ x ∈ S, c.g x = g x := by
  classical
  obtain ⟨y0⟩ := ‹Nonempty Y›
  obtain ⟨x0⟩ := ‹Nonempty X›
  have hT := h.img S Subset.rfl hS
  have hgm : Measurable (S.piecewise g fun _ => y0) :=
    hg.measurable_piecewise continuousOn_const hS
  have he : ∀ x ∈ S, S.piecewise g (fun _ => y0) x = g x := fun x hx => piecewise_eq_of_mem _ _ _ hx
  have hii : ∀ E ⊆ S, S.piecewise g (fun _ => y0) '' E = g '' E := fun E hE =>
    image_congr fun x hx => he x (hE hx)
  have h2 := h.congr (g' := S.piecewise g fun _ => y0) fun x hx => (he x hx).symm
  refine ⟨{
    g := S.piecewise g fun _ => y0
    h := (g '' S).piecewise (Function.invFunOn g S) fun _ => x0
    lam := lam
    hg := hgm
    hh := ?_
    hlam := h.meas
    hS := hS
    hT := hT
    gmem := fun x hx => by rw [he x hx]; exact ⟨x, hx, rfl⟩
    hmem := by
      rintro _ ⟨x, hx, rfl⟩
      rw [piecewise_eq_of_mem _ _ _ (mem_image_of_mem g hx), hi.leftInvOn_invFunOn hx]; exact hx
    hgx := fun x hx => by
      rw [he x hx, piecewise_eq_of_mem _ _ _ (mem_image_of_mem g hx), hi.leftInvOn_invFunOn hx]
    ghy := by
      rintro _ ⟨x, hx, rfl⟩
      rw [piecewise_eq_of_mem (g '' S) _ _ (mem_image_of_mem g hx), hi.leftInvOn_invFunOn hx, he x hx]
    pos := h.pos
    fin := h.fin
    len := fun F hF => ?_
    area := fun F hF => ?_ }, he⟩
  · intro E hE
    have e : (g '' S).piecewise (Function.invFunOn g S) (fun _ => x0) ⁻¹' E =
        g '' (S ∩ E) ∪ ((g '' S)ᶜ ∩ {_y | x0 ∈ E}) := by
      ext y
      by_cases hy : y ∈ g '' S
      · rw [mem_preimage, piecewise_eq_of_mem _ _ _ hy]
        obtain ⟨x, hx, rfl⟩ := hy
        rw [hi.leftInvOn_invFunOn hx]
        constructor
        · intro h; exact Or.inl ⟨x, ⟨hx, h⟩, rfl⟩
        · rintro (⟨x', hx', e⟩ | h)
          · rw [← hi hx'.1 hx e]; exact hx'.2
          · exact absurd ⟨x, hx, rfl⟩ h.1
      · rw [mem_preimage, piecewise_eq_of_notMem _ _ _ hy]
        constructor
        · intro h; exact Or.inr ⟨hy, h⟩
        · rintro (⟨x', hx', rfl⟩ | h)
          · exact absurd ⟨x', hx'.1, rfl⟩ hy
          · exact h.2
    rw [e]
    exact (h.img _ inter_subset_left (hS.inter hE)).union (hT.compl.inter (MeasurableSet.const _))
  · have := change h2.meas hgm hS h2.len hF
    rwa [hii S Subset.rfl] at this
  · have := change (h2.meas.pow_const 2) hgm hS h2.area hF
    rwa [hii S Subset.rfl] at this

end General
end CriticalFK.P1315
