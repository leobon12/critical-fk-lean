import CriticalFK.P2036Facts
import CriticalFK.P1868Use

/-! P2036, part 2: the facts hold for almost every input. The sample space is arbitrary, so the facts must be measurable up to null sets (`core_null`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2036
open I01 P1153 P1374
open P594 (perimOf)
open P560 (sourceOf LabelFine)

theorem nd_measurable (a : S12.Address) : Measurable fun v : K13.Input => nd v a :=
  P661.nodePart_continuous.measurable.comp ((measurable_pi_apply a).comp measurable_fst)

theorem path_nd (a : S12.Address) : Measurable fun v : K13.Input => path (nd v a) := P661.path_measurable.comp (nd_measurable a)

theorem life_nd (a : S12.Address) : Measurable fun v : K13.Input => life (nd v a) := (nd_measurable a).snd.snd.snd.snd.fst

theorem G_nd (a : S12.Address) {Y : Type*} [MeasurableSpace Y] {f : Y → K13.Input} {t : Y → ℝ≥0} (hf : Measurable f) (ht : Measurable t) :
    Measurable fun y => G (path (nd (f y) a)) (t y) := P1311.G_measurable.comp (((path_nd a).comp hf).prodMk ht)

theorem perim_nd (a : S12.Address) : Measurable fun v : K13.Input => perimOf (v.1 a) :=
  P1311.start_measurable.comp ((measurable_pi_apply a).comp measurable_fst)

theorem source_nd (a : S12.Address) : Measurable fun v : K13.Input => sourceOf (v.1 a) :=
  (measurable_const.sumElim (measurable_snd.snd.snd.fst)).comp ((measurable_pi_apply a).comp measurable_fst)

/-- One side as a path of the raw type. -/
def rawSide (k : Fin 2) (w : S12.SidePath) : S07.RawPath :=
  ⟨fun t => (w t k, 0), by
    have h0 : Continuous (fun u : EuclideanSpace ℝ (Fin 2) => (u k, (0 : ℝ))) := by fun_prop
    refine ⟨fun t => h0.continuousAt.comp_continuousWithinAt (w.cadlag.1 t), fun t => ?_⟩
    obtain ⟨l, hl⟩ := w.cadlag.2 t
    exact ⟨_, (h0.tendsto l).comp hl⟩⟩

theorem jmp_measurable (k : Fin 2) : Measurable fun q : S12.SidePath × ℝ≥0 => jmp q.1 k q.2 := by
  have h1 : Measurable (rawSide k) :=
    (Measurable.of_eval fun t => (P661.eval_measurable t k).prodMk measurable_const).subtype_mk
  have h2 : Measurable fun q : S12.SidePath × ℝ≥0 => S07.sideJump ((0, rawSide k q.1) : S07.CornerPath) .left q.2 :=
    (P145.measurable_sideJump_joint .left).comp ((measurable_const.prodMk (h1.comp measurable_fst)).prodMk measurable_snd)
  exact h2

theorem null_ex {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} [SFinite μ] {P : X → Y → Prop}
    (h : MeasurableSet {q : X × Y | P q.1 q.2}) : NullMeasurableSet {x | ∃ y, P x y} μ := MoT.Pf.S18_N7m.nullMeasurableSet_proj μ h

theorem null_all {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} [SFinite μ] {P : X → Y → Prop}
    (h : MeasurableSet {q : X × Y | P q.1 q.2}) : NullMeasurableSet {x | ∀ y, P x y} μ := by
  have e : {x | ∀ y, P x y} = {x | ∃ y, ¬ P x y}ᶜ := by ext x; simp
  rw [e]; exact (null_ex (P := fun x y => ¬ P x y) h.compl).compl

theorem null_iall {X ι : Type*} [MeasurableSpace X] [Countable ι] {μ : Measure X} {P : ι → X → Prop} (h : ∀ i, NullMeasurableSet {x | P i x} μ) :
    NullMeasurableSet {x | ∀ i, P i x} μ := by
  rw [ofPred_forall]; exact .iInter h

theorem null_iex {X ι : Type*} [MeasurableSpace X] [Countable ι] {μ : Measure X} {P : ι → X → Prop} (h : ∀ i, NullMeasurableSet {x | P i x} μ) :
    NullMeasurableSet {x | ∃ i, P i x} μ := by
  rw [ofPred_exists]; exact .iUnion h

theorem null_const {X : Type*} [MeasurableSpace X] {μ : Measure X} {c : Prop} {P : X → Prop} (h : c → NullMeasurableSet {x | P x} μ) :
    NullMeasurableSet {x | c → P x} μ := by
  by_cases hc : c
  · simpa [hc] using h hc
  · simp [hc]

theorem placed_measurable (a : S12.Address) {Y : Type*} [MeasurableSpace Y] {f : Y → K13.Input} {z : Y → ST1.Sphere} (hf : Measurable f)
    (hz : Measurable z) : MeasurableSet {y | z y ∈ K13.placed (f y) a} := by
  have e : {y | z y ∈ K13.placed (f y) a} = ⋂ i : ℕ, {y | z y ∈ K13.ballUnion i}ᶜ ∪ {y | (f y).2.2 a i = true} := by
    ext y
    simp only [K13.placed, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [e]
  refine .iInter fun i => .union (hz ?_).compl ?_
  · change MeasurableSet (I01.region _ 0)
    exact (isOpen_biUnion fun v _ => Metric.isOpen_ball).measurableSet
  · exact ((measurable_pi_apply i).comp ((measurable_pi_apply a).comp hf.snd.snd)) (measurableSet_singleton true)

/-- **The facts are measurable up to null sets.** -/
theorem core_null (μ : Measure K13.Input) [SFinite μ] : NullMeasurableSet {v | Core v} μ := by
  have mG := fun a => G_nd a (Y := K13.Input × ℝ≥0) measurable_fst measurable_snd
  have mP : ∀ a, Measurable fun q : K13.Input × ℝ≥0 => perimOf (q.1.1 a) := fun a => (perim_nd a).comp measurable_fst
  have m0 : ∀ a, MeasurableSet {q : K13.Input × ℝ≥0 | G (path (nd q.1 a)) q.2 ≠ 0} := fun a => (measurableSet_eq_fun (mG a) measurable_const).compl
  have c1 : NullMeasurableSet {v : K13.Input | ∀ a, v.1 a = .inr (nd v a)} μ := null_iall fun a => MeasurableSet.nullMeasurableSet (by
    have e : {v : K13.Input | v.1 a = .inr (nd v a)} = (fun v : K13.Input => v.1 a) ⁻¹' range Sum.inr := by
      ext v
      constructor
      · exact fun h => ⟨_, h.symm⟩
      · rintro ⟨p, hp⟩
        change v.1 a = _
        unfold nd
        rw [← show _ = v.1 a from hp]; rfl
    rw [e]
    exact ((measurable_pi_apply a).comp measurable_fst) measurableSet_range_inr)
  have c2 : NullMeasurableSet {v : K13.Input | ∀ a, life (nd v a) ≠ ⊤} μ := null_iall fun a =>
    ((measurableSet_eq_fun (life_nd a) measurable_const).compl).nullMeasurableSet
  have c3 : ∀ a, NullMeasurableSet {v : K13.Input | sourceOf (v.1 a) ≠ 0} μ := fun a =>
    (measurableSet_eq_fun (source_nd a) measurable_const).compl.nullMeasurableSet
  have c5 : NullMeasurableSet {v : K13.Input | ∀ a τ, G (path (nd v a)) τ ≠ 0 → (τ : ℝ≥0∞) < life (nd v a)} μ := null_iall fun a => null_all <| by
    simp only [imp_iff_not_or]
    exact (m0 a).compl.union (measurableSet_lt measurable_snd.coe_nnreal_ennreal ((life_nd a).comp measurable_fst))
  have c6 : NullMeasurableSet {v : K13.Input | ∀ a (s : ℝ≥0 × ℝ≥0), G (path (nd v a)) s.1 ≠ 0 → |G (path (nd v a)) s.1| = |G (path (nd v a)) s.2| →
      s.1 = s.2} μ := null_iall fun a => null_all <| by
    have h1 := G_nd a (Y := K13.Input × (ℝ≥0 × ℝ≥0)) measurable_fst measurable_snd.fst
    have h2 := G_nd a (Y := K13.Input × (ℝ≥0 × ℝ≥0)) measurable_fst measurable_snd.snd
    simp only [imp_iff_not_or]
    exact (measurableSet_eq_fun h1 measurable_const).compl.compl.union ((measurableSet_eq_fun h1.abs h2.abs).compl.union
      (measurableSet_eq_fun measurable_snd.fst measurable_snd.snd))
  have c7 : NullMeasurableSet {v : K13.Input | ∀ a (q r : ℚ), 0 ≤ q → q < r → ENNReal.ofReal r ≤ life (nd v a) →
      ∃ σ : ℝ≥0, ((q : ℝ) < σ ∧ (σ : ℝ) < r) ∧ G (path (nd v a)) σ ≠ 0} μ :=
    null_iall fun a => null_iall fun q => null_iall fun r => null_const fun _ => null_const fun _ => by
      simp only [imp_iff_not_or]
      refine .union (measurableSet_le measurable_const (life_nd a)).compl.nullMeasurableSet (null_ex ?_)
      exact ((measurableSet_lt measurable_const measurable_snd.coe_nnreal_real).inter
        (measurableSet_lt measurable_snd.coe_nnreal_real measurable_const)).inter (m0 a)
  have c8 : NullMeasurableSet {v : K13.Input | ∀ a k, perimOf (v.1 (P873.child a (k + 1))) < perimOf (v.1 (P873.child a k))} μ :=
    null_iall fun a => null_iall fun k => (measurableSet_lt (perim_nd _) (perim_nd _)).nullMeasurableSet
  have c9 : NullMeasurableSet {v : K13.Input | ∀ a k, ∃ τ, G (path (nd v a)) τ ≠ 0 ∧ perimOf (v.1 (P873.child a k)) = |G (path (nd v a)) τ|} μ :=
    null_iall fun a => null_iall fun k => null_ex ((m0 a).inter (measurableSet_eq_fun (mP _) (mG a).abs))
  have c10 : NullMeasurableSet {v : K13.Input | ∀ a τ, G (path (nd v a)) τ ≠ 0 → ∃ k, perimOf (v.1 (P873.child a k)) = |G (path (nd v a)) τ|} μ :=
    null_iall fun a => null_all <| by
      simp only [imp_iff_not_or]
      have e : {q : K13.Input × ℝ≥0 | ∃ k, perimOf (q.1.1 (P873.child a k)) = |G (path (nd q.1 a)) q.2|} =
          ⋃ k, {q | perimOf (q.1.1 (P873.child a k)) = |G (path (nd q.1 a)) q.2|} := ofPred_exists _
      exact (m0 a).compl.union (by
        change MeasurableSet {q : K13.Input × ℝ≥0 | ∃ k, perimOf (q.1.1 (P873.child a k)) = |G (path (nd q.1 a)) q.2|}
        rw [e]; exact .iUnion fun k => measurableSet_eq_fun (mP _) (mG a).abs)
  have c11 : NullMeasurableSet {v : K13.Input | ∀ a k τ, (nd v (P873.child a k)).2.1 = true → G (path (nd v a)) τ ≠ 0 →
      perimOf (v.1 (P873.child a k)) = |G (path (nd v a)) τ| → jmp (path (nd v a)) (restIx (nd v (P873.child a k)).2.2.1) τ = 0} μ :=
    null_iall fun a => null_iall fun k => null_all <| by
      have h1 : Measurable fun q : K13.Input × ℝ≥0 => (nd q.1 (P873.child a k)).2.1 := ((nd_measurable _).comp measurable_fst).snd.fst
      have h2 : Measurable fun q : K13.Input × ℝ≥0 => (nd q.1 (P873.child a k)).2.2.1 := ((nd_measurable _).comp measurable_fst).snd.snd.fst
      have h3 : ∀ i, MeasurableSet {q : K13.Input × ℝ≥0 | jmp (path (nd q.1 a)) i q.2 = 0} := fun i =>
        measurableSet_eq_fun ((jmp_measurable i).comp (((path_nd a).comp measurable_fst).prodMk measurable_snd)) measurable_const
      have h4 : MeasurableSet {q : K13.Input × ℝ≥0 | jmp (path (nd q.1 a)) (restIx (nd q.1 (P873.child a k)).2.2.1) q.2 = 0} := by
        have e : {q : K13.Input × ℝ≥0 | jmp (path (nd q.1 a)) (restIx (nd q.1 (P873.child a k)).2.2.1) q.2 = 0} =
            ({q | (nd q.1 (P873.child a k)).2.2.1 = true} ∩ {q | jmp (path (nd q.1 a)) (restIx true) q.2 = 0}) ∪
            ({q | (nd q.1 (P873.child a k)).2.2.1 = false} ∩ {q | jmp (path (nd q.1 a)) (restIx false) q.2 = 0}) := by
          ext q
          simp only [mem_ofPred_eq, mem_union, mem_inter_iff]
          cases (nd q.1 (P873.child a k)).2.2.1 <;> simp
        rw [e]
        exact ((h2 (measurableSet_singleton true)).inter (h3 _)).union ((h2 (measurableSet_singleton false)).inter (h3 _))
      simp only [imp_iff_not_or]
      exact (h1 (measurableSet_singleton true)).compl.union ((m0 a).compl.union ((measurableSet_eq_fun (mP _) (mG a).abs).compl.union h4))
  have c12 : NullMeasurableSet {v : K13.Input | ∀ ε : ℚ, 0 < ε → ∃ A : Finset S12.Address, ∀ a, a ∉ A → ∀ z : ST1.Sphere × ST1.Sphere,
      z.1 ∈ K13.placed v a → z.2 ∈ K13.placed v a → dist z.1 z.2 ≤ ε} μ :=
    null_iall fun ε => null_const fun _ => null_iex fun A => null_iall fun a => null_const fun _ => null_all <| by
      simp only [imp_iff_not_or]
      exact (placed_measurable a measurable_fst measurable_snd.fst).compl.union ((placed_measurable a measurable_fst measurable_snd.snd).compl.union
        (measurableSet_le (measurable_snd.fst.dist measurable_snd.snd) measurable_const))
  refine (c1.inter (c2.inter ((c3 []).inter ((c3 [0]).inter (c5.inter (c6.inter (c7.inter (c8.inter (c9.inter (c10.inter (c11.inter c12))))))))))).congr
    (Filter.EventuallyEq.of_eq ?_)
  ext v
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩
    exact ⟨a1, a2, a3, a4, a5, fun a s t => a6 a (s, t), a7, a8, a9, a10, a11, a12⟩
  · intro h
    exact ⟨h.node, h.top, h.blue, h.red, h.last, fun a s => h.ties a s.1 s.2, h.dense, h.anti, h.kid, h.jump, h.still, h.mesh⟩

/-- **Almost every input has the facts**, for surfaces of every kind. -/
theorem facts_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {Ω : Type} [MeasurableSpace Ω]
    {x : RawSurfaceData Ω} (hx : IsSurface κ x) : ∀ᵐ v ∂I01.inputLaw x, TreeFacts v := by
  obtain ⟨ip, hm⟩ := K13.surface_input hx
  obtain ⟨D, mD, hD, aD⟩ := P1691.Gap2_of h1 h3 Ω x.primary (P1621.kind_of_surface hx)
  have e : I01.inputLaw x = x.primary.law.map (hm.mk _) := Measure.map_congr hm.ae_eq_mk
  have : IsProbabilityMeasure (x.primary.law.map (hm.mk _)) := (Measure.isProbabilityMeasure_map_iff hm.measurable_mk.aemeasurable).2 ip
  have hn : NullMeasurableSet ({v | Core v} ∩ {v : K13.Input | v.1 ∈ D}) (x.primary.law.map (hm.mk _)) :=
    (core_null _).inter (measurable_fst mD).nullMeasurableSet
  have h : ∀ᵐ v ∂I01.inputLaw x, v ∈ {v | Core v} ∩ {v : K13.Input | v.1 ∈ D} := by
    rw [e]
    refine P662.ae_map_of_null hm.measurable_mk hn ?_
    filter_upwards [hm.ae_eq_mk, facts_sample h1 h3 hx, aD] with ω a1 a2 a3
    rw [← a1]
    exact ⟨a2.toCore, a3⟩
  exact h.mono fun v hv => ⟨hv.1, (hD _ hv.2).labels⟩

end CriticalFK.P2036
#print axioms CriticalFK.P2036.facts_ae
