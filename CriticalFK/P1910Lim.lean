import CriticalFK.P1910Law
import CriticalFK.P874Reserve
import CriticalFK.P1311Law

/-! P1910: what the labels of an extraction give at one sample: perimeter, sign, source and the nodes above an address converge. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal Classical BoundedContinuousFunction
namespace CriticalFK.P1910
open I01

def srcOf (v : Unit ⊕ S12.PrimaryNode) : ℝ := Sum.elim (fun _ => 0) (fun v : S12.PrimaryNode => v.2.2.2.1) v
def posOf (v : Unit ⊕ S12.PrimaryNode) : Bool := Sum.elim (fun _ => false) (fun v : S12.PrimaryNode => v.2.1) v

theorem srcOf_continuous : Continuous srcOf := by
  have : Continuous fun v : S12.PrimaryNode => v.2.2.2.1 := by fun_prop
  exact continuous_const.sumElim this

theorem posOf_continuous : Continuous posOf := by
  have : Continuous fun v : S12.PrimaryNode => v.2.1 := by fun_prop
  exact continuous_const.sumElim this

theorem srcOf_measurable : Measurable srcOf := by
  have : Measurable fun v : S12.PrimaryNode => v.2.2.2.1 := by fun_prop
  exact measurable_const.sumElim this

theorem posOf_measurable : Measurable posOf := by
  have : Measurable fun v : S12.PrimaryNode => v.2.1 := by fun_prop
  exact measurable_const.sumElim this

theorem past_space : BorelSpace Past ∧ HasOuterApproxClosed Past := by
  obtain ⟨a1, a2⟩ := P661.borel_node
  have a3 : BorelSpace (Unit ⊕ S12.PrimaryNode) := P661.sum_borel
  have a4 : SecondCountableTopology (Unit ⊕ S12.PrimaryNode) := instSecondCountableTopologySum
  have a5 : PseudoMetrizableSpace (Unit ⊕ S12.PrimaryNode) := by
    let _ := metrizableSpaceMetric S12.PrimaryNode
    let _ : MetricSpace (Unit ⊕ S12.PrimaryNode) := Metric.metricSpaceSum
    infer_instance
  have b1 : BorelSpace (ℕ → Unit ⊕ S12.PrimaryNode) := Pi.borelSpace
  have b2 : PseudoMetrizableSpace Past := inferInstance
  refine ⟨inferInstance, ?_⟩
  let _ := pseudoMetrizableSpacePseudoMetric Past
  infer_instance

/-- The source coordinate of a finite node. -/
theorem src_fin (z : PalmSample) (P U : ℝ) (a : S12.Address) {c} (h : finiteCaller z a = some c) :
    srcOf (finitePrimary z P U a) = if c.fresh ∧ 0 < c.disk.filling.1 then sourceSeed z.2.1.2 c.disk.key else 0 := by
  simp only [srcOf, finitePrimary, h, Sum.elim_inr, callerNode]

theorem src_born {z : PalmSample} {a : S12.Address} {K : List ℕ} (h : Born a K z) (P U : ℝ) : srcOf (finitePrimary z P U a) = sourceSeed z.2.1.2 K := by
  obtain ⟨c, h1, h2, h3, h4⟩ := h
  rw [src_fin z P U a h1, ite_eq_left ⟨h2, h3⟩, h4]

theorem src_off {z : PalmSample} {a : S12.Address} (h : ¬ ∃ K, Born a K z) (P U : ℝ) : srcOf (finitePrimary z P U a) = 0 := by
  cases hc : finiteCaller z a with
  | none => simp only [srcOf, finitePrimary, hc, Sum.elim_inl]
  | some c =>
    rw [src_fin z P U a hc]
    exact ite_eq_right fun h1 => h ⟨_, c, hc, h1.1, h1.2, rfl⟩

theorem sign_fin (z : PalmSample) (P U : ℝ) (a : S12.Address) : signOf a z = posOf (finitePrimary z P U a) := by
  unfold signOf posOf finitePrimary
  cases finiteCaller z a <;> rfl

theorem no_node {z : PalmSample} {P U : ℝ} {a : S12.Address} (h : finitePrimary z P U a ∈ range (Sum.inl : Unit → Unit ⊕ S12.PrimaryNode)) :
    finiteCaller z a = none := by
  unfold finitePrimary at h
  cases hc : finiteCaller z a with
  | none => rfl
  | some c => rw [hc] at h; obtain ⟨_, h⟩ := h; cases h

variable {Ω : Type} [MeasurableSpace Ω] {x : PrimaryData Ω}

/-- The past in the limit, without the inherited rim. -/
def limPast (x : PrimaryData Ω) (a : S12.Address) (ω : Ω) : Past :=
  (fun j => if j < a.length then (x.limit ω).tree (a.take j) else .inl (), (x.limit ω).perimeter a, (x.limit ω).positive a)

theorem positive_eq (z : PrimaryLimit) (a : S12.Address) : z.positive a = posOf (z.tree a) := P1641.positive_eq z a

theorem limPast_measurable (hT : Measurable fun ω => (x.limit ω).tree) (a : S12.Address) : Measurable (limPast x a) := by
  have hn : ∀ b, Measurable fun ω => (x.limit ω).tree b := fun b => (measurable_pi_apply b).comp hT
  refine Measurable.prodMk (measurable_pi_iff.2 fun j => ?_) (Measurable.prodMk ?_ ?_)
  · by_cases hj : j < a.length
    · simp only [hj, ite_true]; exact hn _
    · simp only [hj, ite_false]; exact measurable_const
  · simp only [P1641.perimeter_eq]
    have h : Measurable fun v : S12.PrimaryNode => v.2.2.2.2.2.2.1 := by fun_prop
    exact (measurable_const.sumElim (((P661.coord_measurable 0 0).comp h).add ((P661.coord_measurable 0 1).comp h))).comp (hn a)
  · simp only [positive_eq]
    exact posOf_measurable.comp (hn a)

variable {ω : Ω} (hP : Tendsto x.scale atTop atTop)
  (hl : ∀ a, Tendsto (fun j => finitePrimary (x.finite j ω) (x.scale j) (pairAreaUnit (x.scale j)) a) atTop (𝓝 ((x.limit ω).tree a)))
include hP hl

theorem past_lim (a : S12.Address) : Tendsto (fun j => finPast (x.scale j) a (x.finite j ω)) atTop (𝓝 (limPast x a ω)) := by
  refine (tendsto_pi_nhds.2 fun j => ?_).prodMk_nhds (Tendsto.prodMk_nhds ?_ ?_)
  · by_cases hj : j < a.length
    · simp only [hj, ite_true]; exact hl _
    · simp only [hj, ite_false]; exact tendsto_const_nhds
  · cases ht : (x.limit ω).tree a with
    | inr v =>
      exact P874.length_limit hP ht (hl a) (.of_forall fun j c hc => by simp [perOf, hc])
    | inl u =>
      have h0 : (x.limit ω).perimeter a = 0 := by rw [P1641.perimeter_eq, ht]; rfl
      rw [h0]
      have h1 := (hl a).eventually_mem (isOpen_range_inl.mem_nhds (by rw [ht]; exact mem_range_self u))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h1] with j hj
      simp [perOf, no_node hj]
  · rw [positive_eq]
    refine ((posOf_continuous.tendsto _).comp (hl a)).congr fun j => ?_
    exact (sign_fin _ _ _ _).symm

omit hP in
theorem src_lim (a : S12.Address) :
    Tendsto (fun j => srcOf (finitePrimary (x.finite j ω) (x.scale j) (pairAreaUnit (x.scale j)) a)) atTop (𝓝 (srcOf ((x.limit ω).tree a))) :=
  (srcOf_continuous.tendsto _).comp (hl a)

omit hP in
/-- The root is positive. -/
theorem root_positive {v} (hv : (x.limit ω).tree [] = .inr v) : (x.limit ω).positive [] = true := by
  have h1 := (hl []).eventually_mem (isOpen_range_inr.mem_nhds (by rw [hv]; exact mem_range_self v))
  have h2 := (posOf_continuous.tendsto _).comp (hl [])
  rw [positive_eq]
  refine tendsto_nhds_unique h2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [h1] with j hj
  change true = posOf _
  rw [← sign_fin]
  cases hc : finiteCaller (x.finite j ω) [] with
  | none => unfold finitePrimary at hj; rw [hc] at hj; obtain ⟨_, hj⟩ := hj; cases hj
  | some c => simp [signOf, hc, finite_root hc]

/-- A positive disk with a boundary and with source 0 in the limit has a small seed at finite size. -/
theorem seed_small {a : S12.Address} (h1 : (x.limit ω).positive a = true) (h2 : 0 < (x.limit ω).perimeter a) (h3 : srcOf ((x.limit ω).tree a) = 0)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ j in atTop, ¬ P560.SeedGap (x.finite j ω) a δ := by
  have hp := past_lim hP hl a
  have a1 : Tendsto (fun j => perOf (x.scale j) a (x.finite j ω)) atTop (𝓝 ((x.limit ω).perimeter a)) := hp.snd_nhds.fst_nhds
  have a2 : Tendsto (fun j => signOf a (x.finite j ω)) atTop (𝓝 ((x.limit ω).positive a)) := hp.snd_nhds.snd_nhds
  have a3 := src_lim hl a
  rw [h1] at a2
  rw [h3] at a3
  filter_upwards [a1.eventually_const_lt h2, a2.eventually_mem ((isOpen_discrete ({true} : Set Bool)).mem_nhds rfl), a3.eventually_lt_const hδ]
    with j b1 b2 b3 hg
  cases hc : finiteCaller (x.finite j ω) a with
  | none => simp [perOf, hc] at b1
  | some c =>
    have c1 : c.positive = true := by simpa [signOf, hc] using b2
    have c2 := finite_positive hc c1
    have c3 : 0 < c.disk.filling.1 := by
      by_contra h
      have : c.disk.filling.1 = 0 := by omega
      simp [perOf, hc, this] at b1
    rw [src_fin _ _ _ _ hc, ite_eq_left ⟨c2, c3⟩] at b3
    exact absurd (hg c hc c2) (not_le.2 b3)

end CriticalFK.P1910
