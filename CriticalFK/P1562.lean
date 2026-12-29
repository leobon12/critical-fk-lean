import CriticalFK.P1562Reach
import CriticalFK.P1457Law
import CriticalFK.P1160Small

/-! P1562: `P1295.Gap6`, a node of a continuation with perimeter zero has area zero. No estimate for areas
is needed. Outside of a small mass every node below the root repeats the path of a node of the primary tree at
one of finitely many addresses (`miss_small`), and all nodes of the limiting primary tree have positive
perimeter (`P1457.nodes_good`). So in the limit law only absent nodes have perimeter zero. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1562
open I01 P559 P1295

/-- Perimeter at time zero, read from the path; it is 0 at an absent node. -/
def start (v : Unit ⊕ S12.PrimaryNode) : ℝ := P967.nodePath v 0 0 + P967.nodePath v 0 1

theorem start_continuous : Continuous start := by
  have h : Continuous fun v => P967.nodePath v 0 := continuous_eval_zero.comp P967.nodePath_continuous
  have h' (i : Fin 2) : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z i :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
  exact ((h' 0).comp h).add ((h' 1).comp h)

theorem start_inr (v : S12.PrimaryNode) : start (.inr v) = nodePerim (.inr v) := rfl

section
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}

/-- All nodes of the limiting primary tree have positive perimeter. -/
theorem tree_pos (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hp : IsPrimaryExtraction p) : ∀ᵐ ω ∂p.law, ∀ a, 0 < start ((p.limit ω).tree a) := by
  filter_upwards [P1457.nodes_good h1 h3 hp] with ω hG a
  obtain ⟨v, hv⟩ := P1160.present_all hG a
  have h := P1160.perimeter_pos hG a
  unfold PrimaryLimit.perimeter PrimaryLimit.node at h
  rw [hv] at h ⊢
  exact h

theorem joint_pos (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hp : IsBlockExtraction p F L) (c : FiniteChartCode) (bound : ℕ) :
    ∀ᵐ x ∂limitChartJoint p L c bound, ∀ a, 0 < start (x.1 a) := by
  have := P551.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hs : MeasurableSet {x : BlockJoint c | ∀ a, 0 < start (x.1 a)} := by
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun a => measurableSet_lt measurable_const
      (start_continuous.measurable.comp ((measurable_pi_apply a).comp measurable_fst))
  refine (ae_map_iff (measurable_limitJointAt p F L hp c).aemeasurable hs).2 ?_
  exact ae_restrict_of_ae (Measure.quasiMeasurePreserving_fst.ae (tree_pos h1 h3 hp.1.1))

/-- One bound of the marks, one entry and one address. -/
theorem start_null (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    (hp : IsBlockExtraction p F L) (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks) (bound i : ℕ)
    {a : S12.Address} (ha : a ≠ []) : ∀ᵐ x ∂limitChartJoint p L c bound,
      continuation c b i x a ≠ .inl () → 0 < start (continuation c b i x a) := by
  have hm : ∀ j, Measurable (finiteJointAt p F c j) :=
    P1289.FiniteReaders_of P967.readout_borel P967.cut_borel P505.FiniteFanRealization_of Ω p F L hp c hc
  have hcont : Continuous fun x : BlockJoint c => start (continuation c b i x a) :=
    start_continuous.comp continuous_cont
  have htree (e : S12.Address) : Continuous fun x : BlockJoint c => start (x.1 e) :=
    start_continuous.comp ((continuous_apply e).comp continuous_fst)
  let N : Set (BlockJoint c) :=
    {x | (continuation c b i x a ≠ .inl () ∧ start (continuation c b i x a) ≤ 0) ∧ ∀ e, 0 < start (x.1 e)}
  have key : limitChartJoint p L c bound N = 0 := by
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
    rw [zero_add]
    obtain ⟨E, hE⟩ := miss_small h1 h3 hp.1 hm b bound i ha (η := ε) (by exact_mod_cast hε)
    let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hδ : ∀ n, 0 < δ n := fun n => by positivity
    let U : ℕ → Set (BlockJoint c) := fun n =>
      ({x | continuation c b i x a ≠ .inl ()} ∩ {x | start (continuation c b i x a) < δ n}) ∩
        ⋂ e ∈ E, {x | δ n < start (x.1 e)}
    have hU : ∀ n, IsOpen (U n) := fun n =>
      ((present_open.preimage continuous_cont).inter (isOpen_lt hcont continuous_const)).inter
      (isOpen_biInter_finset fun e _ => isOpen_lt continuous_const (htree e))
    have hle : ∀ n, limitChartJoint p L c bound (U n) ≤ ε := by
      intro n
      refine joint_open_le hp hm bound (hU n) ENNReal.coe_ne_top (hE.mono fun j hj => ?_)
      refine (measure_mono ?_).trans hj
      rintro z ⟨⟨h4, h5⟩, h6⟩
      refine ⟨h4, fun e he hr => ?_⟩
      have h5 : start (continuation c b i (finiteJointAt p F c j z) a) < δ n := h5
      have h6 : δ n < start ((finiteJointAt p F c j z).1 e) := mem_iInter₂.1 h6 e he
      unfold start at h5 h6
      rw [hr] at h5
      exact lt_asymm h5 h6
    let V : ℕ → Set (BlockJoint c) := fun n => N ∩ ⋂ e ∈ E, {x | δ n < start (x.1 e)}
    have hV : Monotone V := by
      intro n n' hn x hx
      refine ⟨hx.1, mem_iInter₂.2 fun e he => ?_⟩
      have h4 : δ n < start (x.1 e) := mem_iInter₂.1 hx.2 e he
      refine lt_of_le_of_lt ?_ h4
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
    have hVU : ∀ n, V n ⊆ U n := fun n x hx => ⟨⟨hx.1.1.1, lt_of_le_of_lt hx.1.1.2 (hδ n)⟩, hx.2⟩
    calc _ ≤ limitChartJoint p L c bound (⋃ n, V n) := by
          refine measure_mono fun x hx => ?_
          have h4 : ∀ e ∈ E, ∀ᶠ n : ℕ in atTop, δ n < start (x.1 e) := fun e _ =>
            tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (hx.2 e))
          obtain ⟨n, hn⟩ := ((Finset.eventually_all E).2 h4).exists
          exact mem_iUnion.2 ⟨n, hx, mem_iInter₂.2 hn⟩
      _ = ⨆ n, limitChartJoint p L c bound (V n) := hV.measure_iUnion
      _ ≤ ε := iSup_le fun n => (measure_mono (hVU n)).trans (hle n)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 key, joint_pos h1 h3 hp c bound] with x hx hpos hne
  by_contra hn
  exact hx ⟨⟨hne, not_lt.1 hn⟩, hpos⟩
end

/-- In the limit a node below the root is absent or has positive perimeter (also for fresh entries). -/
theorem absent_or_pos (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem)
    {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {F : LocalReaders} {L : BlockLimits Ω}
    (hp : IsBlockExtraction p F L) (c : FiniteChartCode) (hc : c.Separable) (b : Fin c.blocks) :
    ∀ᵐ x ∂jointEnvelope p L c, ∀ i a, a ≠ [] →
      continuation c b i x a = .inl () ∨ 0 < nodePerim (continuation c b i x a) := by
  refine Measure.ae_sum_iff.2 fun bound => ae_all_iff.2 fun i => ae_all_iff.2 fun a => ae_all_iff.2 fun ha => ?_
  filter_upwards [start_null h1 h3 hp c hc b bound i ha] with x hx
  cases hv : continuation c b i x a with
  | inl u => exact .inl rfl
  | inr v => rw [hv, start_inr] at hx; exact .inr (hx (by simp))

/-- **The piece `Gap6` of the plan of P1295.** The premise `S09.P5_17` inside of it is not used. -/
theorem Gap6_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1295.Gap6 := by
  intro _ Ω _ p F L hp c hc b
  filter_upwards [absent_or_pos h1 h3 hp c hc b] with x hx i _ a ha hle
  rcases hx i a ha with h | h
  · rw [h]; rfl
  · exact absurd hle (not_le.2 h)

end CriticalFK.P1562

#print axioms CriticalFK.P1562.Gap6_of
