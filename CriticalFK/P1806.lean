import CriticalFK.P1806Raw
import CriticalFK.P1806Law
import CriticalFK.P1691
import CriticalFK.P1695Defs

/-! P1806: **typical limit trees are fine, and just before a jump down no side is at a running minimum** (`P1695.FineTrees'`). -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1806
open S48 S07 I01 P1153 P1160 P560

/-- A null-measurable set which is almost sure for almost every law of a mixture is almost sure for the mixture. -/
theorem ae_bind {A B : Type*} [MeasurableSpace A] [MeasurableSpace B] {m : Measure A} {f : A → Measure B} (hf : AEMeasurable f m) {S : Set B}
    (hS : NullMeasurableSet S (m.bind f)) (h : ∀ᵐ a ∂m, ∀ᵐ b ∂f a, b ∈ S) : ∀ᵐ b ∂m.bind f, b ∈ S := by
  obtain ⟨T, hT, mT, eT⟩ := hS.exists_measurable_subset_ae_eq
  have h0 : m.bind f (S \ T) = 0 := (ae_le_set.1 eT.symm.le)
  obtain ⟨N, hN, mN, eN⟩ := exists_measurable_superset_of_null h0
  have h1 : ∀ᵐ a ∂m, f a N = 0 := by
    rw [Measure.bind_apply mN hf] at eN
    exact (lintegral_eq_zero_iff' ((Measure.measurable_coe mN).comp_aemeasurable hf)).1 eN
  have h2 : m.bind f (T ∪ N)ᶜ = 0 := by
    rw [Measure.bind_apply (mT.union mN).compl hf]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h, h1] with a h3 h4
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h3, measure_eq_zero_iff_ae_notMem.1 h4] with b h5 h6 h7
    exact h7 (.inl (by_contra fun h8 => h6 (hN ⟨h5, h8⟩)))
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2, measure_eq_zero_iff_ae_notMem.1 eN] with b h3 h4
  exact hT ((not_not.1 h3).resolve_right h4)

/-- The path of a typical step. -/
theorem split_low [IsProbabilityMeasure (uniformSplitLaw 1)] : ∀ᵐ v ∂uniformSplitLaw 1, Low v := by
  have hk : Measurable fun u : ℝ => cornerLaw (1 * u, 1 * (1 - u)) := (P165.measurable_cornerLaw P149.L5_1_of).comp (by fun_prop)
  refine ae_bind (S := {v | Low v}) hk.aemeasurable (low_null' (uniformSplitLaw 1)) ?_
  refine (ae_restrict_iff' measurableSet_Ioo).2 (.of_forall fun u hu => ?_)
  have hz : (1 * u, 1 * (1 - u)) ∈ F04.positiveQuadrant := ⟨by simpa using hu.1, by simpa using hu.2⟩
  exact corner_low P149.L5_1_of.1 (P149.L5_1_of.2 _ hz).1

/-- All paths of a typical fan. -/
theorem fan_low {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z} [StandardBorelSpace Ω] [StandardBorelSpace Z]
    (h : IsFan Φ) : ∀ᵐ z ∂Φ.law, ∀ a, Low (Φ.path z a) := by
  have := P488.split_prob h.1
  have h1 := split_low
  rw [← (P488.path_law h.1).map_eq] at h1
  exact ae_all_iff.2 fun a => ae_of_ae_map (h.2.2.2.2.1 a).aemeasurable
    ((P660.node_law h a).ae_le (ae_of_ae_map h.1.2.2.1.aemeasurable h1))

/-- Change of the unit. -/
theorem Dip.scale {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {c : ℝ≥0} (hc : 0 < c) {l : ℝ} (hl : 0 < l) {τ : ℝ≥0} (hτ : 0 < τ) {y : ℝ≥0 → ℝ}
    (hy : IsCadlag y) (e : ∀ t, y t = l * x (c * t)) (h : Dip x (c * τ)) : Dip y τ := by
  have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hτ⟩
  have hm : Tendsto (fun t : ℝ≥0 => c * t) (𝓝[<] τ) (𝓝[<] (c * τ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun t : ℝ≥0 => c * t := by fun_prop
      exact (this.tendsto τ).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht using mul_lt_mul_of_pos_left ht hc
  have e1 : Function.leftLim y τ = l * Function.leftLim x (c * τ) :=
    tendsto_nhds_unique (hy.tendsto_nhdsLT_leftLim τ) ((((hx.tendsto_nhdsLT_leftLim (c * τ)).comp hm).const_mul l).congr fun t => (e t).symm)
  intro u hu
  obtain ⟨σ, h1, h2, h3⟩ := h (c * u) (mul_lt_mul_of_pos_left hu hc)
  have e2 : c * (c⁻¹ * σ) = σ := mul_inv_cancel_left₀ hc.ne' σ
  refine ⟨c⁻¹ * σ, ?_, ?_, ?_⟩
  · rw [← e2] at h1; exact lt_of_mul_lt_mul_left h1 zero_le
  · rw [← e2] at h2; exact lt_of_mul_lt_mul_left h2 zero_le
  · rw [e, e2, e1]; exact mul_lt_mul_of_pos_left h3 hl

theorem side_cadlag (w : S12.SidePath) (i : Fin 2) : IsCadlag fun r => w r i :=
  w.cadlag.continuous_comp (g := fun u : EuclideanSpace ℝ (Fin 2) => u i) (by fun_prop)

/-- The new clause at one node. -/
def NodeLow (e : ℝ × Part) : Prop := ∀ (i : Fin 2) (τ : ℝ≥0), G e.2.2.2 τ < 0 → Dip (fun r => e.2.2.2 r i) τ

theorem nodeLow_null (μ : Measure (ℝ × Part)) [SFinite μ] : NullMeasurableSet {e | NodeLow e} μ := by
  have e : {e | NodeLow e} = ⋂ i : Fin 2, {e : ℝ × Part | ∃ τ : ℝ≥0, (e, τ) ∈ {p : (ℝ × Part) × ℝ≥0 | G p.1.2.2.2 p.2 < 0 ∧
      ¬ Dip (fun r => p.1.2.2.2 r i) p.2}}ᶜ := by
    ext e
    simp only [NodeLow, mem_ofPred_eq, mem_iInter, mem_compl_iff, not_exists, not_and, not_not]
  rw [e]
  refine .iInter fun i => (MoT.Pf.S18_N7m.nullMeasurableSet_proj μ ?_).compl
  exact (measurableSet_lt (P1311.G_measurable.comp ((measurable_fst.snd.snd.snd).prodMk measurable_snd)) measurable_const).inter
    (dip_measurable (X := fun (e : ℝ × Part) r => e.2.2.2 r i) (fun t => (P661.eval_measurable t i).comp measurable_snd.snd.snd) fun e => side_cadlag _ i).compl

theorem limPath_low {v : CornerPath} (hv : CornerRegular v) (h : Low v) {l : ℝ} (hl : 0 < l) (i : Fin 2) {τ : ℝ≥0}
    (hτ : G (P661.limPath v l) τ < 0) : Dip (fun r => P661.limPath v l r i) τ := by
  obtain ⟨n, b, hn⟩ := P1379.jump_of_ne hv hτ.ne
  have hJ : IsJump v (Real.toNNReal l⁻¹ * τ, b) := ((P142.isJumpEnumeration.2 v).1 _).2 ⟨n, hn⟩
  have hc : 0 < Real.toNNReal l⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hl)
  have h0 : 0 < τ := pos_of_mul_pos_right (a := Real.toNNReal l⁻¹) hJ.1 zero_le
  obtain ⟨a, ha⟩ : ∃ a : Side, ∀ t, P661.limPath v l t i = l * sidePath v a (Real.toNNReal l⁻¹ * t) := by
    fin_cases i
    exacts [⟨.left, fun t => by rw [P661.limPath_apply]; rfl⟩, ⟨.right, fun t => by rw [P661.limPath_apply]; rfl⟩]
  exact (h _ hJ.1 hJ.2.1 b hJ.2.2 a).scale (P142.cadlag_side v a) hc hl h0 (side_cadlag _ i) ha

theorem fanAe_low : FanAe NodeLow := by
  intro Ω Z _ _ _ _ T Φ h
  have hp := h.2.2.2.1
  have hs : SFinite mixedLength := by unfold mixedLength S09.normalizedFinite; infer_instance
  have h1 : ∀ᵐ q ∂pairFanLaw Φ, ∀ s, ∀ a, Low (Φ.path (q.2 s) a) := ae_all_iff.2 fun s => Measure.quasiMeasurePreserving_snd.ae
    ((Measure.quasiMeasurePreserving_eval (μ := fun _ : Bool => Φ.law) s).ae (fan_low h))
  filter_upwards [P1376.typical_ae h, h1] with q hq h2 hr s a n d i τ hτ
  exact limPath_low ((hq.pair s).1.regular a) (h2 s a) (mul_pos hr (P660.size_pos (hq.pair s).2.1 a [])) i hτ

/-- **The task.** -/
theorem FineTrees'_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1695.FineTrees' := by
  intro Ω _ p hp
  obtain ⟨D, mD, hD, aD⟩ := P1691.Gap2_of h1 h3 Ω p hp
  obtain ⟨pP, mp⟩ : IsProbabilityMeasure p.law ∧ Measurable fun ω => (p.limit ω).tree := by
    rcases hp with hp | ⟨n, hp⟩
    · exact ⟨hp.1.2.2.1.1, hp.1.2.2.1.2.1⟩
    · obtain ⟨-, -, -, hD, -⟩ := hp
      exact ⟨hD.1, hD.2.1⟩
  have h : ∀ᵐ ω ∂p.law, ∀ a, NodeLow (niceVal (p.limit ω).tree a) := by
    have h : ∀ᵐ ω ∂p.law, ∀ a, NodeLow (P1160.val (p.limit ω) a) := by
      rcases hp with hp | ⟨n, hp⟩
      exacts [raw_has fanAe_low (fun _ _ => nodeLow_null _) h1 h3 hp, exact_has fanAe_low (fun _ _ => nodeLow_null _) h1 h3 hp]
    exact h.mono fun ω h a => val_eq (p.limit ω) a ▸ h a
  have key : ∀ a, ∀ᵐ t ∂p.law.map (fun ω => (p.limit ω).tree), NodeLow (niceVal t a) := fun a => by
    have m1 := niceVal_measurable a
    have h5 := P662.ae_map_of_null (m1.comp mp) (nodeLow_null (p.law.map fun ω => niceVal (p.limit ω).tree a)) (h.mono fun ω h => h a)
    rw [← Measure.map_map m1 mp] at h5
    exact ae_of_ae_map m1.aemeasurable h5
  obtain ⟨N, hN, mN, eN⟩ := exists_measurable_superset_of_null (ae_iff.1 (ae_all_iff.2 key))
  refine ⟨D ∩ Nᶜ, mD.inter mN.compl, fun t ht => ⟨hD t ht.1, fun a v hv τ hτ u hu i => ?_⟩, ?_⟩
  · have h4 : NodeLow (niceVal t a) := (not_not.1 fun hn => ht.2 (hN hn) : ∀ a, NodeLow (niceVal t a)) a
    unfold niceVal at h4
    rw [hv] at h4
    exact h4 i τ hτ u hu
  · have h6 : ∀ᵐ ω ∂p.law, (p.limit ω).tree ∉ N := ae_of_ae_map mp.aemeasurable (measure_eq_zero_iff_ae_notMem.1 eN)
    filter_upwards [aD, h6] with ω h7 h8 using ⟨h7, h8⟩

end CriticalFK.P1806
#print axioms CriticalFK.P1806.FineTrees'_of
#check (CriticalFK.P1806.FineTrees'_of : CriticalFK.S48.TreeExists → CriticalFK.S48.FanTheorem → CriticalFK.P1695.FineTrees')
