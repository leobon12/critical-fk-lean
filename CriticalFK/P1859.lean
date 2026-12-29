import CriticalFK.P1859Law
import CriticalFK.P1832Plan
import CriticalFK.P1159

/-! P1859: `P1832.Gap2`. The seeds which the fresh callers read converge in probability to those which the limit tree shows. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1859
open I01 P704 P1829

/-! One sample. -/

theorem pool_new {z : PalmSample} {e : Pool} {a : S12.Address} {c} (h : finiteCaller z a = some c) (hn : New c) :
    poolOf z e a = (sourceSeed z.2.1.2 c.disk.key,fun i => targetSeed z.2.1.2 c.poolKey i) := by
  have h1 : ∃ c, finiteCaller z a = some c ∧ c.fresh = true ∧ 0 < c.disk.filling.1 := ⟨c, h, hn.1, hn.2⟩
  have h2 : h1.choose = c := Option.some.inj (h1.choose_spec.1.symm.trans h)
  unfold poolOf
  rw [dite_eq_left h1, h2]

theorem pool_old {z : PalmSample} {e : Pool} {a : S12.Address} (h : ¬ ∃ c, finiteCaller z a = some c ∧ New c) : poolOf z e a = e a :=
  dite_eq_right h

theorem source_new {z : PalmSample} {P u : ℝ} {a : S12.Address} {c} (h : finiteCaller z a = some c) (hn : New c) :
    I01.nodeSource (finitePrimary z P u a) = sourceSeed z.2.1.2 c.disk.key := by
  simp only [finitePrimary, h, I01.nodeSource, callerNode]
  exact ite_eq_left ⟨hn.1, hn.2⟩

theorem new_of_source {z : PalmSample} {P u : ℝ} {a : S12.Address} (h : I01.nodeSource (finitePrimary z P u a) ≠ 0) :
    ∃ c, finiteCaller z a = some c ∧ New c := by
  cases hc : finiteCaller z a with
  | none => exact absurd (by simp [finitePrimary, hc, I01.nodeSource]) h
  | some c =>
    refine ⟨c, rfl, ?_⟩
    by_contra hn
    refine h ?_
    simp only [finitePrimary, hc, I01.nodeSource, callerNode]
    exact ite_eq_right hn

theorem source_continuous : Continuous I01.nodeSource := by
  have h : I01.nodeSource = Sum.elim (fun _ => (0 : ℝ)) fun v : S12.PrimaryNode => v.2.2.2.1 := by funext v; cases v <;> rfl
  rw [h]
  exact continuous_const.sumElim (by fun_prop)

theorem label_continuous (i : ℕ) : Continuous (P1832.slotLabel i) := by
  refine continuous_const.sumElim ?_
  have h1 : Continuous fun p : S12.PrimaryNode => p.2.2.2.2.2.2.2.1 i := (continuous_apply i).comp (by fun_prop)
  have h2 : Continuous (Sum.elim (fun _ => 0) id : Unit ⊕ ℝ → ℝ) := continuous_const.sumElim continuous_id
  exact h2.comp h1

/-- The target is found again from label and source. -/
theorem fract_limit {L s t N : ℕ → ℝ} {l σ τ : ℝ} (hL : Tendsto L atTop (𝓝 l)) (hs : Tendsto s atTop (𝓝 σ)) (ht : Tendsto t atTop (𝓝 τ))
    (hN : Tendsto N atTop atTop) (h : ∀ᶠ j in atTop, ∃ m : ℤ, |L j - s j - t j - m| ≤ 2 / N j) (h0 : 0 ≤ τ) (h1 : τ < 1) :
    Int.fract (l - σ) = τ := by
  obtain ⟨M, hM⟩ : ∃ M : ℕ → ℤ, ∀ᶠ j in atTop, |L j - s j - t j - M j| ≤ 2 / N j :=
    ⟨fun j => if h : ∃ m : ℤ, |L j - s j - t j - m| ≤ 2 / N j then h.choose else 0, h.mono fun j hj => by
      dsimp only; rw [dite_eq_left hj]; exact hj.choose_spec⟩
  have a1 : Tendsto (fun j => L j - s j - t j - M j) atTop (𝓝 0) :=
    squeeze_zero_norm' (hM.mono fun j hj => by simpa using hj) (hN.const_div_atTop 2)
  have a2 : Tendsto (fun j => (M j : ℝ)) atTop (𝓝 (l - σ - τ)) := by
    have := ((hL.sub hs).sub ht).sub a1
    rw [sub_zero] at this
    exact this.congr fun j => by ring
  obtain ⟨m, hm⟩ : l - σ - τ ∈ range ((↑) : ℤ → ℝ) :=
    Int.isClosedEmbedding_coe_real.isClosed_range.mem_of_tendsto a2 (.of_forall fun j => mem_range_self _)
  rw [show l - σ = τ + m by rw [hm]; ring, Int.fract_add_intCast]
  exact Int.fract_eq_self.2 ⟨h0, h1⟩

section one
variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {e : Pool} {a : S12.Address}

/-- The entry of a fresh node. -/
theorem fresh_entry (hP : Tendsto p.scale atTop atTop)
    (hn : Tendsto (fun j => finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a) atTop (𝓝 ((p.limit ω).tree a)))
    (ht : ∀ i, Tendsto (fun j => finitePrimaryTarget (p.finite j ω) a i) atTop (𝓝 ((p.limit ω).targets a i)))
    (hl : 0 < (p.limit ω).perimeter a) (hs : I01.nodeSource ((p.limit ω).tree a) ≠ 0)
    (hr : ∀ j, (poolOf (p.finite j ω) e a).1 ∈ Ico (0:ℝ) 1 ∧ ∀ i, (poolOf (p.finite j ω) e a).2 i ∈ Ico (0:ℝ) 1)
    (h1 : ∀ i, ¬ Tendsto (fun j => (poolOf (p.finite j ω) e a).2 i) atTop (𝓝 1)) :
    Tendsto (fun j => poolOf (p.finite j ω) e a) atTop (𝓝 (P1832.limitPool (p.limit ω).tree e a)) := by
  have s1 := (source_continuous.tendsto _).comp hn
  have ev : ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) a = some c ∧ New c :=
    (s1.eventually (isOpen_ne.mem_nhds hs)).mono fun j hj => new_of_source hj
  have hN : Tendsto (fun j => (P594.diskPerimeter a (p.finite j ω) : ℝ)) atTop atTop := by
    refine ((P1159.perimeter_tendsto hP a hn).pos_mul_atTop hl hP).congr' ?_
    filter_upwards [hP.eventually_gt_atTop 0] with j hj
    exact div_mul_cancel₀ _ hj.ne'
  rw [P1832.limitPool_eq, ite_eq_right hs]
  refine Tendsto.prodMk_nhds ?_ (tendsto_pi_nhds.2 fun i => ?_)
  · refine s1.congr' (ev.mono fun j ⟨c, h, h'⟩ => ?_)
    change I01.nodeSource (finitePrimary _ _ _ a) = (poolOf _ _ a).1
    rw [source_new h h', pool_new h h']
  · have t1 : Tendsto (fun j => (poolOf (p.finite j ω) e a).2 i) atTop (𝓝 ((p.limit ω).targets a i)) := by
      refine (ht i).congr' (ev.mono fun j ⟨c, h, h'⟩ => ?_)
      simp only [pool_new h h', finitePrimaryTarget, h, Option.map_some, Option.getD_some]
    have t2 := ge_of_tendsto t1 (.of_forall fun j => ((hr j).2 i).1)
    have t3 := le_of_tendsto t1 (.of_forall fun j => ((hr j).2 i).2.le)
    have t4 : (p.limit ω).targets a i < 1 := t3.lt_of_ne fun h => h1 i (h ▸ t1)
    rw [fract_limit (((label_continuous i).tendsto _).comp hn) s1 t1 hN ?_ t2 t4]
    · exact t1
    filter_upwards [ev] with j ⟨c, h, h'⟩
    have q := hr j
    rw [pool_new (e := e) h h', fresh_pool h h'.1] at q
    obtain ⟨s, k1, m, k2⟩ := fresh_label (p.finite j ω).2.1 c.disk c.positive
      (P656.boundary_nodup _ (P505.finiteCaller_injective _ a h)) h'.2 i q.1 (q.2 i)
    rw [← finite_plain h h'.1] at k1
    refine ⟨m, ?_⟩
    simp only [Function.comp_apply, source_new h h', pool_new h h', fresh_pool h h'.1]
    have e1 : P1832.slotLabel i (finitePrimary (p.finite j ω) (p.scale j) (pairAreaUnit (p.scale j)) a) =
        (c.disk.boundary.idxOf s : ℝ) / c.disk.filling.1 := by
      simp only [finitePrimary, h, P1832.slotLabel, P1832.labelOf, callerNode, Sum.elim_inr, k1, id]
    have e2 : P594.diskPerimeter a (p.finite j ω) = c.disk.filling.1 := by simp [P594.diskPerimeter, h]
    rw [e1, e2]
    exact k2

end one

/-! All samples. -/

theorem slot_unit (ε : ℝ) : slotLaw {s : Slot | s.1 ≤ ε} ≤ ENNReal.ofReal ε ∧ ∀ i, slotLaw {s : Slot | 1 - ε ≤ s.2 i} ≤ ENNReal.ofReal ε := by
  have m1 : MeasurePreserving (Prod.fst : Slot → ℝ) slotLaw seedLaw := measurePreserving_fst
  have m2 (i : ℕ) : MeasurePreserving (fun s : Slot => s.2 i) slotLaw seedLaw :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => seedLaw) i).comp measurePreserving_snd
  constructor
  · rw [show {s : Slot | s.1 ≤ ε} = Prod.fst ⁻¹' Iic ε from rfl, m1.measure_preimage measurableSet_Iic.nullMeasurableSet, seedLaw,
      Measure.restrict_apply measurableSet_Iic]
    refine (measure_mono (t := Icc 0 ε) fun r hr => ⟨hr.2.1, hr.1⟩).trans (by simp)
  · intro i
    rw [show {s : Slot | 1 - ε ≤ s.2 i} = (fun s : Slot => s.2 i) ⁻¹' Ici (1 - ε) from rfl,
      (m2 i).measure_preimage measurableSet_Ici.nullMeasurableSet, seedLaw, Measure.restrict_apply measurableSet_Ici]
    refine (measure_mono (t := Icc (1 - ε) 1) fun r hr => ⟨hr.1, hr.2.2.le⟩).trans (by simp)

theorem slot_range : ∀ᵐ s ∂slotLaw, s.1 ∈ Ico (0:ℝ) 1 ∧ ∀ i, s.2 i ∈ Ico (0:ℝ) 1 := by
  have m1 : MeasurePreserving (Prod.fst : Slot → ℝ) slotLaw seedLaw := measurePreserving_fst
  have m2 (i : ℕ) : MeasurePreserving (fun s : Slot => s.2 i) slotLaw seedLaw :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => seedLaw) i).comp measurePreserving_snd
  have h : ∀ᵐ r ∂seedLaw, r ∈ Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
  exact (m1.quasiMeasurePreserving.ae h).and (ae_all_iff.2 fun i => (m2 i).quasiMeasurePreserving.ae h)

section all
variable {Ω : Type} [MeasurableSpace Ω] {κ : SurfaceKind} {x : RawSurfaceData Ω}

theorem range_ae (hx : IsSurface κ x) : ∀ᵐ p ∂pooledLaw x, ∀ a j, (poolOf (x.primary.finite j p.1) p.2 a).1 ∈ Ico (0:ℝ) 1 ∧
    ∀ i, (poolOf (x.primary.finite j p.1) p.2 a).2 i ∈ Ico (0:ℝ) 1 := by
  refine ae_all_iff.2 fun a => ae_all_iff.2 fun j => ?_
  let S : Set Slot := {s | s.1 ∈ Ico (0:ℝ) 1 ∧ ∀ i, s.2 i ∈ Ico (0:ℝ) 1}
  have hS : MeasurableSet S := by
    rw [show S = Prod.fst ⁻¹' Ico 0 1 ∩ ⋂ i, (fun s : Slot => s.2 i) ⁻¹' Ico 0 1 by ext; simp [S]]
    exact (measurable_fst measurableSet_Ico).inter (.iInter fun i => ((measurable_pi_apply i).comp measurable_snd) measurableSet_Ico)
  have h := entry_law hx j a hS.compl
  rw [show slotLaw Sᶜ = 0 from slot_range] at h
  exact h

/-- A target seed does not converge to 1. -/
theorem below_one (hx : IsSurface κ x) : ∀ᵐ p ∂pooledLaw x, ∀ a i,
    ¬ Tendsto (fun j => (poolOf (x.primary.finite j p.1) p.2 a).2 i) atTop (𝓝 1) := by
  refine ae_all_iff.2 fun a => ae_all_iff.2 fun i => ?_
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le
  let S : Set Slot := {s | 1 - (ε : ℝ) ≤ s.2 i}
  have hS : MeasurableSet S := ((measurable_pi_apply i).comp measurable_snd) measurableSet_Ici
  let E (N : ℕ) : Set (Ω × Pool) := ⋂ j ≥ N, {p | poolOf (x.primary.finite j p.1) p.2 a ∈ S}
  have hE : Monotone E := fun N N' h => biInter_subset_biInter_left fun j hj => le_trans h hj
  have h1 : pooledLaw x (⋃ N, E N) ≤ ENNReal.ofReal ε := by
    rw [hE.measure_iUnion]
    exact iSup_le fun N => (measure_mono (iInter₂_subset N le_rfl)).trans ((entry_law hx N a hS).le.trans ((slot_unit ε).2 i))
  rw [zero_add, ← ENNReal.ofReal_coe_nnreal]
  refine (measure_mono fun p hp => ?_).trans h1
  have hp : Tendsto (fun j => (poolOf (x.primary.finite j p.1) p.2 a).2 i) atTop (𝓝 1) := not_not.1 hp
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hp.eventually (Ici_mem_nhds (show 1 - (ε : ℝ) < 1 by linarith [show (0:ℝ) < ε from hε])))
  exact mem_iUnion.2 ⟨N, mem_iInter₂.2 hN⟩

/-- The finite caller at a is new, although the limit node is not. -/
def Bad (x : RawSurfaceData Ω) (a : S12.Address) (j : ℕ) : Set (Ω × Pool) :=
  {p | I01.nodeSource ((x.primary.limit p.1).tree a) = 0 ∧ ∃ c, finiteCaller (x.primary.finite j p.1) a = some c ∧ New c}

theorem bad_small (hx : IsSurface κ x) (a : S12.Address) : Tendsto (fun j => pooledLaw x (Bad x a j)) atTop (𝓝 0) := by
  have hpr : IsProbabilityMeasure x.primary.law := (P589.surface_core κ x hx).1
  have hT : Measurable fun ω => (x.primary.limit ω).tree := (P589.surface_core κ x hx).2.1.fst
  let T (j : ℕ) (ω : Ω) : S12.PrimaryInput := finitePrimary (x.primary.finite j ω) (x.primary.scale j) (pairAreaUnit (x.primary.scale j))
  have hTj : ∀ j, Measurable (T j) := by
    cases κ with
    | free => exact (show IsPrimaryExtraction x.primary from hx.1.1.1).2.2.2.2.2.1.1.1
    | unit n => exact (show IsUnitPrimaryExtraction n x.primary from hx.1).2.2.2.2.2.2.1.1.1
  let B : Set Ω := {ω | I01.nodeSource ((x.primary.limit ω).tree a) = 0}
  have hB : MeasurableSet B := (P1832.nodeSource_measurable.comp ((measurable_pi_apply a).comp hT)) (measurableSet_singleton 0)
  let y (j : ℕ) : Ω → ℝ := B.indicator fun ω => I01.nodeSource (T j ω a)
  have h1 : TendstoInMeasure x.primary.law y atTop fun _ => 0 := by
    refine tendstoInMeasure_of_tendsto_ae (fun j => ((P1832.nodeSource_measurable.comp
      ((measurable_pi_apply a).comp (hTj j))).indicator hB).aestronglyMeasurable) ?_
    filter_upwards [(P1159.labels_ring hx).2.1] with ω h
    by_cases hω : ω ∈ B
    · have := (source_continuous.tendsto _).comp (h a).2.2.2
      rw [show I01.nodeSource ((x.primary.limit ω).tree a) = 0 from hω] at this
      exact this.congr fun j => (indicator_of_mem hω _).symm
    · exact tendsto_const_nhds.congr fun j => (indicator_of_notMem hω _).symm
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨δ, d0, d1⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε / 2 := by
    obtain ⟨δ, a1, a2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (ENNReal.half_pos hε.ne')
    exact ⟨δ, by exact_mod_cast a1, by rw [ENNReal.ofReal_coe_nnreal]; exact a2.le⟩
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (tendstoInMeasure_iff_dist.1 h1 δ d0) (ε / 2) (ENNReal.half_pos hε.ne')] with j hj
  let S : Set Slot := {s | s.1 ≤ δ}
  have hS : MeasurableSet S := measurable_fst measurableSet_Iic
  have sub : Bad x a j ⊆ {p | poolOf (x.primary.finite j p.1) p.2 a ∈ S} ∪ Prod.fst ⁻¹' {ω | δ ≤ dist (y j ω) 0} := by
    rintro p ⟨p1, c, p2, p3⟩
    by_cases h : poolOf (x.primary.finite j p.1) p.2 a ∈ S
    · exact .inl h
    right
    have h : δ < (poolOf (x.primary.finite j p.1) p.2 a).1 := not_le.1 h
    rw [pool_new p2 p3] at h
    change δ ≤ dist (B.indicator (fun ω => I01.nodeSource (T j ω a)) p.1) 0
    rw [indicator_of_mem (show p.1 ∈ B from p1), show I01.nodeSource (T j p.1 a) = _ from source_new p2 p3, Real.dist_eq, sub_zero]
    exact h.le.trans (le_abs_self _)
  have fst : pooledLaw x (Prod.fst ⁻¹' {ω | δ ≤ dist (y j ω) 0}) ≤ x.primary.law {ω | δ ≤ dist (y j ω) 0} := by
    have h := Measure.le_map_apply (μ := pooledLaw x) measurable_fst.aemeasurable {ω | δ ≤ dist (y j ω) 0}
    rwa [show (pooledLaw x).map Prod.fst = x.primary.law by rw [pooledLaw, Measure.map_fst_prod]; simp] at h
  calc _ ≤ _ := measure_mono sub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add ((entry_law hx j a hS).le.trans ((slot_unit δ).1.trans d1)) (fst.trans hj)
    _ = ε := ENNReal.add_halves ε

/-- Along a subsequence no address is bad for ever. -/
theorem bad_never (hx : IsSurface κ x) {r : ℕ → ℕ} (hr : StrictMono r) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ᵐ p ∂pooledLaw x, ∀ a, ∀ᶠ j in atTop, p ∉ Bad x a (r (s j)) := by
  let d : ℕ → ℝ≥0∞ := fun n => 2⁻¹ ^ n
  have d0 (n : ℕ) : 0 < d n := ENNReal.pow_pos (by simp) n
  have h : ∀ n, ∀ᶠ k in atTop, ∀ a ∈ {a : S12.Address | Encodable.encode a ≤ n}, pooledLaw x (Bad x a (r k)) ≤ d n := fun n =>
    (eventually_all_finite ((finite_Iic n).preimage Encodable.encode_injective.injOn)).2 fun a _ =>
      ENNReal.tendsto_nhds_zero.1 ((bad_small hx a).comp hr.tendsto_atTop) _ (d0 n)
  obtain ⟨s, hs, h⟩ := extraction_forall_of_eventually h
  refine ⟨s, hs, ae_all_iff.2 fun a => ?_⟩
  have h1 : ∑' j, pooledLaw x (Bad x a (r (s (j + Encodable.encode a)))) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' j, d j) (by simp only [d, ENNReal.tsum_geometric]; norm_num) (ENNReal.tsum_le_tsum fun j => ?_)
    exact (h _ a (Nat.le_add_left _ _)).trans (pow_le_pow_right_of_le_one' (by simp) (Nat.le_add_right _ _))
  filter_upwards [ae_eventually_notMem h1] with p hp
  obtain ⟨N, hN⟩ := eventually_atTop.1 hp
  refine eventually_atTop.2 ⟨N + Encodable.encode a, fun j hj => ?_⟩
  have := hN (j - Encodable.encode a) (by omega)
  rwa [Nat.sub_add_cancel (by omega)] at this

end all

/-- **`P1832.Gap2`** from the two named statements on the limit fan. -/
theorem Gap2_of (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) : CriticalFK.P1832.Gap2 := by
  intro κ Ω _ x hx _ _ r hr
  have hpr : IsProbabilityMeasure x.primary.law := (P589.surface_core κ x hx).1
  obtain ⟨s, hs, hbad⟩ := bad_never hx hr
  obtain ⟨hP, hlab, -⟩ := P1159.labels_ring hx
  have f : ∀ {p : Ω → Prop}, (∀ᵐ ω ∂x.primary.law, p ω) → ∀ᵐ q ∂pooledLaw x, p q.1 := fun h => Measure.quasiMeasurePreserving_fst.ae h
  refine ⟨s, hs, ?_⟩
  filter_upwards [hbad, f hlab, f (P1159.good_ae (P1159.FreeTree_of h1 h3) (P1159.UnitTree_of h1 h3) hx), range_ae hx, below_one hx]
    with p b1 b2 b3 b4 b5
  refine tendsto_pi_nhds.2 fun a => ?_
  by_cases h0 : I01.nodeSource ((x.primary.limit p.1).tree a) = 0
  · rw [P1832.limitPool_eq, ite_eq_left h0]
    exact tendsto_const_nhds.congr' ((b1 a).mono fun j hj => (pool_old fun hc => hj ⟨h0, hc⟩).symm)
  · obtain ⟨v, hv, -, h2, -⟩ := b3.node a
    have hl : 0 < (x.primary.limit p.1).perimeter a := by
      rw [P594.perimeter_eq, hv]; exact h2
    exact (fresh_entry hP (b2 a).2.2.2 (b2 a).2.1 hl h0 (b4 a) (b5 a)).comp (hr.comp hs).tendsto_atTop

end CriticalFK.P1859
#print axioms CriticalFK.P1859.Gap2_of
