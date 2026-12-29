import CriticalFK.P373Internal
import CriticalFK.P373Certificate
import CriticalFK.P373Cut
import LQGMetric.Meas.UM

/-! P373: the shortcut event is, up to a null set, a finite union of projections of Borel sets
of samples, centers, ends and budgets, hence null-measurable. No hypotheses. -/
noncomputable section
open Set Filter MeasureTheory Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P373
open CriticalFK.S17

variable {O : Window}

/-- Closed neighborhoods of the closed rectangle. -/
def wide (O : Window) (e : Fin 4) (d : ℝ) (z : ℂ) (m : ℕ) : Set O :=
  {p | -(1 / ((m : ℝ) + 1)) ≤ al e (p.1 - z) ∧ al e (p.1 - z) ≤ d + 1 / ((m : ℝ) + 1) ∧
    |ac e (p.1 - z)| ≤ d + 1 / ((m : ℝ) + 1)}

def loss (m : ℕ) : ℝ≥0 := 1 / ((m : ℝ≥0) + 1)

theorem loss_pos (m : ℕ) : 0 < loss m := by unfold loss; positivity

theorem loss_coe (m : ℕ) : (loss m : ℝ) = 1 / ((m : ℝ) + 1) := by simp [loss]

theorem tendsto_loss : Tendsto (fun m => (loss m : ℝ)) atTop (𝓝 0) := by
  simp only [loss_coe]; exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem wide_subset {e : Fin 4} {d : ℝ} (hd : 0 ≤ d) {z : ℂ}
    (hO : (HalfRectangle.mk z d e).carrier ⊆ (O : Set ℂ)) {V : Set O} (hV : IsOpen V)
    (hKV : Subtype.val ⁻¹' (HalfRectangle.mk z d e).carrier ⊆ V) :
    ∀ᶠ m in atTop, wide O e d z m ⊆ V := by
  by_contra hcon
  obtain ⟨φ, hφ, h⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  choose f hf hfV using fun n => not_subset.1 (h n)
  have hle : ∀ m : ℕ, 1 / ((m : ℝ) + 1) ≤ 1 := fun m => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  obtain ⟨l, -, ψ, hψ, hl⟩ := (isCompact_closedBall z (2 * (d + 1))).tendsto_subseq
    (x := fun n => (f n).1) fun n => by
      obtain ⟨h1, h2, h3⟩ := hf n
      have := hle (φ n)
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact norm_le_two e _ (abs_le.2 ⟨by linarith, by linarith⟩) (by linarith)
  have ht : Tendsto (fun n => 1 / ((φ (ψ n) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (hφ.comp hψ).tendsto_atTop
  have ha : Tendsto (fun n => al e ((f (ψ n)).1 - z)) atTop (𝓝 (al e (l - z))) :=
    ((continuous_al e).tendsto _).comp (hl.sub tendsto_const_nhds)
  have hb : Tendsto (fun n => |ac e ((f (ψ n)).1 - z)|) atTop (𝓝 |ac e (l - z)|) :=
    (((continuous_ac e).tendsto _).comp (hl.sub tendsto_const_nhds)).abs
  have hdt := ht.const_add d
  rw [add_zero] at hdt
  have hlR : l ∈ (HalfRectangle.mk z d e).carrier := by
    refine ⟨?_, le_of_tendsto_of_tendsto' ha hdt fun n => (hf _).2.1,
      le_of_tendsto_of_tendsto' hb hdt fun n => (hf _).2.2⟩
    have := ht.neg
    rw [neg_zero] at this
    exact le_of_tendsto_of_tendsto' this ha fun n => (hf _).1
  have hl' : Tendsto (f ∘ ψ) atTop (𝓝 (⟨l, hO hlR⟩ : O)) :=
    Topology.IsInducing.subtypeVal.tendsto_nhds_iff.2 hl
  obtain ⟨n, hn⟩ := (hl'.eventually (hV.mem_nhds (hKV hlR))).exists
  exact hfV _ hn

variable {Ω : Type} {W : ℕ → Type} {E : PassageData Ω O W}

theorem EndWalk.mono {ω : Ω} {j : ℕ} {V V' : Set O} {x y : O} {t ε ε' η η' : ℝ≥0} {w : W j}
    (h : EndWalk E ω j V x y t ε η w) (hV : V ⊆ V') (hε : ε ≤ ε') (hη : η ≤ η') :
    EndWalk E ω j V' x y t ε' η' w := by
  obtain ⟨h1, h2, h3, a, b, c⟩ := h
  have hε' : (ε : ℝ) ≤ ε' := hε
  have hη' : (η : ℝ≥0∞) ≤ η' := by exact_mod_cast hη
  exact ⟨h1, h2.trans_le hε', h3.trans_le hε', ⟨a.1, a.2.1.trans hV, a.2.2.trans hη'⟩,
    ⟨b.1, b.2.1.trans hV, b.2.2.trans (add_le_add le_rfl hη')⟩,
    ⟨c.1, c.2.1.trans hV, c.2.2.trans hη'⟩⟩

/-- Countably many closed neighborhoods and losses suffice. -/
theorem realized_iff {e : Fin 4} {d : ℝ} (hd : 0 ≤ d) {z : ℂ}
    (hO : (HalfRectangle.mk z d e).carrier ⊆ (O : Set ℂ)) (ω : Ω) (x y : O) (t : ℝ≥0) :
    EndRealized E ω (Subtype.val ⁻¹' (HalfRectangle.mk z d e).carrier) x y t ↔
      ∀ m, ∀ᶠ j in atTop, ∃ w : W j, EndWalk E ω j (wide O e d z m) x y t (loss m) (loss m) w := by
  constructor
  · intro h m
    have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have ca : Continuous fun p : O => al e (p.1 - z) := (continuous_al e).comp (by fun_prop)
    have cb : Continuous fun p : O => |ac e (p.1 - z)| :=
      ((continuous_ac e).comp (by fun_prop)).abs
    refine (h {p | -(1 / ((m : ℝ) + 1)) < al e (p.1 - z) ∧ al e (p.1 - z) < d + 1 / ((m : ℝ) + 1) ∧
      |ac e (p.1 - z)| < d + 1 / ((m : ℝ) + 1)} ?_ ?_ (loss m) (loss m) (loss_pos m)
      (loss_pos m)).mono fun j ⟨w, hw⟩ => ⟨w, hw.mono ?_ le_rfl le_rfl⟩
    · exact (isOpen_lt continuous_const ca).inter
        ((isOpen_lt ca continuous_const).inter (isOpen_lt cb continuous_const))
    · rintro p ⟨h1, h2, h3⟩
      change 0 ≤ al e (p.1 - z) at h1
      change al e (p.1 - z) ≤ d at h2
      change |ac e (p.1 - z)| ≤ d at h3
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro p ⟨h1, h2, h3⟩
      exact ⟨h1.le, h2.le, h3.le⟩
  · intro h V hV hKV ε η hε hη
    have h1 := tendsto_loss.eventually_lt_const (show (0 : ℝ) < min ε η from
      lt_min (by exact_mod_cast hε) (by exact_mod_cast hη))
    obtain ⟨m, hm, hm'⟩ := ((wide_subset hd hO hV hKV).and h1).exists
    exact (h m).mono fun j ⟨w, hw⟩ => ⟨w, hw.mono hm
      (NNReal.coe_le_coe.1 (hm'.le.trans (min_le_left _ _)))
      (NNReal.coe_le_coe.1 (hm'.le.trans (min_le_right _ _)))⟩

/-! ### Borel sets of samples and parameters -/

/-- Center, two ends, budget. -/
abbrev Par (O : Window) := ℂ × O × O × ℝ≥0

theorem measurable_al (e : Fin 4) : Measurable (al e) := (continuous_al e).measurable
theorem measurable_ac (e : Fin 4) : Measurable (ac e) := (continuous_ac e).measurable

theorem measurableSet_portion [MeasurableSpace Ω] (hE : MeasurableReader E) (e : Fin 4) (d : ℝ)
    (m j : ℕ) (v : W j) (b : ℝ≥0 → ℝ≥0∞) (hb : Measurable b) :
    MeasurableSet {q : Ω × Par O | E.available q.1 j v ∧
      range (E.draw q.1 j v) ⊆ wide O e d q.2.1 m ∧ E.cost q.1 j v ≤ b q.2.2.2.2} := by
  refine .inter (measurable_fst (hE.2.1 j v)) (.inter ?_ ?_)
  · have hset : {q : Ω × Par O | range (E.draw q.1 j v) ⊆ wide O e d q.2.1 m} =
        ⋂ k, {q | E.draw q.1 j v (TopologicalSpace.denseSeq unitInterval k) ∈
          wide O e d q.2.1 m} := by
      ext q
      simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun h k => h ⟨_, rfl⟩, ?_⟩
      rintro h _ ⟨s, rfl⟩
      have ca : Continuous fun s => al e ((E.draw q.1 j v s).1 - q.2.1) :=
        (continuous_al e).comp (by fun_prop)
      have cb : Continuous fun s => |ac e ((E.draw q.1 j v s).1 - q.2.1)| :=
        ((continuous_ac e).comp (by fun_prop)).abs
      have hcl : IsClosed {s | E.draw q.1 j v s ∈ wide O e d q.2.1 m} :=
        (isClosed_le continuous_const ca).inter
          ((isClosed_le ca continuous_const).inter (isClosed_le cb continuous_const))
      have := closure_minimal (s := range (TopologicalSpace.denseSeq unitInterval))
        (t := {s | E.draw q.1 j v s ∈ wide O e d q.2.1 m}) (range_subset_iff.2 h) hcl
      rw [(TopologicalSpace.denseRange_denseSeq unitInterval).closure_range] at this
      exact this (mem_univ s)
    change MeasurableSet {q : Ω × Par O | range (E.draw q.1 j v) ⊆ wide O e d q.2.1 m}
    rw [hset]
    refine MeasurableSet.iInter fun k => ?_
    have hd : Measurable fun q : Ω × Par O =>
        (E.draw q.1 j v (TopologicalSpace.denseSeq unitInterval k)).1 - q.2.1 :=
      (measurable_subtype_coe.comp ((hE.2.2.2.1 j v _).comp measurable_fst)).sub
        (measurable_fst.comp measurable_snd)
    have ha := (measurable_al e).comp hd
    have hb := ((measurable_ac e).comp hd).abs
    exact (measurableSet_le measurable_const ha).inter
      ((measurableSet_le ha measurable_const).inter (measurableSet_le hb measurable_const))
  · refine measurableSet_le ?_ (hb.comp (by fun_prop))
    have h1 : Measurable fun ω => (E.edges ω j v : ℝ) :=
      (measurable_from_top (f := fun n : ℕ => (n : ℝ))).comp (hE.2.2.1 j v)
    exact ((h1.div_const _).ennreal_ofReal).comp measurable_fst

theorem measurableSet_endWalk [MeasurableSpace Ω] (hE : MeasurableReader E) (e : Fin 4) (d : ℝ)
    (m j : ℕ) (w : W j) :
    MeasurableSet {q : Ω × Par O |
      EndWalk E q.1 j (wide O e d q.2.1 m) q.2.2.1 q.2.2.2.1 q.2.2.2.2 (loss m) (loss m) w} := by
  have hset : {q : Ω × Par O |
      EndWalk E q.1 j (wide O e d q.2.1 m) q.2.2.1 q.2.2.2.1 q.2.2.2.2 (loss m) (loss m) w} =
      ⋃ n : ℕ, {q | E.edges q.1 j w = n} ∩ ({q | E.available q.1 j w} ∩
        ({q | dist (E.vertex q.1 j w 0) q.2.2.1 < loss m} ∩
        ({q | dist (E.vertex q.1 j w n) q.2.2.2.1 < loss m} ∩
        ({q : Ω × Par O | E.available q.1 j (E.part j w 0 0) ∧
          range (E.draw q.1 j (E.part j w 0 0)) ⊆ wide O e d q.2.1 m ∧
          E.cost q.1 j (E.part j w 0 0) ≤ (fun _ => (loss m : ℝ≥0∞)) q.2.2.2.2} ∩
        ({q : Ω × Par O | E.available q.1 j (E.part j w 0 n) ∧
          range (E.draw q.1 j (E.part j w 0 n)) ⊆ wide O e d q.2.1 m ∧
          E.cost q.1 j (E.part j w 0 n) ≤ (fun t : ℝ≥0 => (t : ℝ≥0∞) + loss m) q.2.2.2.2} ∩
        {q : Ω × Par O | E.available q.1 j (E.part j w n n) ∧
          range (E.draw q.1 j (E.part j w n n)) ⊆ wide O e d q.2.1 m ∧
          E.cost q.1 j (E.part j w n n) ≤ (fun _ => (loss m : ℝ≥0∞)) q.2.2.2.2}))))) := by
    ext q
    simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    constructor
    · intro h; exact ⟨_, rfl, h⟩
    · rintro ⟨n, rfl, h⟩; exact h
  rw [hset]
  refine .iUnion fun n => .inter ((hE.2.2.1 j w).comp measurable_fst (measurableSet_singleton n))
    (.inter (measurable_fst (hE.2.1 j w)) (.inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_)))))
  · exact measurableSet_lt (((hE.2.2.2.2 j w 0).comp measurable_fst).dist (by fun_prop))
      measurable_const
  · exact measurableSet_lt (((hE.2.2.2.2 j w n).comp measurable_fst).dist (by fun_prop))
      measurable_const
  · exact measurableSet_portion hE e d m j _ _ measurable_const
  · exact measurableSet_portion hE e d m j _ (fun t : ℝ≥0 => (t : ℝ≥0∞) + loss m)
      (measurable_coe_nnreal_ennreal.add_const _)
  · exact measurableSet_portion hE e d m j _ _ measurable_const

theorem isOpen_room (U : Set ℂ) (hU : IsOpen U) (d δ : ℝ) (e : Fin 4)
    (hC : IsCompact (HalfRectangle.mk 0 d e).carrier) :
    IsOpen {z : ℂ | ∀ p ∈ (HalfRectangle.mk z d e).carrier, Metric.closedBall p δ ⊆ U} := by
  have hset : {z : ℂ | ∀ p ∈ (HalfRectangle.mk z d e).carrier, Metric.closedBall p δ ⊆ U} =
      {z | ∀ k ∈ (HalfRectangle.mk 0 d e).carrier ×ˢ Metric.closedBall (0 : ℂ) δ,
        z + k.1 + k.2 ∈ U} := by
    ext z
    constructor
    · rintro h ⟨p, q⟩ ⟨hp, hq⟩
      refine h (z + p) ?_ ?_
      · rw [mem_carrier] at hp ⊢
        simpa using hp
      · simpa [dist_eq_norm] using hq
    · intro h p hp q hq
      have := h (p - z, q - p) ⟨?_, ?_⟩
      · simpa using this
      · rw [mem_carrier] at hp ⊢
        simpa using hp
      · simpa [dist_eq_norm] using hq
  rw [hset, isOpen_iff_mem_nhds]
  intro z hz
  refine (hC.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually fun k hk => ?_
  exact (hU.preimage (show Continuous fun q : ℂ × (ℂ × ℂ) => q.1 + q.2.1 + q.2.2 by
    fun_prop)).mem_nhds (hz k hk)

end CriticalFK.P373
