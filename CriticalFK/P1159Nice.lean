import CriticalFK.P1159Defs
import CriticalFK.P1160Law
import CriticalFK.P1333Paths

/-! P1159: what is needed of a node of the limit tree besides `P1160.Good`: the path is zero from the lifetime on, and its
jumps have different sizes. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1159
open S48 S07 I01 P1153 P1160

structure Nice (e : ℝ × Part) : Prop where
  good : Good e
  stop : ∀ q : ℚ, e.2.1 ≤ ENNReal.ofReal q → ∀ i, e.2.2.2 (q : ℝ).toNNReal i = 0
  ties : ∀ σ τ, G e.2.2.2 σ ≠ 0 → |G e.2.2.2 σ| = |G e.2.2.2 τ| → σ = τ

theorem nice_null (μ : Measure (ℝ × Part)) [SFinite μ] : NullMeasurableSet {e | Nice e} μ := by
  have hG : ∀ f : (ℝ × Part) × (ℝ≥0 × ℝ≥0) → ℝ≥0, Measurable f → Measurable fun q => G q.1.2.2.2 (f q) := fun f hf =>
    P1311.G_measurable.comp ((measurable_fst.snd.snd.snd).prodMk hf)
  have e : {e | Nice e} = {e | Good e} ∩ ((⋂ q : ℚ, ⋂ i : Fin 2, ({e : ℝ × Part | e.2.1 ≤ ENNReal.ofReal q}ᶜ ∪ {e | e.2.2.2 (q : ℝ).toNNReal i = 0})) ∩
      {e : ℝ × Part | ∃ z : ℝ≥0 × ℝ≥0, (e, z) ∈ {q : (ℝ × Part) × (ℝ≥0 × ℝ≥0) | G q.1.2.2.2 q.2.1 ≠ 0 ∧
        |G q.1.2.2.2 q.2.1| = |G q.1.2.2.2 q.2.2| ∧ q.2.1 ≠ q.2.2}}ᶜ) := by
    ext e
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, not_exists, mem_union, Prod.forall, not_and, not_not]
    exact ⟨fun h => ⟨h.good, fun q i => (em _).symm.imp_right fun h1 => h.stop q h1 i, h.ties⟩,
      fun h => ⟨h.1, fun q h1 i => (h.2.1 q i).resolve_left (not_not.2 h1), h.2.2⟩⟩
  rw [e]
  refine (good_null μ).inter (.inter (.iInter fun q => .iInter fun i => MeasurableSet.nullMeasurableSet (.union ?_ ?_))
    (MoT.Pf.S18_N7m.nullMeasurableSet_proj μ ?_).compl)
  · exact (measurableSet_le measurable_snd.fst measurable_const).compl
  · exact ((P661.eval_measurable _ i).comp measurable_snd.snd.snd) (measurableSet_singleton 0)
  · have h1 := hG (fun q => q.2.1) measurable_snd.fst
    have h2 := hG (fun q => q.2.2) measurable_snd.snd
    exact (h1 (measurableSet_singleton 0)).compl.inter ((measurableSet_eq_fun h1.abs h2.abs).inter
      (measurableSet_eq_fun measurable_snd.fst measurable_snd.snd).compl)

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

theorem fan_nice {q : ℝ × (Bool → Z)} (hq : P1376.Typical Φ q) (hr : 0 < q.1) (s : Bool) (a : List ℕ) (n : ℕ) (d : Bool) :
    Nice (q.1, part (P661.nodeLim Φ n q.1 d (q.2 s) a)) := by
  have hreg := (hq.pair s).1.regular a
  have hrank := (hq.pair s).2.2 a
  have hL : 0 < q.1 * Φ.size (q.2 s) a := mul_pos hr (P660.size_pos (hq.pair s).2.1 a [])
  refine ⟨fan_good hq hr s a n d, fun κ hκ i => ?_, fun σ τ h0 h => ?_⟩
  · change ENNReal.ofReal (q.1 * Φ.size (q.2 s) a * (Φ.path (q.2 s) a).1.toReal) ≤ ENNReal.ofReal κ at hκ
    change P661.limPath (Φ.path (q.2 s) a) (q.1 * Φ.size (q.2 s) a) (κ : ℝ).toNNReal i = 0
    set l := q.1 * Φ.size (q.2 s) a with hl
    have hlp : 0 < l * (Φ.path (q.2 s) a).1.toReal := mul_pos hL (ENNReal.toReal_pos hreg.1.ne' hreg.2.1.ne)
    have hκ0 : (0 : ℝ) < κ := by
      by_contra hn
      rw [ENNReal.ofReal_of_nonpos (not_lt.1 hn)] at hκ
      exact absurd (ENNReal.ofReal_eq_zero.1 (le_antisymm hκ zero_le)) (not_le.2 hlp)
    have h1 : l * (Φ.path (q.2 s) a).1.toReal ≤ κ := (ENNReal.ofReal_le_ofReal_iff hκ0.le).1 hκ
    have h2 : (Φ.path (q.2 s) a).1 ≤ ((Real.toNNReal l⁻¹ * (κ : ℝ).toNNReal : ℝ≥0) : ℝ≥0∞) := by
      rw [← ENNReal.coe_toNNReal hreg.2.1.ne, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_mul,
        Real.coe_toNNReal _ (inv_pos.2 hL).le, Real.coe_toNNReal _ hκ0.le, le_inv_mul_iff₀ hL]
      exact h1
    have h3 := hreg.2.2.2.2.2.1 _ h2
    rw [P661.limPath_apply, h3]
    fin_cases i <;> simp
  · change G (P661.limPath (Φ.path (q.2 s) a) (q.1 * Φ.size (q.2 s) a)) σ ≠ 0 at h0
    change |G (P661.limPath (Φ.path (q.2 s) a) (q.1 * Φ.size (q.2 s) a)) σ| = |G (P661.limPath (Φ.path (q.2 s) a) (q.1 * Φ.size (q.2 s) a)) τ| at h
    have h0' : G (P661.limPath (Φ.path (q.2 s) a) (q.1 * Φ.size (q.2 s) a)) τ ≠ 0 := abs_pos.1 (h ▸ abs_pos.2 h0)
    obtain ⟨k, b, hk⟩ := P1379.jump_of_ne hreg h0
    obtain ⟨k', b', hk'⟩ := P1379.jump_of_ne hreg h0'
    rw [P1379.jump_at hreg hL hk, P1379.jump_at hreg hL hk'] at h
    have h1 := hrank.1 k k' (by rw [hk]; rfl) (by rw [hk']; rfl) (mul_left_cancel₀ hL.ne' h)
    subst h1
    have h2 := (Prod.mk.inj (Option.some.inj (hk.symm.trans hk'))).1
    exact mul_left_cancel₀ (Real.toNNReal_pos.2 (inv_pos.2 hL)).ne' h2

/-- The path rests at zero from the lifetime on. -/
theorem rest_zero {w : S12.SidePath} {b : ℝ≥0∞} (h : ∀ q : ℚ, b ≤ ENNReal.ofReal q → ∀ i, w (q : ℝ).toNNReal i = 0) {s : ℝ≥0} (hs : b ≤ s) :
    w s = 0 := by
  have h1 : Tendsto (fun r => w r) (𝓝[>] s) (𝓝 (w s)) := w.cadlag.isRightContinuous s
  have h2 : ∀ n : ℕ, ∃ q : ℚ, (s : ℝ) < q ∧ (q : ℝ) < s + 1 / (n + 1) := fun n => exists_rat_btwn (by
    have : (0:ℝ) < 1 / (n + 1) := by positivity
    linarith)
  choose q h3 h4 using h2
  have h5 : ∀ n, w (q n : ℝ).toNNReal = 0 := fun n => by
    ext i
    refine h (q n) (hs.trans ?_) i
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (h3 n).le
  have h6 : Tendsto (fun n => (q n : ℝ).toNNReal) atTop (𝓝[>] s) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall fun n => Real.lt_toNNReal_iff_coe_lt.2 (h3 n)⟩
    have h7 : Tendsto (fun n => (q n : ℝ)) atTop (𝓝 (s : ℝ)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun n => (h3 n).le) (fun n => (h4 n).le)
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have h8 := (continuous_real_toNNReal.tendsto (s : ℝ)).comp h7
    rwa [Real.toNNReal_coe] at h8
  refine tendsto_nhds_unique (h1.comp h6) ?_
  exact tendsto_const_nhds.congr fun n => (h5 n).symm

/-- **A tree with nice nodes is good.** -/
theorem treeGood_of {L : PrimaryLimit} (h : ∀ A, Nice (val L A)) : TreeGood L.tree := by
  have node : ∀ a, ∃ v, L.tree a = .inr v ∧ Nice (L.perimeter [], part v) := by
    intro a
    rcases ht : L.tree a with ⟨⟩ | v
    · have h1 := (h a).good.life_pos
      unfold val at h1
      rw [ht] at h1
      exact absurd h1 (lt_irrefl _)
    · refine ⟨v, rfl, ?_⟩
      have h1 := h a
      unfold val at h1
      rwa [ht] at h1
  have get : ∀ {a v}, L.tree a = .inr v → Nice (L.perimeter [], part v) := fun {a v} hv => by
    obtain ⟨v', h1, h2⟩ := node a
    cases hv.symm.trans h1
    exact h2
  refine ⟨fun a => ?_, fun a v hv s hs => rest_zero (get hv).stop hs, fun a v hv κ hκ τ => ?_, fun a v hv => (get hv).ties⟩
  · obtain ⟨v, h1, h2⟩ := node a
    refine ⟨v, h1, h2.good.life_top, h2.good.start, ?_⟩
    rw [h1]
    exact h2.good.area_pos
  · rw [← P594.perimeter_eq]
    exact (get hv).good.free κ hκ τ

end CriticalFK.P1159
#print axioms CriticalFK.P1159.treeGood_of
#print axioms CriticalFK.P1159.fan_nice
#print axioms CriticalFK.P1159.nice_null
