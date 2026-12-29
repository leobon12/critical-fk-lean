import CriticalFK.P1160Conv
import CriticalFK.P1374Good
import CriticalFK.P1484

/-! P1160: what is needed of a node of the limit tree, as a universally measurable set of values, and its
proof for the nodes of a pair of fans. -/
noncomputable section
open Set MeasureTheory Filter Topology TopologicalSpace
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1160
open S48 S07 I01 P1153 P1376

/-- `e = (perimeter of the root, node)`. -/
structure Good (e : ℝ × Part) : Prop where
  root : 0 < e.1
  life_pos : 0 < e.2.1
  life_top : e.2.1 ≠ ⊤
  area_pos : 0 < e.2.2.1
  area_top : e.2.2.1 ≠ ⊤
  start : 0 < tot e.2.2.2 0
  free : ∀ κ : ℚ, 0 < κ → ∀ τ : ℝ≥0, |G e.2.2.2 τ| ≠ κ ∧ |G e.2.2.2 τ| ≠ κ * e.1
  last : ∀ τ : ℝ≥0, G e.2.2.2 τ ≠ 0 → (τ : ℝ) < e.2.1.toReal
  dense : ∀ q r : ℚ, 0 ≤ q → q < r → (r : ℝ) ≤ e.2.1.toReal → ∃ σ : ℝ≥0, ((q : ℝ) < σ ∧ (σ : ℝ) < r) ∧ G e.2.2.2 σ ≠ 0

theorem Good.jumps {e : ℝ × Part} (h : Good e) {u τ : ℝ≥0} (hu : u < τ) (hτ : (τ : ℝ) ≤ e.2.1.toReal) :
    ∃ σ ∈ Ioo u τ, G e.2.2.2 σ ≠ 0 := by
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 hu)
  obtain ⟨q, h3, h4⟩ := exists_rat_btwn h1
  have hq : (0 : ℝ) < q := u.2.trans_lt h3
  obtain ⟨σ, ⟨h5, h6⟩, h7⟩ := h.dense q r (by exact_mod_cast hq.le) (by exact_mod_cast h4) (h2.le.trans hτ)
  exact ⟨σ, ⟨NNReal.coe_lt_coe.1 (h3.trans h5), NNReal.coe_lt_coe.1 (h6.trans h2)⟩, h7⟩

theorem good_null (μ : Measure (ℝ × Part)) [SFinite μ] : NullMeasurableSet {e | Good e} μ := by
  have hG : Measurable fun q : (ℝ × Part) × ℝ≥0 => G q.1.2.2.2 q.2 :=
    P1311.G_measurable.comp ((measurable_fst.snd.snd.snd).prodMk measurable_snd)
  have proj : ∀ S : Set ((ℝ × Part) × ℝ≥0), MeasurableSet S → NullMeasurableSet {e | ∃ τ, (e, τ) ∈ S} μ :=
    fun S hS => MoT.Pf.S18_N7m.nullMeasurableSet_proj μ hS
  have hl : Measurable fun q : (ℝ × Part) × ℝ≥0 => q.1.2.1.toReal := measurable_fst.snd.fst.ennreal_toReal
  have hr : Measurable fun q : (ℝ × Part) × ℝ≥0 => q.1.1 := measurable_fst.fst
  have ht : Measurable fun q : (ℝ × Part) × ℝ≥0 => (q.2 : ℝ) := measurable_snd.coe_nnreal_real
  have e : {e | Good e} = ({e : ℝ × Part | 0 < e.1} ∩ {e | 0 < e.2.1} ∩ {e | e.2.1 ≠ ⊤} ∩ {e | 0 < e.2.2.1} ∩ {e | e.2.2.1 ≠ ⊤} ∩
      {e | 0 < tot e.2.2.2 0}) ∩
      ((⋂ κ : {κ : ℚ // 0 < κ}, {e | ∃ τ : ℝ≥0, (e, τ) ∈ {q : (ℝ × Part) × ℝ≥0 | |G q.1.2.2.2 q.2| = κ.1 ∨ |G q.1.2.2.2 q.2| = κ.1 * q.1.1}}ᶜ) ∩
      {e | ∃ τ : ℝ≥0, (e, τ) ∈ {q : (ℝ × Part) × ℝ≥0 | G q.1.2.2.2 q.2 ≠ 0 ∧ q.1.2.1.toReal ≤ q.2}}ᶜ ∩
      ⋂ i : {i : ℚ × ℚ // 0 ≤ i.1 ∧ i.1 < i.2}, ({e : ℝ × Part | (i.1.2 : ℝ) ≤ e.2.1.toReal}ᶜ ∪
        {e | ∃ τ : ℝ≥0, (e, τ) ∈ {q : (ℝ × Part) × ℝ≥0 | ((i.1.1 : ℝ) < q.2 ∧ (q.2 : ℝ) < i.1.2) ∧ G q.1.2.2.2 q.2 ≠ 0}})) := by
    ext e
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, not_exists, Subtype.forall, not_or, not_and, not_le, mem_union, Prod.forall]
    constructor
    · intro h
      exact ⟨⟨⟨⟨⟨⟨h.root, h.life_pos⟩, h.life_top⟩, h.area_pos⟩, h.area_top⟩, h.start⟩, ⟨h.free, h.last⟩,
        fun q r hq => by
          by_cases h1 : (r : ℝ) ≤ e.2.1.toReal
          · exact .inr (h.dense q r hq.1 hq.2 h1)
          · exact .inl (not_le.1 h1)⟩
    · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, ⟨h7, h8⟩, h9⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, fun q r hq hr h => (h9 q r ⟨hq, hr⟩).resolve_left (not_lt.2 h)⟩
  rw [e]
  refine .inter (MeasurableSet.nullMeasurableSet ?_) ((NullMeasurableSet.inter (.iInter fun κ => (proj _ ?_).compl) (proj _ ?_).compl).inter
    (.iInter fun i => .union (MeasurableSet.nullMeasurableSet ?_) (proj _ ?_)))
  · refine ((((MeasurableSet.inter ?_ ?_).inter ?_).inter ?_).inter ?_).inter ?_
    · exact measurableSet_lt measurable_const measurable_fst
    · exact measurableSet_lt measurable_const measurable_snd.fst
    · exact (measurable_snd.fst (measurableSet_singleton ⊤)).compl
    · exact measurableSet_lt measurable_const measurable_snd.snd.fst
    · exact (measurable_snd.snd.fst (measurableSet_singleton ⊤)).compl
    · exact measurableSet_lt measurable_const ((P1311.tot_measurable 0).comp measurable_snd.snd.snd)
  · exact (measurableSet_eq_fun hG.abs measurable_const).union (measurableSet_eq_fun hG.abs (measurable_const.mul hr))
  · exact (measurableSet_eq_fun hG measurable_const).compl.inter (measurableSet_le hl ht)
  · exact (measurableSet_le measurable_const measurable_snd.fst.ennreal_toReal).compl
  · exact ((measurableSet_lt measurable_const ht).inter (measurableSet_lt ht measurable_const)).inter
      (measurableSet_eq_fun hG measurable_const).compl

variable {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}

/-- The nodes of a typical pair of fans are good. -/
theorem fan_good {q : ℝ × (Bool → Z)} (hq : Typical Φ q) (hr : 0 < q.1) (s : Bool) (a : List ℕ) (n : ℕ) (d : Bool) :
    Good (q.1, part (P661.nodeLim Φ n q.1 d (q.2 s) a)) := by
  have hreg := (hq.pair s).1.regular a
  have hL : 0 < q.1 * Φ.size (q.2 s) a := mul_pos hr (P660.size_pos (hq.pair s).2.1 a [])
  have hlife : (ENNReal.ofReal (q.1 * Φ.size (q.2 s) a * (Φ.path (q.2 s) a).1.toReal)).toReal =
      q.1 * Φ.size (q.2 s) a * (Φ.path (q.2 s) a).1.toReal :=
    ENNReal.toReal_ofReal (mul_nonneg hL.le ENNReal.toReal_nonneg)
  set l := q.1 * Φ.size (q.2 s) a with hl
  have hlp : 0 < l * (Φ.path (q.2 s) a).1.toReal := mul_pos hL (ENNReal.toReal_pos hreg.1.ne' hreg.2.1.ne)
  have hstart : tot (P661.limPath (Φ.path (q.2 s) a) l) 0 = l := by
    unfold tot
    rw [P661.limPath_start, (hq.pair s).1.one, mul_one]
  have hc : 0 < Real.toNNReal l⁻¹ := Real.toNNReal_pos.2 (inv_pos.2 hL)
  have hcL : Real.toNNReal l⁻¹ * Real.toNNReal l = 1 := by
    rw [← Real.toNNReal_mul (inv_pos.2 hL).le, inv_mul_cancel₀ hL.ne', Real.toNNReal_one]
  refine ⟨hr, ENNReal.ofReal_pos.2 hlp, ENNReal.ofReal_ne_top, ?_, ENNReal.ofReal_ne_top, ?_, ?_, ?_, ?_⟩
  · refine ENNReal.ofReal_pos.2 (mul_pos (pow_pos hL 2) ?_)
    exact ((hq.pair s).2.1 a).1.1.2.2.2.1
  · change 0 < tot (P661.limPath (Φ.path (q.2 s) a) l) 0
    rw [hstart]; exact hL
  · intro κ hκ τ
    have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
    change |G (P661.limPath (Φ.path (q.2 s) a) l) τ| ≠ κ ∧ |G (P661.limPath (Φ.path (q.2 s) a) l) τ| ≠ κ * q.1
    rcases P1311.jump_scaled hreg hL τ with h | ⟨k, h⟩
    · rw [h, abs_zero]
      exact ⟨hκ'.ne, (mul_pos hκ' hr).ne⟩
    · rw [h, hl, mul_assoc]
      refine ⟨hq.long s κ hκ a k, fun h3 => hq.unit s κ hκ a k ?_⟩
      rw [mul_comm (κ : ℝ)] at h3
      exact mul_left_cancel₀ hr.ne' h3
  · intro τ hτ
    change (τ : ℝ) < (ENNReal.ofReal (l * (Φ.path (q.2 s) a).1.toReal)).toReal
    rw [hlife]
    obtain ⟨k, b, hk⟩ := P1379.jump_of_ne hreg (L := l) hτ
    have hJ : IsJump (Φ.path (q.2 s) a) (Real.toNNReal l⁻¹ * τ, b) := ((P142.isJumpEnumeration.2 _).1 _).2 ⟨k, hk⟩
    have h2 := hJ.2.1
    rw [← ENNReal.coe_toNNReal hreg.2.1.ne, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_mul,
      Real.coe_toNNReal _ (inv_pos.2 hL).le, inv_mul_lt_iff₀ hL] at h2
    exact h2
  · intro i r hi hir hrl
    change (r : ℝ) ≤ (ENNReal.ofReal (l * (Φ.path (q.2 s) a).1.toReal)).toReal at hrl
    rw [hlife] at hrl
    change ∃ σ : ℝ≥0, _ ∧ G (P661.limPath (Φ.path (q.2 s) a) l) σ ≠ 0
    have hi' : (0:ℝ) ≤ i := by exact_mod_cast hi
    have hir' : (i:ℝ) < r := by exact_mod_cast hir
    obtain ⟨m, h1, h2⟩ := exists_between hir'
    let u : ℝ≥0 := ⟨i, hi'⟩
    let τ' : ℝ≥0 := ⟨m, hi'.trans h1.le⟩
    have ht : ((Real.toNNReal l⁻¹ * τ' : ℝ≥0) : ℝ≥0∞) < (Φ.path (q.2 s) a).1 := by
      rw [← ENNReal.coe_toNNReal hreg.2.1.ne, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, NNReal.coe_mul,
        Real.coe_toNNReal _ (inv_pos.2 hL).le, inv_mul_lt_iff₀ hL]
      exact h2.trans_le hrl
    have hu : u < τ' := h1
    obtain ⟨w, ⟨h3, h4⟩, h5⟩ := P472.jumps_dense (hq.clock s a) .left (mul_lt_mul_of_pos_left hu hc) ht
    have hw : Real.toNNReal l⁻¹ * (Real.toNNReal l * w) = w := by rw [← mul_assoc, hcL, one_mul]
    refine ⟨Real.toNNReal l * w, ⟨?_, ?_⟩, ?_⟩
    · rw [← hw] at h3; exact NNReal.coe_lt_coe.2 (lt_of_mul_lt_mul_left h3 zero_le)
    · rw [← hw] at h4; exact (NNReal.coe_lt_coe.2 (lt_of_mul_lt_mul_left h4 zero_le)).trans h2
    · obtain ⟨k, hk⟩ := ((P142.isJumpEnumeration.2 _).1 _).1 h5
      have h6 := P1379.jump_at hreg hL (τ := Real.toNNReal l * w) (b := .left) (n := k) (by rw [hw]; exact hk)
      refine abs_pos.1 ?_
      rw [h6]
      exact mul_pos hL (P660.jump_pos (by rw [hk]; rfl))

end CriticalFK.P1160
