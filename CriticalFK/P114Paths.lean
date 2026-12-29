import CriticalFK.P114Swallow
import MoT.S15A22B
import MoT.S22G10A
import MoT.S15A1A
import MoT.Pf.S18_N7m
import CriticalFK.P105Excursion

/-! P114: `Str` and `Lone` as events on continuous drivers. The second path of a pair is the gap. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
namespace CriticalFK.P114
open MoT.S15A22 (Dr gp measurable_gp measurable_ev gp_absorb gp_congr)
open QuantumZipper.RS (shiftDrive)

variable {w : Dr} {a b x y : ℝ} {s t r : ℝ≥0}

/-- The driver on the line. -/
def ln (w : Dr) : ℝ → ℝ := fun s => w s.toNNReal

theorem ln_cont (w : Dr) : Continuous (ln w) := w.continuous.comp continuous_real_toNNReal
theorem ln_zero (h : w 0 = 0) : ln w 0 = 0 := by simpa [ln] using h

theorem al_iff (h : w 0 = 0) (hy : 0 < y) : gp y w t ≠ 0 ↔ Alv (ln w) y t := by
  rw [alv_alive (ln_cont w) (ln_zero h) hy, Ne, MoT.S15A22.gp_eq_zero_iff hy, not_not]; rfl

theorem al_iff' (h : w 0 = 0) (hy : 0 < y) : gp y w t = 0 ↔ ¬ Alv (ln w) y t := by
  rw [← al_iff h hy, not_not]

theorem gp_le_of (h : gp x w t ≠ 0) (hx : 0 ≤ x) (hs : s ≤ t) : gp x w s ≠ 0 := fun k => h (gp_absorb hx hs k)

/-! ### Strictly increasing swallowing times -/

def StrQ (a b : ℝ) : Set Dr := {w | ∀ q q' : ℚ, a < q → q < q' → (q' : ℝ) < b →
  ∃ n : ℕ, gp q' w (S05.rationalTime n) ≠ 0 ∧ gp q w (S05.rationalTime n) = 0}

theorem gpc_meas (x : ℝ) (t : ℝ≥0) : MeasurableSet {w : Dr | gp x w t = 0} :=
  (measurable_gp measurable_const measurable_id measurable_const) (measurableSet_singleton 0)

theorem strQ_meas (a b : ℝ) : MeasurableSet (StrQ a b) := by
  have : StrQ a b = ⋂ q : ℚ, ⋂ q' : ℚ, {w | a < q → q < q' → (q' : ℝ) < b →
      ∃ n : ℕ, gp q' w (S05.rationalTime n) ≠ 0 ∧ gp q w (S05.rationalTime n) = 0} := by
    ext w; simp only [StrQ, mem_ofPred_eq, mem_iInter]
  rw [this]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun q' => ?_
  by_cases h : a < q ∧ q < q' ∧ (q' : ℝ) < b
  · have : {w : Dr | a < q → q < q' → (q' : ℝ) < b → ∃ n : ℕ, gp q' w (S05.rationalTime n) ≠ 0 ∧ gp q w (S05.rationalTime n) = 0} =
        ⋃ n : ℕ, {w : Dr | gp q' w (S05.rationalTime n) = 0}ᶜ ∩ {w : Dr | gp q w (S05.rationalTime n) = 0} := by
      ext w; simp only [mem_ofPred_eq, h.1, h.2.1, h.2.2, true_imp_iff, mem_iUnion, mem_inter_iff, mem_compl_iff]
    rw [this]
    exact MeasurableSet.iUnion fun n => (gpc_meas _ _).compl.inter (gpc_meas _ _)
  · have : {w : Dr | a < q → q < q' → (q' : ℝ) < b → ∃ n : ℕ, gp q' w (S05.rationalTime n) ≠ 0 ∧ gp q w (S05.rationalTime n) = 0} = univ :=
      eq_univ_of_forall fun w h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h
    rw [this]; exact MeasurableSet.univ

theorem strQ_iff (h : w 0 = 0) (ha : 0 ≤ a) : w ∈ StrQ a b ↔ Str (ln w) a b := by
  constructor
  · intro hw q q' h1 h2 h3
    obtain ⟨r, r1, r2⟩ := exists_rat_btwn h2
    obtain ⟨r', r1', r2'⟩ := exists_rat_btwn r2
    obtain ⟨n, n1, n2⟩ := hw r r' (h1.trans r1) (by exact_mod_cast r1') (r2'.trans h3)
    have p0 := ha.trans_lt h1
    have p1 := p0.trans r1
    have p2 := p1.trans r1'
    refine ⟨S05.rationalTime n, NNReal.coe_nonneg _, ?_, fun k => ?_⟩
    · exact alv_mono_pos (ln_cont w) (ln_zero h) (NNReal.coe_nonneg _) p2 r2'.le ((al_iff h p2).1 n1)
    · exact (al_iff' h p1).1 n2 (alv_mono_pos (ln_cont w) (ln_zero h) (NNReal.coe_nonneg _) p0 r1.le k)
  · intro hw q q' h1 h2 h3
    obtain ⟨t, ht, t1, t2⟩ := hw q q' h1 (by exact_mod_cast h2) h3
    have p0 : (0 : ℝ) < q := ha.trans_lt h1
    have p1 : (0 : ℝ) < q' := p0.trans (by exact_mod_cast h2)
    lift t to ℝ≥0 using ht
    have k1 := (al_iff h p1).2 t1
    have k2 := (al_iff' h p0).2 t2
    -- a rational time a little later
    have ho : {s : ℝ≥0 | gp q' w s ≠ 0} ∈ 𝓝 t := (isOpen_ne_fun (gp (q' : ℝ) w).continuous continuous_const).mem_nhds k1
    obtain ⟨c, hc, hsub⟩ := exists_Ico_subset_of_mem_nhds ho ⟨t + 1, lt_add_one t⟩
    obtain ⟨n, hn⟩ := P105.rational_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hc)
    exact ⟨n, hsub ⟨hn.1.le, hn.2⟩, gp_absorb p0.le hn.1.le k2⟩

/-! ### A point swallowed alone at a zero of the second path -/

/-- `x` is swallowed alone at the time `r`, and `r` is a zero of the gap. -/
def LonQ : Set (((Dr × Dr) × ℝ) × ℝ≥0) := {p | p.1.1.2 p.2 = 0 ∧ gp p.1.2 p.1.1.1 p.2 = 0 ∧
  (∀ n : ℕ, S05.rationalTime n < p.2 → gp p.1.2 p.1.1.1 (S05.rationalTime n) ≠ 0) ∧ ∀ q : ℚ, p.1.2 < q → gp q p.1.1.1 p.2 ≠ 0}

theorem lonQ_meas : MeasurableSet LonQ := by
  have hw : Measurable fun p : ((Dr × Dr) × ℝ) × ℝ≥0 => p.1.1.1 := measurable_fst.fst.fst
  have hz : Measurable fun p : ((Dr × Dr) × ℝ) × ℝ≥0 => p.1.1.2 := measurable_fst.fst.snd
  have hx : Measurable fun p : ((Dr × Dr) × ℝ) × ℝ≥0 => p.1.2 := measurable_fst.snd
  have : LonQ = {p | p.1.1.2 p.2 = 0} ∩ ({p | gp p.1.2 p.1.1.1 p.2 = 0} ∩
      ((⋂ n : ℕ, ({p | S05.rationalTime n < p.2}ᶜ ∪ {p | gp p.1.2 p.1.1.1 (S05.rationalTime n) = 0}ᶜ)) ∩
        ⋂ q : ℚ, ({p | p.1.2 < (q : ℝ)}ᶜ ∪ {p | gp q p.1.1.1 p.2 = 0}ᶜ))) := by
    ext p
    simp only [LonQ, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or, Ne]
  rw [this]
  refine ((MoT.S15A22.measurable_atT hz measurable_snd) (measurableSet_singleton 0)).inter
    (((measurable_gp hx hw measurable_snd) (measurableSet_singleton 0)).inter
      ((MeasurableSet.iInter fun n => ?_).inter (MeasurableSet.iInter fun q => ?_)))
  · exact (measurableSet_lt measurable_const measurable_snd).compl.union
      ((measurable_gp hx hw measurable_const) (measurableSet_singleton 0)).compl
  · exact (measurableSet_lt hx measurable_const).compl.union
      ((measurable_gp measurable_const hw measurable_snd) (measurableSet_singleton 0)).compl

theorem lonQ_iff {z : Dr} (h : w 0 = 0) (hx : 0 < x) : (((w, z), x), r) ∈ LonQ ↔ z r = 0 ∧ Lone (ln w) x r := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h2' := (al_iff' h hx).1 h2
    refine ⟨h1, ⟨?_, fun s hs => ?_, h2'⟩, fun y hy => ?_⟩
    · rcases r.coe_nonneg.eq_or_lt with k | k
      · refine absurd ?_ h2'
        rw [← k, alv_iff (ln_cont w) (ln_zero h) hx.ne' le_rfl, MoT.S22G10.fwdHull_zero (ln_cont w)]
        simp
      · exact k
    · obtain ⟨hs0, hs1⟩ := hs
      lift s to ℝ≥0 using hs0
      obtain ⟨n, hn⟩ := P105.rational_dense.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (by exact_mod_cast hs1 : s < r))
      exact (al_iff h hx).1 (gp_le_of (h3 n hn.2) hx.le hn.1.le)
    · obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show x < y from hy)
      exact alv_mono_pos (ln_cont w) (ln_zero h) r.coe_nonneg (hx.trans q1) q2.le ((al_iff h (hx.trans q1)).1 (h4 q q1))
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, (al_iff' h hx).2 h2.2.2, fun n hn => (al_iff h hx).2 (h2.2.1 _ ⟨NNReal.coe_nonneg _, by exact_mod_cast hn⟩),
      fun q hq => (al_iff h (hx.trans hq)).2 (h3 q hq)⟩

/-- The event that `x` is swallowed alone at a zero of the gap, before `N`. -/
def Hx (N : ℝ≥0) (x : ℝ) : Set (Dr × Dr) := {q | ∃ r, r ≤ N ∧ ((q, x), r) ∈ LonQ}
def HxJ : Set ((Dr × Dr) × ℝ) := {q | ∃ r, (q, r) ∈ LonQ}

theorem hx_meas (N : ℝ≥0) (x : ℝ) (ν : Measure (Dr × Dr)) [SFinite ν] : NullMeasurableSet (Hx N x) ν :=
  MoT.Pf.S18_N7m.nullMeasurableSet_proj ν (E := {p : (Dr × Dr) × ℝ≥0 | p.2 ≤ N ∧ ((p.1, x), p.2) ∈ LonQ})
    ((measurableSet_le measurable_snd measurable_const).inter
      (lonQ_meas.preimage ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)))

theorem hxJ_meas (ν : Measure ((Dr × Dr) × ℝ)) [SFinite ν] : NullMeasurableSet HxJ ν :=
  MoT.Pf.S18_N7m.nullMeasurableSet_proj ν lonQ_meas

theorem hx_iff {z : Dr} {N : ℝ≥0} (h : w 0 = 0) (hx : 0 < x) :
    (w, z) ∈ Hx N x ↔ ∃ r ≤ N, z r = 0 ∧ Lone (ln w) x r :=
  exists_congr fun _ => and_congr_right fun _ => lonQ_iff h hx

theorem hxJ_iff {z : Dr} (h : w 0 = 0) (hx : 0 < x) :
    ((w, z), x) ∈ HxJ ↔ ∃ r : ℝ≥0, z r = 0 ∧ Lone (ln w) x r := exists_congr fun _ => lonQ_iff h hx

/-- Swallowing in a dilated driver. -/
theorem alv_dil {c : ℝ≥0} (hc : 0 < c) (h : w 0 = 0) (hy : 0 < y) :
    Alv (ln (MoT.S15A1.dil c w)) (c * y) (c ^ 2 * t : ℝ≥0) ↔ Alv (ln w) y t := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 hc
  have h0 : MoT.S15A1.dil c w 0 = 0 := by
    show (c : ℝ) * w ((c ^ 2)⁻¹ * 0) = 0
    rw [mul_zero, h, mul_zero]
  rw [← al_iff h0 (mul_pos hc' hy), ← al_iff h hy, MoT.S15A1.gp_dil hc]
  simp [hc'.ne']

theorem str_dil {c : ℝ≥0} (hc : 0 < c) (h : w 0 = 0) (ha : 0 ≤ a) :
    Str (ln (MoT.S15A1.dil c w)) (c * a) (c * b) ↔ Str (ln w) a b := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 hc
  constructor
  · intro hS q q' h1 h2 h3
    obtain ⟨t, ht, t1, t2⟩ := hS (c * q) (c * q') (by gcongr) (by gcongr) (by gcongr)
    lift t to ℝ≥0 using ht
    have e : c ^ 2 * ((c ^ 2)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity) t
    rw [← e] at t1 t2
    exact ⟨_, NNReal.coe_nonneg _, (alv_dil hc h ((ha.trans_lt h1).trans h2)).1 t1, fun k => t2 ((alv_dil hc h (ha.trans_lt h1)).2 k)⟩
  · intro hS q q' h1 h2 h3
    have d : ∀ q : ℝ, (c : ℝ) * (q / c) = q := fun q => by field_simp
    obtain ⟨t, ht, t1, t2⟩ := hS (q / c) (q' / c) (by rw [lt_div_iff₀ hc', mul_comm]; exact h1) (by gcongr)
      (by rw [div_lt_iff₀ hc', mul_comm]; exact h3)
    lift t to ℝ≥0 using ht
    have p : 0 < q / c := ha.trans_lt (by rw [lt_div_iff₀ hc', mul_comm]; exact h1)
    refine ⟨(c ^ 2 * t : ℝ≥0), NNReal.coe_nonneg _, ?_, fun k => t2 ?_⟩
    · rw [← d q']; exact (alv_dil hc h (p.trans (by gcongr))).2 t1
    · rw [← d q] at k; exact (alv_dil hc h p).1 k

theorem lone_dil {c : ℝ≥0} (hc : 0 < c) (h : w 0 = 0) (hx : 0 < x) (hL : Lone (ln w) x r) :
    Lone (ln (MoT.S15A1.dil c w)) (c * x) (c ^ 2 * r : ℝ≥0) := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 hc
  refine ⟨⟨?_, fun s hs => ?_, fun k => hL.1.2.2 ((alv_dil hc h hx).1 k)⟩, fun y hy => ?_⟩
  · have := hL.1.1; push_cast; positivity
  · obtain ⟨s0, s1⟩ := hs
    lift s to ℝ≥0 using s0
    have e : c ^ 2 * ((c ^ 2)⁻¹ * s) = s := mul_inv_cancel_left₀ (by positivity) s
    have hlt : (c ^ 2)⁻¹ * s < r := by
      rw [inv_mul_lt_iff₀ (by positivity)]; exact_mod_cast s1
    have := (alv_dil hc h hx (t := (c ^ 2)⁻¹ * s)).2 (hL.1.2.1 _ ⟨NNReal.coe_nonneg _, by exact_mod_cast hlt⟩)
    rw [e] at this; exact this
  · have hxy : x < y / c := by rw [lt_div_iff₀ hc', mul_comm]; exact hy
    have := (alv_dil hc h (hx.trans hxy) (t := r)).2 (hL.2 _ hxy)
    rwa [mul_div_cancel₀ _ hc'.ne'] at this

end CriticalFK.P114
