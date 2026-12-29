import CriticalFK.P114Once
import InteractingSLE.Spec.Supplement.LPProbReflect

/-! P114: the alternative for the swallowing times, by Fubini's theorem and the restart inequality. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace CriticalFK.P114
open CriticalFK.S05
open MoT.S15A22 (Dr gp)
open MoT.S15A1 (aft dil)

variable {κ : ℝ}

/-- The trace seen from the side `i`. -/
def trc (i : Bool) (g : Geometry) : ℝ≥0 → ℂ := if i then fun t => InteractingSLE.LP.reflectC (g.full t) else g.full

theorem trc_eq (i : Bool) (g : Geometry) {s t : ℝ≥0} : trc i g s = trc i g t ↔ g.full s = g.full t := by
  cases i
  · exact Iff.rfl
  · exact ⟨fun h => by have := congrArg InteractingSLE.LP.reflectC h; simpa [trc] using this, fun h => by
      show InteractingSLE.LP.reflectC (g.full s) = InteractingSLE.LP.reflectC (g.full t); rw [h]⟩

theorem Nice.prt {g : Geometry} (h : Nice g) (i : Bool) : InteractingSLE.IsGeneratingTrace (P114.pr i g).1 ⊤ (trc i g) := by
  cases i
  · have : ((P114.pr false g).1 : ℝ≥0 → ℝ) = g.driver := funext fun t => by rw [(h.pr false t).1]; exact one_mul _
    rw [this]; exact h.gen.gen
  · have : ((P114.pr true g).1 : ℝ≥0 → ℝ) = -g.driver := funext fun t => by rw [(h.pr true t).1]; exact neg_one_mul _
    rw [this]; exact InteractingSLE.LP.isGeneratingTrace_reflect h.gen.gen

theorem Nice.countable {g : Geometry} (h : Nice g) (i : Bool) {a b : ℝ} (ha : 0 ≤ a) (hS : (P114.pr i g).1 ∈ StrQ a b) :
    {x ∈ Ioo a b | P114.pr i g ∉ Dm x}.Countable := by
  refine (Str.lone (P114.pr i g).1.continuous (h.pr0 i) (h.prt i) h.closed (fun s t hst hno u hu v hv huv =>
    h.inj hst hno hu hv ((trc_eq i g).1 huv)) ha ((strQ_iff (h.pr0 i) ha).1 hS)).mono ?_
  rintro x ⟨hx, hx'⟩
  exact ⟨hx, fun k => hx' ((dm_iff h i (ha.trans_lt hx.1)).2 k)⟩

/-- For some point `x` of the interval the exceptional event is null. -/
theorem Law.fub (L : Law κ) (i : Bool) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ x ∈ Ioo a b, branchLaw κ {g | (pr i g).1 ∈ StrQ a b ∧ pr i g ∉ Dm x} = 0 := by
  have := L.prob
  let S : Set (Geometry × ℝ) := {p | p.2 ∈ Ioo a b ∧ (pr i p.1).1 ∈ StrQ a b ∧ pr i p.1 ∉ Dm p.2}
  have hS : MeasurableSet S := by
    have h1 : MeasurableSet {q : (Dr × Dr) × ℝ | q.1 ∈ Dm q.2} := by
      have : {q : (Dr × Dr) × ℝ | q.1 ∈ Dm q.2} = ⋃ N : ℕ, {q | q.1 ∈ Ae q.2 N} := by ext q; simp [Dm]
      rw [this]; exact MeasurableSet.iUnion fun N => ae_measJ N
    have h2 : Measurable fun p : Geometry × ℝ => (pr i p.1, p.2) := ((pr_meas i).comp measurable_fst).prodMk measurable_snd
    exact (measurable_snd measurableSet_Ioo).inter
      (((strQ_meas a b).preimage ((pr_meas i).fst.comp measurable_fst)).inter (h1.preimage h2).compl)
  have h1 : ((branchLaw κ).prod volume) S = 0 := (Measure.measure_prod_null hS).2 (L.nice.mono fun g hg => by
    by_cases k : (pr i g).1 ∈ StrQ a b
    · refine measure_mono_null (t := {x ∈ Ioo a b | pr i g ∉ Dm x}) (fun x hx => ⟨hx.1, hx.2.2⟩) ((hg.countable i ha k).measure_zero volume)
    · exact measure_mono_null (fun x hx => absurd hx.2.1 k) measure_empty)
  have h2 : ((volume : Measure ℝ).prod (branchLaw κ)) (Prod.swap ⁻¹' S) = 0 :=
    (Measure.measurePreserving_swap.measure_preimage hS.nullMeasurableSet).trans h1
  have h3 := (Measure.measure_prod_null (measurable_swap hS)).1 h2
  have h4 : (volume : Measure ℝ) (Ioo a b) ≠ 0 := by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.2 (sub_pos.2 hab)).ne'
  obtain ⟨x, hx, hx'⟩ := (frequently_ae_mem_iff.2 h4).and_eventually h3 |>.exists
  exact ⟨x, hx, measure_mono_null (fun g hg => show (g, x) ∈ S from ⟨hx, hg⟩) hx'⟩

/-- The driver has strictly increasing swallowing times on the whole half-line. -/
def AllS : Set Dr := ⋂ n : ℕ, StrQ 0 n

theorem allS_meas : MeasurableSet AllS := MeasurableSet.iInter fun _ => strQ_meas _ _

/-- **The alternative.** -/
theorem Law.dicho (L : Law κ) (i : Bool) :
    (∀ a b : ℝ, 0 ≤ a → a < b → ∀ᵐ g ∂branchLaw κ, (pr i g).1 ∉ StrQ a b) ∨ ∀ᵐ g ∂branchLaw κ, (pr i g).1 ∈ AllS := by
  have := L.prob
  have key : ∀ a b : ℝ, 0 ≤ a → a < b → ∃ x, 0 < x ∧ branchLaw κ {g | (pr i g).1 ∈ StrQ a b} ≤
      branchLaw κ {g | pr i g ∈ Dm x} * branchLaw κ {g | (pr i g).1 ∈ StrQ 0 1} := fun a b ha hab => by
    obtain ⟨x, hx, hx0⟩ := L.fub i ha hab
    refine ⟨x, ha.trans_lt hx.1, ?_⟩
    calc branchLaw κ {g | (pr i g).1 ∈ StrQ a b}
        ≤ branchLaw κ ({g | (pr i g).1 ∈ StrQ a b ∧ pr i g ∉ Dm x} ∪ {g | pr i g ∈ Dm x ∧ (pr i g).1 ∈ StrQ x b}) :=
          measure_mono fun g hg => by
            by_cases k : pr i g ∈ Dm x
            · exact Or.inr ⟨k, strQ_mono hx.1.le le_rfl hg⟩
            · exact Or.inl ⟨hg, k⟩
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := by rw [hx0, zero_add]; exact L.ineq i (ha.trans_lt hx.1) hx.2
  rcases eq_or_ne (branchLaw κ {g | (pr i g).1 ∈ StrQ 0 1}) 0 with h0 | h0
  · refine Or.inl fun a b ha hab => ?_
    obtain ⟨x, -, hx⟩ := key a b ha hab
    rw [h0, mul_zero] at hx
    exact measure_eq_zero_iff_ae_notMem.1 (le_antisymm hx zero_le)
  · right
    obtain ⟨x0, hx0, hx⟩ := key 0 1 le_rfl one_pos
    have h1 : 1 ≤ branchLaw κ {g | pr i g ∈ Dm x0} := by
      by_contra k
      have := ENNReal.mul_lt_mul_left h0 (measure_ne_top _ _) (not_le.1 k)
      rw [one_mul] at this
      exact absurd hx (not_le.2 this)
    have h2 : ∀ x : ℚ, 0 < x → ∀ᵐ g ∂branchLaw κ, pr i g ∈ Dm x := fun x hx => by
      have hx' : (0 : ℝ) < x := by exact_mod_cast hx
      have h3 := L.scale i (a := (x / x0).toNNReal) (Real.toNNReal_pos.2 (div_pos hx' hx0)) (Dm_meas x)
      have h4 : 1 ≤ branchLaw κ {g | pr i g ∈ Dm x} := by
        rw [h3]
        refine h1.trans (measure_mono_ae (L.nice.mono fun g hg hm => ?_))
        obtain ⟨r, r1, r2⟩ := (dm_iff hg i hx0).1 hm
        obtain ⟨a, ha⟩ : ∃ a, a = (x / x0).toNNReal := ⟨_, rfl⟩
        have hap : 0 < a := by rw [ha]; exact Real.toNNReal_pos.2 (div_pos hx' hx0)
        have hax : (a : ℝ) * x0 = x := by rw [ha, Real.coe_toNNReal _ (div_pos hx' hx0).le]; field_simp
        have r3 := lone_dil hap (hg.pr0 i) hx0 r2
        rw [hax] at r3
        obtain ⟨N, hN⟩ := exists_nat_ge (a ^ 2 * r)
        show (dil (x / x0).toNNReal _, dil (x / x0).toNNReal _) ∈ Dm x
        rw [← ha]
        refine mem_iUnion.2 ⟨N, lone_aeP (r := a ^ 2 * r) ?_ hx' hN ?_ r3⟩
        · show (a : ℝ) * (pr i g).1 (_ * 0) = 0; rw [mul_zero, hg.pr0 i, mul_zero]
        · show (a : ℝ) * (pr i g).2 ((a ^ 2)⁻¹ * (a ^ 2 * r)) = 0
          rw [inv_mul_cancel_left₀ (by positivity), (hg.prZ i r).2 r1, mul_zero]
      exact (prob_compl_eq_zero_iff ((pr_meas i) (Dm_meas x))).2 (le_antisymm prob_le_one h4)
    filter_upwards [L.nice, ae_all_iff.2 fun x : ℚ => ae_all_iff.2 (h2 x)] with g hg h3
    refine mem_iInter.2 fun n => (strQ_iff (hg.pr0 i) le_rfl).2 fun q q' a1 a2 a3 => ?_
    obtain ⟨r, b1, b2⟩ := exists_rat_btwn a2
    have hr : (0 : ℝ) < r := a1.trans b1
    obtain ⟨ρ, -, hL⟩ := (dm_iff hg i hr).1 (h3 r (by exact_mod_cast hr))
    exact ⟨ρ, ρ.2, hL.2 q' b2, fun k => hL.1.2.2 (alv_mono_pos (ln_cont _) (ln_zero (hg.pr0 i)) ρ.2 a1 b1.le k)⟩

/-- In the second case all restarts have it too. -/
theorem Law.all_restarts (L : Law κ) (i : Bool) (h : ∀ᵐ g ∂branchLaw κ, (pr i g).1 ∈ AllS) :
    ∀ᵐ g ∂branchLaw κ, ∀ n : ℕ, aft (zt i g (rationalTime n)) (pr i g).1 ∈ AllS :=
  have := L.prob
  ae_all_iff.2 fun _ => restart_zt L.rst L.lo L.hi L.nice i _ allS_meas h

end CriticalFK.P114
