import CriticalFK.P114Halt
import CriticalFK.P105Branch

/-! P114: either no interval of the real line has strictly increasing swallowing times, or almost surely all
intervals have, from the start and from every restart. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal
namespace CriticalFK.P114
open CriticalFK.S05
open MoT.S15A22 (Dr gp)
open MoT.S15A1 (aft dil)
open QuantumZipper.RS (shiftDrive)

variable {κ : ℝ}

/-- What is used of the law of the branch. -/
structure Law (κ : ℝ) : Prop where
  lo : 8 / 3 < κ
  hi : κ < 4
  prob : IsProbabilityMeasure (branchLaw κ)
  nice : ∀ᵐ g ∂branchLaw κ, Nice g
  samp : P105.Samples κ
  rst : IndependentFieldRestart

theorem law_of (h : U4_4_exploration) (hR : IndependentFieldRestart) {γ : ℝ} (hγ : Subcritical γ) : Law (kappa γ) := by
  obtain ⟨h1, h2, -⟩ := h.2.2 γ hγ
  obtain ⟨a, b⟩ := (show 8 / 3 < kappa γ ∧ kappa γ < 4 from by
    have h0 : 0 < γ ^ 2 := by have := hγ.1; positivity
    have := hγ.2.1; have := hγ.2.2
    unfold kappa
    constructor
    · linarith
    · exact (pow_lt_pow_left₀ this hγ.1.le two_ne_zero).trans_eq (by norm_num))
  exact ⟨a, b, h2, ae_nice h hγ, P105.samples_of h hγ, hR⟩

/-! ### Scaling -/

/-- The law of the pair is invariant under dilation. -/
theorem Law.scale (L : Law κ) (i : Bool) {a : ℝ≥0} (ha : 0 < a) {B : Set (Dr × Dr)} (hB : MeasurableSet B) :
    branchLaw κ {g | pr i g ∈ B} = branchLaw κ {g | (dil a (pr i g).1, dil a (pr i g).2) ∈ B} := by
  have hP := L.prob
  obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, c = (a ^ 2)⁻¹ := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := by rw [hc]; positivity
  have hcs : (√(c : ℝ))⁻¹ = a := by
    rw [hc, NNReal.coe_inv, NNReal.coe_pow, Real.sqrt_inv, inv_inv]
    exact Real.sqrt_sq a.2
  have o1 := P105.oldS_law L.samp.1
  have o2 := P105.newS_law hc0 L.samp.1
  have m1 : AEMeasurable (fun q => branchGeometry κ (q.1, q.2.1)) (P105.pairLaw κ) :=
    AEMeasurable.comp_aemeasurable (g := branchGeometry κ) (by
      show AEMeasurable _ (Measure.map _ (P105.pairLaw κ)); rw [show Measure.map _ (P105.pairLaw κ) = _ from o1.map_eq]; exact L.samp.2.1) o1.measurable.aemeasurable
  have m2 : AEMeasurable (fun q => branchGeometry κ (P105.newS c q)) (P105.pairLaw κ) :=
    AEMeasurable.comp_aemeasurable (g := branchGeometry κ) (by
      show AEMeasurable _ (Measure.map _ (P105.pairLaw κ)); rw [show Measure.map _ (P105.pairLaw κ) = _ from o2]; exact L.samp.2.1) (P105.meas_newS c).aemeasurable
  have h1 : (P105.pairLaw κ).map (fun q => branchGeometry κ (q.1, q.2.1)) = branchLaw κ := by
    unfold branchLaw
    rw [← o1.map_eq, AEMeasurable.map_map_of_aemeasurable (by rw [o1.map_eq]; exact L.samp.2.1) o1.measurable.aemeasurable]
    rfl
  have h2 : (P105.pairLaw κ).map (fun q => branchGeometry κ (P105.newS c q)) = branchLaw κ := by
    unfold branchLaw
    rw [← o2, AEMeasurable.map_map_of_aemeasurable (by rw [o2]; exact L.samp.2.1) (P105.meas_newS c).aemeasurable]
    rfl
  have n1 := ae_of_ae_map m1 (h1.symm ▸ L.nice)
  have n2 := ae_of_ae_map m2 (h2.symm ▸ L.nice)
  have mB : MeasurableSet {g | pr i g ∈ B} := (pr_meas i) hB
  have mD : MeasurableSet {g | (dil a (pr i g).1, dil a (pr i g).2) ∈ B} := by
    have hd : Measurable (dil a) := MoT.S15A1.measurable_dil a
    exact ((hd.comp (pr_meas i).fst).prodMk (hd.comp (pr_meas i).snd)) hB
  have e1 : branchLaw κ {g | pr i g ∈ B} = P105.pairLaw κ {q | pr i (branchGeometry κ (P105.newS c q)) ∈ B} := by
    rw [← h2, Measure.map_apply_of_aemeasurable m2 mB]; rfl
  have e2 : branchLaw κ {g | (dil a (pr i g).1, dil a (pr i g).2) ∈ B} =
      P105.pairLaw κ {q | (dil a (pr i (branchGeometry κ (q.1, q.2.1))).1, dil a (pr i (branchGeometry κ (q.1, q.2.1))).2) ∈ B} := by
    rw [← h1, Measure.map_apply_of_aemeasurable m1 mD]; rfl
  rw [e1, e2]
  refine measure_congr ?_
  filter_upwards [n1, n2, P105.scal_ae hc0 L.samp] with q q1 q2 hq
  have : pr i (branchGeometry κ (P105.newS c q)) =
      (dil a (pr i (branchGeometry κ (q.1, q.2.1))).1, dil a (pr i (branchGeometry κ (q.1, q.2.1))).2) := by
    refine Prod.ext (ContinuousMap.ext fun t => ?_) (ContinuousMap.ext fun t => ?_)
    · show _ = (a : ℝ) * (pr i (branchGeometry κ (q.1, q.2.1))).1 ((a ^ 2)⁻¹ * t)
      rw [(q2.pr i t).1, (q1.pr i _).1, hq.driver, hcs, hc]; ring
    · show _ = (a : ℝ) * (pr i (branchGeometry κ (q.1, q.2.1))).2 ((a ^ 2)⁻¹ * t)
      rw [(q2.pr i t).2, (q1.pr i _).2, hq.driver, hq.force, hcs, hc]; ring
  exact propext (show pr i (branchGeometry κ (P105.newS c q)) ∈ B ↔ _ ∈ B by rw [this])

/-- The probability that `(0,b)` has strictly increasing swallowing times. -/
theorem Law.str_scale (L : Law κ) (i : Bool) {b : ℝ} (hb : 0 < b) :
    branchLaw κ {g | (pr i g).1 ∈ StrQ 0 b} = branchLaw κ {g | (pr i g).1 ∈ StrQ 0 1} := by
  have h := L.scale i (a := b.toNNReal) (Real.toNNReal_pos.2 hb) ((strQ_meas 0 b).preimage measurable_fst)
  refine h.trans (measure_congr (L.nice.mono fun g hg => propext ?_))
  have h0 := hg.pr0 i
  have h1 : dil b.toNNReal (pr i g).1 0 = 0 := by
    show (b.toNNReal : ℝ) * (pr i g).1 (_ * 0) = 0
    rw [mul_zero, h0, mul_zero]
  show dil b.toNNReal (pr i g).1 ∈ StrQ 0 b ↔ (pr i g).1 ∈ StrQ 0 1
  rw [strQ_iff h1 le_rfl, strQ_iff h0 le_rfl, ← str_dil (Real.toNNReal_pos.2 hb) h0 le_rfl, mul_zero, mul_one, Real.coe_toNNReal _ hb.le]

/-- Germs. -/
def EQ : Set Dr := ⋃ n : ℕ, StrQ 0 (1 / ((n : ℝ) + 1))

theorem EQ_meas : MeasurableSet EQ := MeasurableSet.iUnion fun _ => strQ_meas _ _

theorem strQ_mono {a b a' b' : ℝ} (ha : a ≤ a') (hb : b' ≤ b) : StrQ a b ⊆ StrQ a' b' := fun _ hw q q' h1 h2 h3 =>
  hw q q' (ha.trans_lt h1) h2 (h3.trans_le hb)

theorem Law.germ (L : Law κ) (i : Bool) : branchLaw κ {g | (pr i g).1 ∈ EQ} = branchLaw κ {g | (pr i g).1 ∈ StrQ 0 1} := by
  have hm : Monotone fun n : ℕ => {g | (pr i g).1 ∈ StrQ 0 (1 / ((n : ℝ) + 1))} := fun n m hnm g hg =>
    strQ_mono le_rfl (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)) hg
  have : {g | (pr i g).1 ∈ EQ} = ⋃ n : ℕ, {g | (pr i g).1 ∈ StrQ 0 (1 / ((n : ℝ) + 1))} := by ext g; simp [EQ]
  rw [this, hm.measure_iUnion]
  simp only [L.str_scale i (Nat.one_div_pos_of_nat), ciSup_const]

/-! ### The restart at the time at which a point is swallowed alone -/

/-- `x` is swallowed alone at a zero of the gap. -/
def Dm (x : ℝ) : Set (Dr × Dr) := ⋃ N : ℕ, Ae x N

theorem Dm_meas (x : ℝ) : MeasurableSet (Dm x) := MeasurableSet.iUnion fun _ => ae_meas _ _

theorem ae_lone {g : Geometry} (hg : Nice g) (i : Bool) {x : ℝ} (hx : 0 < x) {N : ℝ≥0} (h : pr i g ∈ Ae x N) :
    (pr i g).2 (stp x N (pr i g)) = 0 ∧ Lone (ln (pr i g).1) x (stp x N (pr i g)) := (lonQ_iff (hg.pr0 i) hx).1 h

theorem lone_unique {W : ℝ → ℝ} {x : ℝ} {r s : ℝ≥0} (h : Lone W x r) (h' : Lone W x s) : r = s := by
  rcases lt_trichotomy r s with k | k | k
  · exact absurd (h'.1.2.1 r ⟨r.2, by exact_mod_cast k⟩) h.1.2.2
  · exact k
  · exact absurd (h.1.2.1 s ⟨s.2, by exact_mod_cast k⟩) h'.1.2.2

theorem lone_aeP {p : Dr × Dr} (h0 : p.1 0 = 0) {x : ℝ} (hx : 0 < x) {r N : ℝ≥0} (hrN : r ≤ N) (hr : p.2 r = 0)
    (hL : Lone (ln p.1) x r) : p ∈ Ae x N := by
  have h1 : stp x N p = r := MoT.S08F.hit_eq (ff_zero.2 ⟨hr, Or.inl ((al_iff' h0 hx).2 hL.1.2.2)⟩) fun s hs h => by
    rcases (ff_zero.1 h).2 with k | k
    · exact (al_iff' h0 hx).1 k (hL.1.2.1 s ⟨s.2, by exact_mod_cast hs⟩)
    · exact absurd (hrN.trans k) (not_le.2 hs)
  show ((p, x), stp x N p) ∈ LonQ
  rw [h1]
  exact (lonQ_iff h0 hx).2 ⟨hr, hL⟩

theorem lone_ae {g : Geometry} (hg : Nice g) (i : Bool) {x : ℝ} (hx : 0 < x) {r N : ℝ≥0} (hrN : r ≤ N) (hr : (pr i g).2 r = 0)
    (hL : Lone (ln (pr i g).1) x r) : pr i g ∈ Ae x N := lone_aeP (hg.pr0 i) hx hrN hr hL

theorem dm_iff {g : Geometry} (hg : Nice g) (i : Bool) {x : ℝ} (hx : 0 < x) :
    pr i g ∈ Dm x ↔ ∃ r : ℝ≥0, r ∈ Zg g ∧ Lone (ln (pr i g).1) x r := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := mem_iUnion.1 h
    exact ⟨_, (hg.prZ i _).1 (ae_lone hg i hx hN).1, (ae_lone hg i hx hN).2⟩
  · rintro ⟨r, h1, h2⟩
    obtain ⟨N, hN⟩ := exists_nat_ge r
    exact mem_iUnion.2 ⟨N, lone_ae hg i hx hN ((hg.prZ i r).2 h1) h2⟩

/-- After the restart the swallowing times are again strictly increasing near zero. -/
theorem restart_germ {w : Dr} (h0 : w 0 = 0) {x b : ℝ} (hx : 0 < x) (hxb : x < b) (hS : w ∈ StrQ x b) {r : ℝ≥0}
    (hL : Lone (ln w) x r) : aft r w ∈ EQ := by
  obtain ⟨n, hn⟩ := Str.restart (ln_cont w) (ln_zero h0) hx hxb ((strQ_iff h0 hx.le).1 hS) hL
  have h1 : aft r w 0 = 0 := by rw [MoT.S15A1.aft_apply, add_zero, sub_self]
  refine mem_iUnion.2 ⟨n, (strQ_iff h1 le_rfl).2 ?_⟩
  intro q q' a1 a2 a3
  obtain ⟨t, ht, t1, t2⟩ := hn q q' a1 a2 a3
  have e : ∀ s, 0 ≤ s → ln (aft r w) s = shiftDrive (ln w) r s := fun s hs => by
    show w (r + s.toNNReal) - w r = w ((r : ℝ) + s).toNNReal - w (r : ℝ).toNNReal
    rw [Real.toNNReal_add r.coe_nonneg hs, Real.toNNReal_coe]
  have key : ∀ y, Alv (ln (aft r w)) y t ↔ Alv (shiftDrive (ln w) r) y t := fun y =>
    exists_congr fun v => InteractingSLE.isForwardSol_congr_drive e
  exact ⟨t, ht, (key q').2 t1, fun k => t2 ((key q).1 k)⟩

/-- **The restart inequality.** -/
theorem Law.ineq (L : Law κ) (i : Bool) {x b : ℝ} (hx : 0 < x) (hxb : x < b) :
    branchLaw κ {g | pr i g ∈ Dm x ∧ (pr i g).1 ∈ StrQ x b} ≤
      branchLaw κ {g | pr i g ∈ Dm x} * branchLaw κ {g | (pr i g).1 ∈ StrQ 0 1} := by
  have := L.prob
  have key : ∀ N : ℕ, branchLaw κ {g | Nice g ∧ pr i g ∈ Ae x N ∧ (pr i g).1 ∈ StrQ x b} ≤
      branchLaw κ {g | pr i g ∈ Dm x} * branchLaw κ {g | (pr i g).1 ∈ StrQ 0 1} := fun N => by
    refine le_trans (measure_mono (μ := branchLaw κ) (t := {g | pr i g ∈ Ae x N ∧ aft (stp x N (pr i g)) (pr i g).1 ∈ EQ}) fun g hg =>
      ⟨hg.2.1, restart_germ (hg.1.pr0 i) hx hxb hg.2.2 (ae_lone hg.1 i hx hg.2.1).2⟩) ?_
    rw [restart_ev L.rst L.lo L.hi L.nice i x N EQ_meas, L.germ i]
    exact mul_le_mul' (measure_mono (fun g hg => mem_iUnion.2 ⟨N, hg⟩)) le_rfl
  have hm : Monotone fun N : ℕ => {g | Nice g ∧ pr i g ∈ Ae x N ∧ (pr i g).1 ∈ StrQ x b} := fun N M h g hg => by
    obtain ⟨g1, g2, g3⟩ := hg
    have hl := ae_lone g1 i hx g2
    refine ⟨g1, ?_, g3⟩
    -- the stop is the time at which the point is swallowed
    have h1 : stp x M (pr i g) = stp x N (pr i g) := MoT.S08F.hit_eq (ff_zero.2 ⟨hl.1, Or.inl ((al_iff' (g1.pr0 i) hx).2 hl.2.1.2.2)⟩)
      fun s hs hz => by
        have h2 := MoT.S08I.hit_ne (f := ff x N (pr i g)) hs
        refine h2 (ff_zero.2 ⟨(ff_zero.1 hz).1, (ff_zero.1 hz).2.imp id fun k => le_trans (by exact_mod_cast h) k⟩)
    show ((pr i g, x), stp x M (pr i g)) ∈ LonQ
    rw [h1]; exact g2
  calc branchLaw κ {g | pr i g ∈ Dm x ∧ (pr i g).1 ∈ StrQ x b}
      ≤ branchLaw κ ({g | ¬ Nice g} ∪ ⋃ N : ℕ, {g | Nice g ∧ pr i g ∈ Ae x N ∧ (pr i g).1 ∈ StrQ x b}) := measure_mono fun g hg => by
        by_cases k : Nice g
        · obtain ⟨N, hN⟩ := mem_iUnion.1 hg.1
          exact Or.inr (mem_iUnion.2 ⟨N, k, hN, hg.2⟩)
        · exact Or.inl k
    _ ≤ branchLaw κ {g | ¬ Nice g} + branchLaw κ (⋃ N : ℕ, {g | Nice g ∧ pr i g ∈ Ae x N ∧ (pr i g).1 ∈ StrQ x b}) := measure_union_le _ _
    _ ≤ _ := by
        rw [ae_iff.1 L.nice, zero_add, hm.measure_iUnion]
        exact iSup_le key

end CriticalFK.P114
