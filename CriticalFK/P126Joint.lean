import CriticalFK.P126Point

/-! The comparison of two distances near all points of an open set, as a countable condition on a dense
sequence of points; its measurability. Joint measurability of a random distance at random points. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology LQGMetric IGBlueprint MoT
open scoped ENNReal
namespace CriticalFK.P126
open CriticalFK.S06 QuantumZipper.CA

/-- A dense sequence. -/
def den (i : ℕ) : ℂ := TopologicalSpace.denseSeq ℂ i

/-- On each compact part of `C` the distances `A`, `B` of near points of the dense sequence have the ratio `e^e`,
up to a factor close to one. -/
def Cmp (C : Set ℂ) (A B : ℂ → ℂ → ℝ≥0∞) (e : ℂ → ℝ) : Prop :=
  ∀ n k : ℕ, ∃ m : ℕ, ∀ i j : ℕ, den i ∈ exhaust C n → den j ∈ exhaust C n → dist (den i) (den j) < 1 / ((m : ℝ) + 1) →
    ex (e (den i) - 1 / ((k : ℝ) + 1)) * A (den i) (den j) ≤ B (den i) (den j) ∧
      B (den i) (den j) ≤ ex (e (den i) + 1 / ((k : ℝ) + 1)) * A (den i) (den j)

theorem meas_cmp {S : Type} [MeasurableSpace S] {C : Set ℂ} {A B : S → ℂ → ℂ → ℝ≥0∞} {e : S → ℂ → ℝ}
    (hA : ∀ x ∈ C, ∀ y ∈ C, Measurable fun s => A s x y) (hB : ∀ x ∈ C, ∀ y ∈ C, Measurable fun s => B s x y)
    (he : ∀ x ∈ C, Measurable fun s => e s x) : MeasurableSet {s | Cmp C (A s) (B s) (e s)} := by
  refine measurableSet_setOfPred.2 (Measurable.forall fun n => Measurable.forall fun k => Measurable.exists fun m =>
    Measurable.forall fun i => Measurable.forall fun j => ?_)
  by_cases h1 : den i ∈ exhaust C n
  swap; · simp only [h1, false_imp_iff]; exact measurable_const
  by_cases h2 : den j ∈ exhaust C n
  swap; · simp only [h2, false_imp_iff, imp_true_iff]; exact measurable_const
  by_cases h3 : dist (den i) (den j) < 1 / ((m : ℝ) + 1)
  swap; · simp only [h3, false_imp_iff, imp_true_iff]; exact measurable_const
  simp only [h1, h2, h3, true_imp_iff]
  have mA := hA _ (exhaust_subset C n h1) _ (exhaust_subset C n h2)
  have mB := hB _ (exhaust_subset C n h1) _ (exhaust_subset C n h2)
  have me := he _ (exhaust_subset C n h1)
  have mex : Measurable ex := ENNReal.measurable_ofReal.comp Real.measurable_exp
  exact measurableSet_setOfPred.1 ((measurableSet_le ((mex.comp (me.sub_const _)).mul mA) mB).inter
    (measurableSet_le mB ((mex.comp (me.add_const _)).mul mA)))

theorem cmp_congr {C : Set ℂ} {A A' B B' : ℂ → ℂ → ℝ≥0∞} {e e' : ℂ → ℝ} (hA : ∀ x ∈ C, ∀ y ∈ C, A x y = A' x y)
    (hB : ∀ x ∈ C, ∀ y ∈ C, B x y = B' x y) (he : ∀ x ∈ C, e x = e' x) (h : Cmp C A B e) : Cmp C A' B' e' := by
  intro n k
  obtain ⟨m, hm⟩ := h n k
  refine ⟨m, fun i j hi hj hd => ?_⟩
  have := hm i j hi hj hd
  have hi := exhaust_subset C n hi
  have hj := exhaust_subset C n hj
  rwa [hA _ hi _ hj, hB _ hi _ hj, he _ hi] at this

/-- The middle distance goes away; nothing is asked of it. -/
theorem cmp_trans {C : Set ℂ} {A B₁ B₂ : ℂ → ℂ → ℝ≥0∞} {e₁ e₂ : ℂ → ℝ} (h₁ : Cmp C A B₁ e₁) (h₂ : Cmp C A B₂ e₂) :
    Cmp C B₂ B₁ fun x => e₁ x - e₂ x := by
  intro n k
  obtain ⟨m₁, H₁⟩ := h₁ n (2 * k + 1)
  obtain ⟨m₂, H₂⟩ := h₂ n (2 * k + 1)
  refine ⟨max m₁ m₂, fun i j hi hj hd => ?_⟩
  have hle : ∀ m, m ≤ max m₁ m₂ → 1 / (((max m₁ m₂ : ℕ) : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := fun m hm =>
    one_div_le_one_div_of_le (by positivity) (by have : (m : ℝ) ≤ (max m₁ m₂ : ℕ) := by exact_mod_cast hm
                                                 linarith)
  obtain ⟨a1, a2⟩ := H₁ i j hi hj (hd.trans_le (hle _ (le_max_left _ _)))
  obtain ⟨b1, b2⟩ := H₂ i j hi hj (hd.trans_le (hle _ (le_max_right _ _)))
  have hk : (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) = 1 / ((k : ℝ) + 1) / 2 := by
    push_cast; field_simp; ring
  rw [hk] at a1 a2 b1 b2
  set δ := 1 / ((k : ℝ) + 1)
  set x := den i
  constructor
  · refine le_trans (mul_le_mul_right b2 _) (le_trans (le_of_eq ?_) a1)
    rw [← mul_assoc, ← ex_add]; congr 2; ring
  · refine le_trans a2 (le_trans (le_of_eq ?_) (mul_le_mul_right b1 _))
    rw [← mul_assoc, ← ex_add]; congr 2; ring

theorem ex_mono' {a b : ℝ} (h : a ≤ b) (x : ℝ≥0∞) : ex a * x ≤ ex b * x :=
  mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 h)) _

theorem cmp_of_near {C : Set ℂ} (hC : IsOpen C) {A B : ℂ → ℂ → ℝ≥0∞} {e : ℂ → ℝ} (he : ContinuousOn e C)
    (H : ∀ z ∈ C, Near (Pt A) (Pt B) z (e z)) : Cmp C A B e := by
  intro n k
  set ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε : 0 < ε := by positivity
  have h1 : ∀ z ∈ C, ∃ ρ > 0, ∀ x ∈ Metric.ball z ρ, ∀ y ∈ Metric.ball z ρ, ex (e x - ε) * A x y ≤ B x y ∧ B x y ≤ ex (e x + ε) * A x y := by
    intro z hz
    obtain ⟨ρ, hρ, h⟩ := near_pt.1 (H z hz) (ε / 2) (half_pos hε)
    obtain ⟨σ, hσ, h'⟩ := Metric.continuousAt_iff.1 (he.continuousAt (hC.mem_nhds hz)) (ε / 2) (half_pos hε)
    refine ⟨min ρ σ, lt_min hρ hσ, fun x hx y hy => ?_⟩
    obtain ⟨a1, a2⟩ := h x (Metric.ball_subset_ball (min_le_left _ _) hx) y (Metric.ball_subset_ball (min_le_left _ _) hy)
    have h3 := h' (Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_right _ _) hx))
    rw [Real.dist_eq] at h3
    have h4 := abs_lt.1 h3
    exact ⟨(ex_mono' (by linarith) _).trans a1, a2.trans (ex_mono' (by linarith) _)⟩
  choose! ρ hρ hρs using h1
  obtain ⟨δ, hδ, hs⟩ := lebesgue_number_lemma_of_metric (isCompact_exhaust C n) (c := fun z : C => Metric.ball (z : ℂ) (ρ z))
    (fun _ => Metric.isOpen_ball) fun z hz => mem_iUnion.2 ⟨⟨z, exhaust_subset C n hz⟩, Metric.mem_ball_self (hρ z (exhaust_subset C n hz))⟩
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m, fun i j hi hj hd => ?_⟩
  obtain ⟨z, hz⟩ := hs _ hi
  exact hρs z z.2 _ (hz (Metric.mem_ball_self hδ)) _ (hz (Metric.mem_ball'.2 (hd.trans hm)))

theorem near_of_cmp {C : Set ℂ} (hC : IsOpen C) {A B : ℂ → ℂ → ℝ≥0∞} {e : ℂ → ℝ} (he : ContinuousOn e C)
    (hA : ContinuousOn (fun p : ℂ × ℂ => A p.1 p.2) (C ×ˢ C)) (hB : ContinuousOn (fun p : ℂ × ℂ => B p.1 p.2) (C ×ˢ C))
    (h : Cmp C A B e) : ∀ z ∈ C, Near (Pt A) (Pt B) z (e z) := by
  intro z hz
  refine near_pt.2 fun ε hε => ?_
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hC.mem_nhds hz)
  obtain ⟨n, hn⟩ := exists_subset_exhaust hC (isCompact_closedBall z r) hrs
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨m, hm⟩ := h n k
  obtain ⟨σ, hσ, h'⟩ := Metric.continuousAt_iff.1 (he.continuousAt (hC.mem_nhds hz)) (ε / 2) (half_pos hε)
  set μ : ℝ := 1 / ((m : ℝ) + 1)
  have hμ : 0 < μ := by positivity
  set ρ := min (min r (μ / 2)) σ
  have hρ : 0 < ρ := lt_min (lt_min hr (half_pos hμ)) hσ
  have s1 : Metric.ball z ρ ⊆ Metric.closedBall z r :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans Metric.ball_subset_closedBall
  have s2 : ρ ≤ μ / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have s3 : ρ ≤ σ := min_le_right _ _
  set T : Set (ℂ × ℂ) := {p | ∃ i j, p = (den i, den j)} ∩ Metric.ball z ρ ×ˢ Metric.ball z ρ
  have hT : ∀ p ∈ T, ex (e z - ε) * A p.1 p.2 ≤ B p.1 p.2 ∧ B p.1 p.2 ≤ ex (e z + ε) * A p.1 p.2 := by
    rintro _ ⟨⟨i, j, rfl⟩, hi, hj⟩
    have hi : den i ∈ Metric.ball z ρ := hi
    have hj : den j ∈ Metric.ball z ρ := hj
    have hd : dist (den i) (den j) < μ := by
      have := dist_triangle_right (den i) (den j) z
      have := Metric.mem_ball.1 hi; have := Metric.mem_ball.1 hj; linarith
    obtain ⟨a1, a2⟩ := hm i j (hn (s1 hi)) (hn (s1 hj)) hd
    have h3 := h' (lt_of_lt_of_le (Metric.mem_ball.1 hi) s3)
    rw [Real.dist_eq] at h3
    have h4 := abs_lt.1 h3
    exact ⟨(ex_mono' (by linarith) _).trans a1, a2.trans (ex_mono' (by linarith) _)⟩
  have hD : DenseRange fun q : ℕ × ℕ => (den q.1, den q.2) :=
    (TopologicalSpace.denseRange_denseSeq ℂ).prodMap (TopologicalSpace.denseRange_denseSeq ℂ)
  have hTC : T ⊆ C ×ˢ C := fun p hp => ⟨hrs (s1 hp.2.1), hrs (s1 hp.2.2)⟩
  refine ⟨ρ, hρ, fun x hx y hy => ?_⟩
  have hcl : (x, y) ∈ closure T := by
    refine mem_closure_iff.2 fun o ho hxy => ?_
    obtain ⟨q, hq⟩ := hD.exists_mem_open (ho.inter (Metric.isOpen_ball.prod Metric.isOpen_ball)) ⟨(x, y), hxy, hx, hy⟩
    exact ⟨_, hq.1, ⟨q.1, q.2, rfl⟩, hq.2⟩
  have hxy : (x, y) ∈ C ×ˢ C := ⟨hrs (s1 hx), hrs (s1 hy)⟩
  have cA := (hA _ hxy).mono hTC
  have cB := (hB _ hxy).mono hTC
  have cM : ∀ a : ℝ, ContinuousWithinAt (fun p : ℂ × ℂ => ex a * A p.1 p.2) T (x, y) := fun a =>
    (ENNReal.continuous_const_mul (ex_top a)).continuousAt.comp_continuousWithinAt cA
  exact ⟨ContinuousWithinAt.closure_le hcl (cM _) cB fun p hp => (hT p hp).1,
    ContinuousWithinAt.closure_le hcl cB (cM _) fun p hp => (hT p hp).2⟩

/-- A version of a measurable family of distances which is measurable in the distance and the points. -/
theorem exists_joint {X : Type} [MeasurableSpace X] {D : X → ℂ → ℂ → ℝ≥0∞} (hD : ∀ y y', Measurable fun x => D x y y')
    {S : Set ℂ} (hS : S.Nonempty) : ∃ J : X → ℂ → ℂ → ℝ≥0∞, (Measurable fun q : X × ℂ × ℂ => J q.1 q.2.1 q.2.2) ∧
      ∀ x, ContinuousOn (fun p : ℂ × ℂ => D x p.1 p.2) (S ×ˢ S) → ∀ y ∈ S, ∀ y' ∈ S, J x y y' = D x y y' := by
  obtain ⟨y₀, h₀⟩ := hS
  let s : ℕ → SimpleFunc ℂ ℂ := SimpleFunc.approxOn id measurable_id S y₀ h₀
  refine ⟨fun x y y' => limsup (fun n => D x (s n y) (s n y')) atTop, Measurable.limsup fun n => ?_, fun x hx y hy y' hy' => ?_⟩
  · have := SimpleFunc.measurable_bind
      (((s n).comp (fun q : X × ℂ × ℂ => q.2.1) (measurable_fst.comp measurable_snd)).pair
        ((s n).comp (fun q : X × ℂ × ℂ => q.2.2) (measurable_snd.comp measurable_snd)))
      (fun b q => D q.1 b.1 b.2) fun b => (hD b.1 b.2).comp measurable_fst
    exact this
  · have t : ∀ v ∈ S, Tendsto (fun n => s n v) atTop (𝓝 v) := fun v hv =>
      SimpleFunc.tendsto_approxOn measurable_id h₀ (subset_closure hv)
    have m : ∀ n v, s n v ∈ S := fun n v => SimpleFunc.approxOn_mem measurable_id h₀ n v
    have h1 : Tendsto (fun n => (s n y, s n y')) atTop (𝓝[S ×ˢ S] (y, y')) :=
      tendsto_nhdsWithin_iff.2 ⟨(t y hy).prodMk_nhds (t y' hy'), Eventually.of_forall fun n => ⟨m n y, m n y'⟩⟩
    exact ((hx (y, y') ⟨hy, hy'⟩).tendsto.comp h1).limsup_eq

end CriticalFK.P126
