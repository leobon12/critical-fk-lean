import CriticalFK.P201EvMeas
import CriticalFK.P201Typed

/-! P201: change of the sign and of the constant of a random open set with two values. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open QuantumZipper (zeroGFFTestCov)
open scoped ENNReal Classical ComplexConjugate
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {a b : ℝ} {D : Ω → Set ℂ} {m : Ω → ℂ → ℝ}

theorem gc_neg (O : Set ℂ) (f : ℂ → ℝ) (Φ : HTest) : gc O (fun z => -f z) Φ = conj (gc O f Φ) := by
  unfold gc
  rw [← Complex.exp_conj]
  congr 1
  rw [show (fun z => -f z * Φ z) = fun z => -(f z * Φ z) from funext fun z => neg_mul _ _,
    integral_neg]
  simp only [map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast; ring

/-- The negative of the field. -/
theorem rgn_neg (h : Rgn P a b D m) : Rgn P b a D fun ω z => -m ω z where
  op := h.op
  sub := h.sub
  comp := h.comp
  mm := h.mm.neg
  bd := by
    obtain ⟨B, hB⟩ := h.bd
    exact ⟨B, fun ω z => by rw [abs_neg]; exact hB ω z⟩
  two ω z hz := by
    rcases h.two ω z hz with e | e
    · right; rw [e, neg_neg]
    · left; rw [e]
  lc ω := (h.lc ω).neg
  full := h.full
  ni := h.ni
  mgc Φ := by
    simp only [gc_neg]
    exact Complex.continuous_conj.measurable.comp (h.mgc Φ)
  id Φ := by
    simp only [gc_neg]
    rw [integral_conj, h.id Φ, ← gc_neg]
    simp

theorem meas_mem_D (ho : ∀ ω, IsOpen (D ω)) (hc : ∀ K, IsCompact K → MeasurableSet {ω | K ⊆ D ω}) :
    MeasurableSet {q : Ω × ℂ | q.2 ∈ D q.1} := by
  have e : {q : Ω × ℂ | q.2 ∈ D q.1} = ⋃ (n : ℕ) (k : ℕ),
      {ω | closedBall (denseSeq ℂ n) (1 / ((k : ℝ) + 1)) ⊆ D ω} ×ˢ
        ball (denseSeq ℂ n) (1 / ((k : ℝ) + 1)) := by
    ext ⟨ω, z⟩
    simp only [mem_ofPred_eq, mem_iUnion, mem_prod]
    constructor
    · intro hz
      obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (ho ω) z hz
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
      have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      obtain ⟨n, hn⟩ := (denseRange_denseSeq ℂ).exists_dist_lt z hk0
      refine ⟨n, k, fun y hy => hb ?_, hn⟩
      rw [mem_ball]
      have h1 : dist y (denseSeq ℂ n) ≤ _ := hy
      have h2 := dist_triangle y (denseSeq ℂ n) z
      rw [dist_comm (denseSeq ℂ n) z] at h2
      linarith
    · rintro ⟨n, k, h1, h2⟩; exact h1 (ball_subset_closedBall h2)
  rw [e]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun k =>
    (hc _ (isCompact_closedBall _ _)).prod measurableSet_ball

theorem int_test (Φ : HTest) (O : Set ℂ) : Integrable (fun z => Φ z) (volume.restrict O) :=
  (Φ.continuous.integrable_of_hasCompactSupport Φ.hasCompactSupport).integrableOn

theorem gc_add {O : Set ℂ} (hO : IsOpen O) {f : ℂ → ℝ} (hf : ContinuousOn f O) {B : ℝ}
    (hB : ∀ z, |f z| ≤ B) (y : ℝ) (Φ : HTest) :
    gc O (fun z => f z + y) Φ = gc O f Φ * Complex.exp (Complex.I * ((y * ∫ z in O, Φ z : ℝ) : ℂ)) := by
  have h1 : Integrable (fun z => f z * Φ z) (volume.restrict O) :=
    (int_test Φ O).bdd_mul (hf.aestronglyMeasurable hO.measurableSet) (ae_of_all _ hB)
  have h2 : ∫ z in O, (f z + y) * Φ z = (∫ z in O, f z * Φ z) + y * ∫ z in O, Φ z := by
    rw [← integral_const_mul, ← integral_add h1 ((int_test Φ O).const_mul y)]
    exact integral_congr_ae (ae_of_all _ fun z => by ring)
  unfold gc
  rw [h2, ← Complex.exp_add]
  congr 1
  push_cast; ring

/-- The addition of a constant to a random set whose mean is constant. -/
theorem rgn_add (ho : ∀ ω, IsOpen (D ω)) (hs : ∀ ω, D ω ⊆ H)
    (hc : ∀ K, IsCompact K → MeasurableSet {ω | K ⊆ D ω}) (hm : Measurable fun q : Ω × ℂ => m q.1 q.2)
    (hb : ∃ B, ∀ ω z, |m ω z| ≤ B) (ht : ∀ ω, ∀ z ∈ D ω, m ω z = -a ∨ m ω z = b)
    (hl : ∀ ω, ContinuousOn (m ω) (D ω)) (hf : ∀ᵐ ω ∂P, volume (H \ D ω) = 0)
    (hn : ∀ᵐ ω ∂P, NI H (D ω)) (hg : ∀ Φ : HTest, Measurable fun ω => gc (D ω) (m ω) Φ) {y : ℝ}
    (hi : ∀ Φ : HTest, ∫ ω, gc (D ω) (m ω) Φ ∂P = gc H (fun _ => y) Φ) :
    Rgn P (a + y) (b - y) D fun ω z => m ω z - y := by
  obtain ⟨B, hB⟩ := hb
  have hkey : ∀ ω (Φ : HTest), gc (D ω) (fun z => m ω z - y) Φ = gc (D ω) (m ω) Φ *
      Complex.exp (Complex.I * ((-y * ∫ z in D ω, Φ z : ℝ) : ℂ)) := fun ω Φ =>
    gc_add (ho ω) (hl ω) (hB ω) (-y) Φ
  refine ⟨ho, hs, hc, hm.sub_const y, ⟨B + |y|, fun ω z => (abs_sub _ _).trans (by linarith [hB ω z])⟩,
    fun ω z hz => ?_, fun ω => (hl ω).sub continuousOn_const, hf, hn, fun Φ => ?_, fun Φ => ?_⟩
  · rcases ht ω z hz with e | e <;> rw [e]
    · left; ring
    · right; ring
  · simp only [hkey]
    refine (hg Φ).mul (Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp
      (Measurable.const_mul ?_ _)).const_mul _))
    have h1 : Measurable fun q : Ω × ℂ => {q : Ω × ℂ | q.2 ∈ D q.1}.indicator (fun q => Φ q.2) q :=
      (Φ.continuous.measurable.comp measurable_snd).indicator (meas_mem_D ho hc)
    have h2 := (h1.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
    have e : (fun ω => ∫ z in D ω, Φ z) = fun ω => ∫ z, {q : Ω × ℂ | q.2 ∈ D q.1}.indicator
        (fun q => Φ q.2) (ω, z) := by
      funext ω
      rw [← integral_indicator (ho ω).measurableSet]
      rfl
    rw [e]; exact h2
  · have h3 : ∀ᵐ ω ∂P, gc (D ω) (fun z => m ω z - y) Φ = gc (D ω) (m ω) Φ *
        Complex.exp (Complex.I * ((-y * ∫ z in H, Φ z : ℝ) : ℂ)) := by
      filter_upwards [hf] with ω hω
      have e : ∫ z in D ω, Φ z = ∫ z in H, Φ z :=
        setIntegral_congr_set (((hs ω).eventuallyLE).antisymm (ae_le_set.2 hω))
      rw [hkey, e]
    have h4 := gc_add QuantumZipper.isOpen_H (f := fun _ => y) continuousOn_const (B := |y|)
      (fun _ => le_rfl) (-y) Φ
    rw [integral_congr_ae h3, integral_mul_const, hi Φ]
    refine h4.symm.trans ?_
    simp only [add_neg_cancel]
    rfl

end

/-- **The random set of a typed tree with a constant boundary value.** -/
theorem Typed.rgn' {T : Tr} {p : Ps} {m : ℕ} {τ : Nd → Ty} {B : ℝ} (hT : Typed T p τ m) (h : T.Ok B)
    {y : ℝ} (h0 : T.x0 = (y, y)) (hN : ∀ ν, ∀ᵐ c ∂(T.S ν).law, NI H ((T.S ν).reg c)) :
    Rgn T.P (p.a + y) (p.b - y) (T.rg (Typed.Nf p τ m)) fun ω z => T.vf (Typed.Nf p τ m) ω z - y := by
  have hleaf : ∀ {ω ν}, T.bd (Typed.Nf p τ m) ω ν → m ≤ ν.length ∧ p.Leaf (τ ν) := fun hν => not_not.1 hν.1.2
  have hvl : ∀ {ω ν}, T.bd (Typed.Nf p τ m) ω ν → T.vl ν = ((τ ν).x, (τ ν).x) := fun {ω ν} hν => by
    obtain ⟨h1, h2, -⟩ := hleaf hν
    rw [hT.vl ν h1]
    have key : ∀ t : Ty, t.k = .P → p.yl t = (t.x, t.x) := fun ⟨k, x⟩ h => by
      obtain rfl : k = .P := h
      rfl
    exact key _ h2
  have hsum := fun ω Φ => h.sum_eq (A := Typed.Nf p τ m) (ω := ω) (fun ν hν => by rw [hvl hν]) Φ
  refine rgn_add (h.rg_open _) (h.rg_sub _) (fun K hK => ?_) (h.mvf _) ⟨B, h.vf_le _⟩ (fun ω z hz => ?_)
    (h.vf_cont _) (hT.full h) ?_ (fun Φ => ?_) (fun Φ => ?_)
  · exact meas_compact (F := T.ch) (fun ν => h.gd ν) (fun ν => h.mch ν)
      (A := fun ν => {ω | T.bd (Typed.Nf p τ m) ω ν}) (fun ν => (MeasurableSet.const _).inter (h.mex ν)) hK
  · obtain ⟨ν, hν, hz⟩ := h.mem_cl hz
    rw [h.vf_eq hz, hvl hν]
    exact (hleaf hν).2.2
  · have hpr := fun ν => (h ν).prob
    have h1 : ∀ᵐ ω ∂T.P, ∀ ν, NI H ((T.S ν).reg (ω ν)) := ae_all_iff.2 fun ν =>
      (measurePreserving_eval_infinitePi (fun ν => (T.S ν).law) ν).quasiMeasurePreserving.ae (hN ν)
    filter_upwards [hT.full h, h1] with ω h2 h3 using h.ni h2 h3
  · simp only [← hsum]
    exact Complex.measurable_exp.comp (Measurable.tsum fun ν => h.mterm Φ _ ν)
  · simp only [← hsum]
    rw [hT.id h Φ, exp_ee, h0, V_id]
    congr 1
    funext z; exact two_same y _

/-- The event does not see the constant. -/
theorem Ev_sub {D : Set ℂ} {m : ℂ → ℝ} {w : ℂ} {v y : ℝ} {K : Set Sph} :
    Ev D (fun z => m z - y) w (v - y) K ↔ Ev D m w v K := by
  unfold Ev; simp

theorem Ev_neg {D : Set ℂ} {m : ℂ → ℝ} {w : ℂ} {v : ℝ} {K : Set Sph} :
    Ev D (fun z => -m z) w (-v) K ↔ Ev D m w v K := by
  unfold Ev; simp

end CriticalFK.P201
