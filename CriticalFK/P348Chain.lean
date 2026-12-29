import CriticalFK.P348Tilt
import CriticalFK.P348Pair
import CriticalFK.P348Meas

/-! P348: the chain of scales around one place. State: the walk, and the two coarse fields as harmonic functions on the fixed disk. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical BigOperators
namespace CriticalFK.P348
open MoT.S03S2 S10 S15

/-- A harmonic function seen at a scale smaller by 32 has half the oscillation. -/
theorem contract {ϱ κ m p : ℝ} (hκ : 0 < κ) (hκϱ : κ < ϱ) (hm : 32 ≤ m) {g : ℂ → ℝ}
    (hg : InnerProductSpace.HarmonicOnNhd g (points (Dk ϱ))) (hp : 0 ≤ p) (h : ∀ v : ℂ, ‖v‖ ≤ κ → |g v - g 0| ≤ p) :
    ∀ v : ℂ, ‖v‖ ≤ κ → |g (aff 0 (1 / m) v) - g 0| ≤ p / 2 := by
  intro v hv
  have hm0 : 0 < m := by linarith
  set y := aff 0 (1 / m) v with hy
  have hyn : ‖y‖ ≤ κ / 32 := by
    have h1 := dist_aff_center (z := 0) (s := 1 / m) (by positivity) v
    rw [dist_zero_right] at h1
    rw [h1, one_div, inv_mul_le_iff₀ hm0]
    have : κ ≤ m * (κ / 32) := by nlinarith
    linarith
  have hball : ∀ z ∈ Metric.closedBall (0 : ℂ) (κ / 32), ‖fderiv ℝ g z‖ ≤ 16 * p / κ := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hs : ∀ y ∈ Metric.ball z (κ / 2), ‖y‖ ≤ κ := fun y hy => by
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have : ‖y‖ ≤ ‖y - z‖ + ‖z‖ := by simpa using norm_add_le (y - z) z
      linarith
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have h1 := LQGMetric.MQ.norm_fderiv_le_of_harmonic (g := g) (w := z) (a := g 0) (s := κ / 2) (by positivity)
      (show 0 < p + ε * κ / 16 by positivity) (fun y hy => hg y (mem_Dk.2 ((hs y hy).trans_lt hκϱ)))
      (fun y hy => (h y (hs y hy)).trans (le_add_of_nonneg_right (by positivity)))
    refine h1.trans (le_of_eq ?_)
    field_simp; ring
  have hd : ∀ z ∈ Metric.closedBall (0 : ℂ) (κ / 32), DifferentiableAt ℝ g z := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    exact (HarmonicAt.analyticAt (hg z (mem_Dk.2 (by linarith)))).differentiableAt
  have h2 := (convex_closedBall (0 : ℂ) (κ / 32)).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := g) hd hball
    (Metric.mem_closedBall_self (by positivity)) (by rw [Metric.mem_closedBall, dist_zero_right]; exact hyn)
  rw [Real.norm_eq_abs, sub_zero] at h2
  refine h2.trans ?_
  calc 16 * p / κ * ‖y‖ ≤ 16 * p / κ * (κ / 32) := mul_le_mul_of_nonneg_left hyn (by positivity)
    _ = p / 2 := by field_simp; ring

/-- The data of a chain: the walk constants, the local window, the tests, the good labels, the label of level l, the heights, the
places of the shells and of the circles. -/
structure Ch (e : Env) (V : Type*) where
  P : Par
  U : Window
  t : ShellTests U V
  G : Finset ℤ
  lab : ℕ → ℤ
  τ : ℤ → ℝ
  vc : ℕ → ℂ
  Vs : ℕ → Finset ℂ

/-- The states. -/
abbrev Env.Q (e : Env) := St × (Fld e.D × Fld e.D)

namespace Ch
variable {e : Env} {V : Type*} (C : Ch e V)

/-- The walk noise. -/
def ξ (z : e.Z) : ℝ := 2 * e.T - e.a z.1.1

/-- One step. -/
def nx (j : ℕ) (q : e.Q) (z : e.Z) : e.Q :=
  (C.P.next q.1 (ξ z) (e.Nf (C.Vs j) z.1),
    (MoT.S03F1.comp e.D (aff 0 (1 / e.m)) (q.2.1 + z.1.1), MoT.S03F1.comp e.D (aff 0 (1 / e.m)) (q.2.2 + z.1.2)))

/-- The local pair of the shell of label i at scale j. -/
def read (j : ℕ) (i : ℤ) (q : Fld e.D × Fld e.D) (z : Fld e.D × Fld e.D) : LocalPair C.U :=
  (shift (MoT.S03F1.comp C.U (aff (C.vc j) 1) (q.1 + z.1)) (C.τ i - 2 * e.T * j),
    reduceField commonPeriod (MoT.S03F1.comp C.U (aff (C.vc j) 1) (q.2 + z.2)))

/-- The trial of label i at scale j fails. -/
def fails (j : ℕ) (i : ℤ) (q : Fld e.D × Fld e.D) (z : e.Z) : Prop := i ∈ C.G ∧ (C.read j i q z.1, z.2 i) ∈ failSet C.t i

/-- The trial of the level just passed fails. -/
def φ (j : ℕ) (q : e.Q) (z : e.Z) : Prop := C.fails j (C.lab (q.1.l - 1)) q.2 z

/-- The coarse fields are harmonic, and the walk is their value at the centre. -/
def HInv (j : ℕ) (q : e.Q) : Prop :=
  0 ≤ q.1.p ∧ ∃ g g' : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (points e.D) ∧ InnerProductSpace.HarmonicOnNhd g' (points e.D) ∧
      q.2 = (regular e.D g, regular e.D g') ∧ g 0 = 2 * e.T * j - q.1.x ∧
      ∀ v : ℂ, ‖v‖ ≤ e.κ → |g v - g 0| ≤ q.1.p ∧ |g' v - g' 0| ≤ q.1.p

/-- The invariant. -/
def Inv (j : ℕ) (q : e.Q) : Prop :=
  C.P.Inv q.1 ∧ (q.1.fr → 1 ≤ q.1.l ∧ |q.1.x - C.P.u (q.1.l - 1)| ≤ C.P.w / 8) ∧ HInv j q

/-- The conditions on the data; δ is the bound of a trial for the noise law. -/
structure Ok [MeasurableSpace V] (M' : ℝ → ℝ) (mm : ℝ) (δ : ℝ≥0∞) : Prop where
  good : Good C.P e.T mm
  hm : M' (C.P.θ + 1 + 2) ≤ mm ∧ M' (C.P.Θ + 2) ≤ mm ∧ M' (C.P.Θ + C.P.θ + 2) ≤ mm
  M0 : ∀ t, 0 ≤ M' t
  mom : ∀ t, 0 ≤ t → ∀ Vs, e.Off Vs → ∫⁻ p, ENNReal.ofReal (Real.exp (t * e.Nf Vs (e.w p.1, e.w p.2)))
    ∂(S01.diskLaw 0 e.ϱ).prod (S01.diskLaw 0 e.ϱ) ≤ ENNReal.ofReal (M' t)
  small : ∀ φ : Set e.Z, MeasurableSet φ → e.nu φ ≤ δ → e.nuT.real φ ≤ 1 / 4 / (C.P.Cw + 1)
  Vs : ∀ j, e.Off (C.Vs j)
  U : ∀ j, ∀ y ∈ points C.U, ‖C.vc j + y‖ < e.ϱ ∧ e.ϱ / e.m < ‖C.vc j + y‖
  lab : ∀ l, C.τ (C.lab l) = C.P.u l
  tB : C.t.Borel
  tr : ∀ j, ∀ i ∈ C.G, ∀ g g' : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (points e.D) → InnerProductSpace.HarmonicOnNhd g' (points e.D) →
    (∀ z : ℂ, ‖z‖ ≤ e.κ → |g z| ≤ C.P.w / 4) → (∀ z : ℂ, ‖z‖ ≤ e.κ → |g' z - g' 0| ≤ C.P.w / 4) →
    (((S01.diskLaw 0 e.ϱ).prod (S01.diskLaw 0 e.ϱ)).prod slotLaw) {p | (pairAt C.U (C.vc j)
      (regular e.D g + p.1.1, regular e.D g' + p.1.2), p.2) ∈ failSet C.t i} ≤ δ

theorem measurable_ξ : Measurable (ξ (e := e)) := (e.measurable_a.comp (measurable_fst.comp measurable_fst)).const_sub _

theorem nuT_ac : e.nuT ≪ e.nu := withDensity_absolutelyContinuous _ _

/-- The noise consists of harmonic parts. -/
def HarmZ (z : e.Z) : Prop :=
  (∃ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (points e.D) ∧
      MoT.S03F1.comp e.D (aff 0 (1 / e.m)) z.1.1 = regular e.D g ∧ (∀ v : ℂ, ‖v‖ ≤ e.κ → |g v| ≤ e.Y z.1.1) ∧ e.a z.1.1 = g 0) ∧
    ∃ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (points e.D) ∧
      MoT.S03F1.comp e.D (aff 0 (1 / e.m)) z.1.2 = regular e.D g ∧ (∀ v : ℂ, ‖v‖ ≤ e.κ → |g v| ≤ e.Y z.1.2) ∧ e.a z.1.2 = g 0

theorem nu_harm : ∀ᵐ z ∂e.nu, HarmZ z := by
  have hP := P53.disk_probability 0 e.hϱ
  have := e.prob_w
  have : StandardBorelSpace (Fld e.D) := LQGMetric.standardBorelSpace_distOn e.D
  let G : Fld e.D → Prop := fun k => ∃ g : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd g (points e.D) ∧
      MoT.S03F1.comp e.D (aff 0 (1 / e.m)) k = regular e.D g ∧ (∀ v : ℂ, ‖v‖ ≤ e.κ → |g v| ≤ e.Y k) ∧ e.a k = g 0
  have h1 : ∀ᵐ k ∂(S01.diskLaw 0 e.ϱ).map e.w, G k := MoT.S03F2.ae_law (p := G) e.patch.mw e.harm
  have h2 : ∀ᵐ p ∂((S01.diskLaw 0 e.ϱ).map e.w).prod ((S01.diskLaw 0 e.ϱ).map e.w), G p.1 ∧ G p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae h1).and (Measure.quasiMeasurePreserving_snd.ae h1)
  exact Measure.quasiMeasurePreserving_fst.ae h2

variable {C}

/-- The harmonic part of the invariant is kept. -/
theorem hinv_det (j : ℕ) (q : e.Q) (hq : HInv j q) {z : e.Z} (hz : HarmZ z) : HInv (j + 1) (C.nx j q z) := by
  obtain ⟨hp0, g, g', hg, hg', hr, h0, hosc⟩ := hq
  obtain ⟨⟨k, hk, hkr, hkY, hka⟩, ⟨k', hk', hkr', hkY', -⟩⟩ := hz
  have hs : ∀ p : Fld e.D × Fld e.D, 0 ≤ ∑ v ∈ C.Vs j, |quantumCircle p.1 v e.Ro| := fun p => Finset.sum_nonneg fun v _ => abs_nonneg _
  have hT' : (0 : ℝ) ≤ e.T := e.T.2
  have hN : 2 * e.Y z.1.1 + 2 * e.Y z.1.2 ≤ e.Nf (C.Vs j) z.1 := by
    unfold Env.Nf; linarith [hs z.1, abs_nonneg (e.a z.1.1)]
  have hY1 := e.patch.Y0 z.1.1; have hY2 := e.patch.Y0 z.1.2
  have hconf := e.conf
  have hcomp : ∀ {u : ℂ → ℝ}, InnerProductSpace.HarmonicOnNhd u (points e.D) →
      InnerProductSpace.HarmonicOnNhd (fun v => u (aff 0 (1 / e.m) v)) (points e.D) := fun hu y hy =>
    Lib.N4_1.harmonicAt_comp (hu _ (hconf.maps hy)) ((diff_aff 0 (1 / e.m)).analyticAt y)
  have hz0 : aff 0 (1 / e.m) 0 = 0 := by unfold aff; simp
  have hκ0 : 0 < e.κ := by linarith [e.hκ]
  have hn0 : ‖(0 : ℂ)‖ ≤ e.κ := by rw [norm_zero]; exact hκ0.le
  have e2 : (C.nx j q z).1.p = q.1.p / 2 + e.Nf (C.Vs j) z.1 := Par.next_p _ _ _
  refine ⟨by rw [e2]; linarith, fun v => g (aff 0 (1 / e.m) v) + k v, fun v => g' (aff 0 (1 / e.m) v) + k' v,
    fun y hy => (hcomp hg y hy).add (hk y hy), fun y hy => (hcomp hg' y hy).add (hk' y hy), ?_, ?_, fun v hv => ?_⟩
  · have c1 : ∀ {u : ℂ → ℝ}, InnerProductSpace.HarmonicOnNhd u (points e.D) → _ := fun hu => comp_reg' hconf (harm_cont hu)
    refine Prod.ext ?_ ?_
    · change MoT.S03F1.comp _ _ (q.2.1 + z.1.1) = _
      rw [comp_add' hconf, hr, hkr]
      simp only
      rw [c1 hg, reg_add' (harm_cont (hcomp hg)) (harm_cont hk)]
    · change MoT.S03F1.comp _ _ (q.2.2 + z.1.2) = _
      rw [comp_add' hconf, hr, hkr']
      simp only
      rw [c1 hg', reg_add' (harm_cont (hcomp hg')) (harm_cont hk')]
  · have e1 : (C.nx j q z).1.x = q.1.x + ξ z := by
      change (C.P.next _ _ _).x = _
      unfold Par.next; split_ifs <;> rfl
    rw [e1]
    simp only [hz0, h0, ← hka, ξ]; push_cast; ring
  · have b1 := contract hκ0 e.hκϱ e.hm hg hp0 (fun v hv => (hosc v hv).1) v hv
    have b2 := contract hκ0 e.hκϱ e.hm hg' hp0 (fun v hv => (hosc v hv).2) v hv
    have b3 := hkY v hv; have b4 := hkY 0 hn0; have b5 := hkY' v hv; have b6 := hkY' 0 hn0
    rw [e2]
    simp only [hz0]
    rw [abs_le] at b1 b2 b3 b4 b5 b6 ⊢
    refine ⟨⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith [b1.1, b1.2, b2.1, b2.2, b3.1, b3.2, b4.1, b4.2, b5.1, b5.2, b6.1, b6.2]

/-- **The invariant is kept.** -/
theorem inv_det (hw : 0 < C.P.w) (j : ℕ) (q : e.Q) (hq : C.Inv j q) {z : e.Z} (hz : HarmZ z) : C.Inv (j + 1) (C.nx j q z) := by
  obtain ⟨h1, h2, h3⟩ := hq
  have hN : 0 ≤ e.Nf (C.Vs j) z.1 := by
    have := e.patch.Y0 z.1.1; have := e.patch.Y0 z.1.2; have := abs_nonneg (e.a z.1.1)
    have hT' : (0 : ℝ) ≤ e.T := e.T.2
    have : 0 ≤ ∑ v ∈ C.Vs j, |quantumCircle z.1.1 v e.Ro| := Finset.sum_nonneg fun v _ => abs_nonneg _
    unfold Env.Nf; positivity
  refine ⟨Par.next_inv hw h1 hN, fun hfr => ?_, hinv_det j q h3 hz⟩
  · change (C.P.next _ _ _).fr at hfr
    change 1 ≤ (C.P.next _ _ _).l ∧ |(C.P.next _ _ _).x - C.P.u ((C.P.next _ _ _).l - 1)| ≤ _
    by_cases hp : C.P.d q.1 ≤ ξ z
    · rw [Par.next_eq_pass _ hp] at hfr ⊢
      have hfl : ⌊(ξ z - C.P.d q.1) / C.P.w⌋₊ = 0 := Nat.floor_eq_zero.2 (by
        rw [div_lt_one hw]; have : ξ z - C.P.d q.1 < C.P.w / 8 := hfr
        linarith)
      simp only [hfl]
      refine ⟨by omega, ?_⟩
      have e1 : q.1.x + ξ z - C.P.u (q.1.l + 1 + 0 - 1) = ξ z - C.P.d q.1 := by
        rw [show q.1.l + 1 + 0 - 1 = q.1.l by omega]; unfold Par.d; ring
      rw [e1, abs_of_nonneg (by linarith)]
      have : ξ z - C.P.d q.1 < C.P.w / 8 := hfr
      linarith
    · rw [Par.next_eq_stay _ hp] at hfr; exact hfr.elim
theorem inv_step [MeasurableSpace V] {M' : ℝ → ℝ} {mm : ℝ} {δ : ℝ≥0∞} (O : C.Ok M' mm δ) (j : ℕ) (q : e.Q) (hq : C.Inv j q) :
    ∀ᵐ z ∂e.nu, C.Inv (j + 1) (C.nx j q z) :=
  nu_harm.mono fun _ hz => inv_det (by linarith [O.good.ok.w]) j q hq hz

end Ch
end CriticalFK.P348
