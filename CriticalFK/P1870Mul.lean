import CriticalFK.P1433Algebra
import CriticalFK.P1433Sample
import IGBlueprint.Lib.N24_3LocalLaplacian
import MoT.S06P3B

/-! P1870: the multiplication chart `mulField (k, u)` depends continuously on u; a smooth shift seen in the chart, its pairing
and its energy. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1870
open S01 MoT.S03S2 P54

/-- The push of a test by the chart w ↦ v⁻¹ w. -/
def push (g : Test deletedPlane) (v w : ℂ) : ℝ := Complex.normSq v * g (v * w)

theorem contDiff_push (g : Test deletedPlane) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (Function.uncurry (push g)) := by
  have h1 : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun p : ℂ × ℂ => Complex.normSq p.1 := by
    have e : (fun p : ℂ × ℂ => Complex.normSq p.1) = fun p => Complex.reCLM p.1 * Complex.reCLM p.1 + Complex.imCLM p.1 * Complex.imCLM p.1 := by
      funext p; exact Complex.normSq_apply _
    rw [e]
    have a := Complex.reCLM.contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞)).comp (contDiff_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ))
    have b := Complex.imCLM.contDiff (n := ((⊤ : ℕ∞) : WithTop ℕ∞)).comp (contDiff_fst (𝕜 := ℝ) (E := ℂ) (F := ℂ))
    exact (a.mul a).add (b.mul b)
  exact h1.mul (g.contDiff.comp (contDiff_fst.mul contDiff_snd))

theorem is_push (g : Test deletedPlane) {u : ℂ} (hu : u ≠ 0) :
    Lib.N21_2Fin.IsPush (fun z => u * z) deletedPlane g (push g u⁻¹) := by
  refine ⟨fun y hy => ?_, fun z _ => ?_⟩
  · have h : u⁻¹ * y ∉ points deletedPlane := fun h => hy ⟨_, h, mul_inv_cancel_left₀ hu y⟩
    change _ * g (u⁻¹ * y) = 0
    rw [image_eq_zero_of_notMem_tsupport fun ht => h (g.tsupport_subset ht), mul_zero]
  · have d : deriv (fun z : ℂ => u * z) z = u := by simp
    change Complex.normSq u⁻¹ * g (u⁻¹ * (u * z)) * _ = _
    rw [d, inv_mul_cancel_left₀ hu, Complex.normSq_eq_norm_sq, norm_inv, mul_right_comm, ← mul_pow,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hu), one_pow, one_mul]

theorem mul_eval (k : CylinderField) {u : ℂ} (hu : u ≠ 0) {g ψ : Test deletedPlane} (h : ∀ w, ψ w = push g u⁻¹ w) :
    mulField (k, u) g = k ψ := by
  rw [mulField_eq _ hu]
  have e : (ψ : ℂ → ℝ) = push g u⁻¹ := funext h
  exact MoT.S06P3.comp_eval (conf_mul_deleted hu) (by rw [e]; exact is_push g hu) k

/-- **The chart is continuous in u**, for every distribution. -/
theorem tendsto_mul (k : CylinderField) (g : Test deletedPlane) {u : ℕ → ℂ} {u₀ : ℂ} (h0 : u₀ ≠ 0) (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun n => mulField (k, u n) g) atTop (𝓝 (mulField (k, u₀) g)) := by
  let t₀ : ℂ := u₀⁻¹
  have ht0 : t₀ ≠ 0 := inv_ne_zero h0
  have ht : Tendsto (fun n => (u n)⁻¹) atTop (𝓝 t₀) := hu.inv₀ h0
  have hr : 0 < ‖t₀‖ / 2 := half_pos (norm_pos_iff.2 ht0)
  let S := Metric.closedBall t₀ (‖t₀‖ / 2)
  have hS0 : ∀ x : S, (x : ℂ) ≠ 0 := fun x hx => by
    have := x.2
    rw [hx, Metric.mem_closedBall, dist_eq_norm, zero_sub, norm_neg] at this
    linarith
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let K : TopologicalSpace.Compacts ℂ := ⟨(fun p : ℂ × ℂ => p.1⁻¹ * p.2) '' (S ×ˢ tsupport (g : ℂ → ℝ)),
    ((isCompact_closedBall _ _).prod g.hasCompactSupport.isCompact).image_of_continuousOn
      ((continuousOn_fst.inv₀ fun p hp => hS0 ⟨p.1, hp.1⟩).mul continuousOn_snd)⟩
  have hKU : (K : Set ℂ) ⊆ points deletedPlane := by
    rintro _ ⟨⟨a, z⟩, ⟨ha, hz⟩, rfl⟩
    exact (P50.mem_deleted _).2 (mul_ne_zero (inv_ne_zero (hS0 ⟨a, ha⟩)) ((P50.mem_deleted _).1 (g.tsupport_subset hz)))
  have hs : ∀ x : S, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (push g (x : ℂ)) := fun x =>
    (contDiff_push g).comp (contDiff_const.prodMk contDiff_id)
  have hK : ∀ x : S, ∀ y ∉ (K : Set ℂ), push g (x : ℂ) y = 0 := by
    intro x y hy
    change _ * g ((x : ℂ) * y) = 0
    rw [image_eq_zero_of_notMem_tsupport fun ht => hy ⟨((x : ℂ), _), ⟨x.2, ht⟩, inv_mul_cancel_left₀ (hS0 x) y⟩, mul_zero]
  have hD : ∀ i : ℕ, Continuous fun p : S × ℂ => iteratedFDeriv ℝ i (push g (p.1 : ℂ)) p.2 := fun i =>
    (LQGMetric.continuous_iteratedFDeriv_snd (contDiff_push g) i).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hc := LQGMetric.continuous_testFamK K (fun (x : S) => push g (x : ℂ)) hs hK hD
  let Ψ : S → Test deletedPlane := fun x => TestFunction.ofSupportedInCLM ℝ hKU (LQGMetric.testFamK K _ hs hK x)
  have hΨ : Continuous fun x => k (Ψ x) := (map_continuous k).comp ((TestFunction.ofSupportedInCLM ℝ hKU).continuous.comp hc)
  have e : ∀ x : S, mulField (k, (x : ℂ)⁻¹) g = k (Ψ x) := fun x =>
    mul_eval k (inv_ne_zero (hS0 x)) fun w => by rw [inv_inv]; rfl
  let x₀ : S := ⟨t₀, Metric.mem_closedBall_self hr.le⟩
  let x : ℕ → S := fun n => if hn : (u n)⁻¹ ∈ S then ⟨(u n)⁻¹, hn⟩ else x₀
  have hev : ∀ᶠ n in atTop, (u n)⁻¹ ∈ S := ht.eventually (Metric.closedBall_mem_nhds t₀ hr)
  have hxe : ∀ᶠ n in atTop, (x n : ℂ) = (u n)⁻¹ := hev.mono fun n hn => by simp only [x, dite_eq_left hn]
  have hx : Tendsto x atTop (𝓝 x₀) := tendsto_subtype_rng.2 (ht.congr' (hxe.mono fun n hn => hn.symm))
  have h1 := (hΨ.tendsto x₀).comp hx
  have e0 : k (Ψ x₀) = mulField (k, u₀) g := by rw [← e x₀]; change mulField (k, u₀⁻¹⁻¹) g = _; rw [inv_inv]
  rw [e0] at h1
  refine h1.congr' (hxe.mono fun n hn => ?_)
  change k (Ψ (x n)) = _
  rw [← e, hn, inv_inv]

/-- The shift f in the chart of the point u: w ↦ f (u⁻¹ w). -/
def seen (f : Test deletedPlane) (u : ℂ) : ℂ → ℝ := fun w => f (u⁻¹ * w)

theorem seen_smooth (f : Test deletedPlane) (u : ℂ) : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (seen f u) :=
  f.contDiff.comp (contDiff_const.mul contDiff_id)

theorem seen_tsupport (f : Test deletedPlane) {u : ℂ} (hu : u ≠ 0) :
    tsupport (seen f u) = (fun w => u⁻¹ * w) ⁻¹' tsupport (f : ℂ → ℝ) :=
  tsupport_comp_eq_preimage (f : ℂ → ℝ) (Homeomorph.mulLeft₀ u⁻¹ (inv_ne_zero hu))

theorem seen_compact (f : Test deletedPlane) {u : ℂ} (hu : u ≠ 0) : HasCompactSupport (seen f u) :=
  f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ u⁻¹ (inv_ne_zero hu))

def seenTest (f : Test deletedPlane) {u : ℂ} (hu : u ≠ 0) : Test deletedPlane :=
  ⟨seen f u, seen_smooth f u, seen_compact f hu, by
    rw [seen_tsupport f hu]
    intro w hw
    exact (P50.mem_deleted w).2 fun h0 => (P50.mem_deleted _).1 (f.tsupport_subset hw) (by simp [h0])⟩

theorem mul_seen (k : CylinderField) (f : Test deletedPlane) {u : ℂ} (hu : u ≠ 0) :
    mulField (k + regular deletedPlane (seen f u), u) = mulField (k, u) + regular deletedPlane f := by
  rw [P1433.mul_add _ (seen_smooth f u).continuous hu]
  congr 2
  funext w
  change f (u⁻¹ * (u * w)) = f w
  rw [inv_mul_cancel_left₀ hu]

/-- **The pairing is conformally invariant.** -/
theorem pair_seen (k : CylinderField) (f : Test deletedPlane) {u : ℂ} (hu : u ≠ 0) :
    mulField (k, u) (dirTest f) = S16.dirichletPairing (seen f u) k := by
  change _ = k (dirTest (seenTest f hu))
  refine mul_eval k hu fun w => ?_
  rw [MoT.S03J1.dirTest_neg]
  change negLap (fun w => f (u⁻¹ * w)) w = Complex.normSq u⁻¹ * dirTest f (u⁻¹ * w)
  rw [MoT.S03J1.dirTest_neg]
  have h := Lib.N24_3.negLap_comp_local (U := univ) (V := univ) isOpen_univ isOpen_univ (f := (f : ℂ → ℝ))
    (G := fun w => u⁻¹ * w) (f.contDiff.of_le (by simp)).contDiffOn (by fun_prop) (mapsTo_univ _ _) (mem_univ w)
  have d : deriv (fun w : ℂ => u⁻¹ * w) w = u⁻¹ := by simp
  rw [d, ← Complex.normSq_eq_norm_sq] at h
  exact h

theorem energy_reg (f : Test deletedPlane) : S16.shiftEnergy f = regular deletedPlane f (dirTest f) := by
  rw [MoT.S03F4.regular_eval (f.continuous.locallyIntegrable.locallyIntegrableOn _), ← P354.energy f]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  change f z * negLap f z = _
  rw [← MoT.S03J1.dirTest_neg]

/-- **The energy is conformally invariant.** -/
theorem energy_seen (f : Test deletedPlane) {u : ℂ} (hu : u ≠ 0) : S16.shiftEnergy (seen f u) = S16.shiftEnergy f := by
  have h1 := energy_reg (seenTest f hu)
  have h2 := pair_seen (regular deletedPlane (seen f u)) f hu
  have h3 := mul_seen 0 f hu
  have h4 : mulField ((0 : CylinderField), u) = 0 := by
    rw [mulField_eq _ hu]
    refine MoT.S03S2.fext fun φ => ?_
    obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push (conf_mul_deleted hu).diff (conf_mul_deleted hu).inj (conf_mul_deleted hu).maps φ
    exact MoT.S06P3.comp_eval (conf_mul_deleted hu) hψ 0
  rw [zero_add, h4, zero_add] at h3
  rw [h3] at h2
  change S16.shiftEnergy (seen f u) = _ at h1
  rw [h1, energy_reg f, h2]
  rfl

end CriticalFK.P1870
