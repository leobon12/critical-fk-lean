import CriticalFK.P1439Net
import CriticalFK.P365Hull
import CriticalFK.P301Strand
import Mathlib.MeasureTheory.Integral.CircleIntegral

/-! P1439: a separating compact set carries no logarithm; a simple closed curve without
logarithm surrounds zero, and its inside stays in every disk which contains the curve. -/
noncomputable section
open Set Topology unitInterval Metric
open QuantumZipper.CA.Topo (HasLogOn circleLoop)
open scoped Classical
namespace CriticalFK.P1439

theorem no_log_of_barrier {K : Set ℂ} (hK : IsCompact K) {ρ : ℝ} (hρ : 0 < ρ)
    (hKρ : K ⊆ ball 0 ρ)
    (h : ∀ p : C(I, ℂ), p 0 = 0 → p 1 ∉ ball (0 : ℂ) ρ → ∃ t, p t ∈ K) : ¬ HasLogOn id K := by
  rintro ⟨L, hL, e⟩
  have h0 : (0 : ℂ) ∉ K := fun h => Complex.exp_ne_zero _ (e 0 h)
  have hn : ‖(ρ : ℂ)‖ = ρ := by simp [abs_of_pos hρ]
  have hc := IGBlueprint.Lib.N28_1Fin.unsep_of_log hK hL e (p := (ρ : ℂ))
    (fun z hz => by rw [hn]; simpa using hKρ hz)
  have hpc : IsPathConnected (connectedComponentIn Kᶜ 0) :=
    (hK.isClosed.isOpen_compl.connectedComponentIn.isConnected_iff_isPathConnected).mp
      (isConnected_connectedComponentIn_iff.mpr h0)
  obtain ⟨γ, hγ⟩ := hpc.joinedIn 0 (mem_connectedComponentIn h0) _ hc
  obtain ⟨t, ht⟩ := h γ.toContinuousMap γ.source (by
    change γ 1 ∉ _
    rw [γ.target, mem_ball_zero_iff, hn]; exact lt_irrefl _)
  exact connectedComponentIn_subset _ _ (hγ t) ht

/-- A connected set off the frontier of an open set lies on one side. -/
theorem side {O C : Set ℂ} (hO : IsOpen O) (hC : IsPreconnected C)
    (h : Disjoint C (frontier O)) : C ⊆ O ∨ C ⊆ (closure O)ᶜ := by
  refine hC.subset_or_subset hO isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) fun x hx => ?_
  by_contra hn
  simp only [mem_union, not_or, mem_compl_iff, not_not] at hn
  exact disjoint_left.1 h hx (by rw [hO.frontier_eq]; exact ⟨hn.2, hn.1⟩)

theorem range_circle : range (circleLoop 1) = sphere (0 : ℂ) 1 := by
  ext z; constructor
  · rintro ⟨t, rfl⟩; simp [circleLoop]
  · intro hz
    have : z ∈ sphere (0 : ℂ) |1| := by simpa using hz
    rw [← image_circleMap_Ioc] at this
    obtain ⟨θ, hθ, rfl⟩ := this
    have hp := Real.two_pi_pos
    refine ⟨⟨θ / (2 * Real.pi), div_nonneg hθ.1.le hp.le, (div_le_one hp).2 hθ.2⟩, ?_⟩
    change circleMap 0 1 (2 * Real.pi * (θ / (2 * Real.pi))) = _
    rw [mul_div_cancel₀ _ hp.ne']

theorem exists_inside (c : C(I, ℂ)) (hc : c 0 = c 1) (hi : InjOn c (Iio (1 : I)))
    (hlog : ¬ HasLogOn id (range c)) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (h1 : Disjoint (ball 0 r) (range c)) (h2 : range c ⊆ ball 0 R) :
    ∃ O : Set ℂ, IsOpen O ∧ IsConnected O ∧ frontier O = range c ∧ ball 0 r ⊆ O ∧
      closure O ⊆ ball 0 R := by
  obtain ⟨G, hG⟩ := P03.simple_loop_schoenflies c hc hi
  have hsph : G '' sphere 0 1 = range c := by
    rw [← range_circle, ← range_comp]; exact congrArg range (funext hG)
  have hcl : closure (G '' ball 0 1) = G '' closedBall 0 1 := by
    rw [← G.image_closure, closure_ball _ one_ne_zero]
  have hfr : frontier (G '' ball 0 1) = range c := by
    rw [← G.image_frontier, frontier_ball _ one_ne_zero, hsph]
  have hopen : IsOpen (G '' ball 0 1) := G.isOpenMap _ isOpen_ball
  have h0 : (0 : ℂ) ∉ range c := fun h => disjoint_left.1 h1 (mem_ball_self hr) h
  have hcomp : IsCompact (G '' closedBall 0 1) := (isCompact_closedBall _ _).image G.continuous
  have hin : (0 : ℂ) ∈ G '' ball 0 1 := by
    by_contra hout
    apply hlog
    have hx : 1 < ‖G.symm 0‖ := by
      by_contra hle
      rcases lt_or_eq_of_le (not_lt.1 hle) with h | h
      · exact hout ⟨G.symm 0, by simpa using h, G.apply_symm_apply 0⟩
      · exact h0 (hsph ▸ ⟨G.symm 0, by simpa using h, G.apply_symm_apply 0⟩)
    -- the ray from the preimage of zero leaves every bounded set
    have hb : Bornology.IsBounded (G.symm '' closedBall 0 R) :=
      ((isCompact_closedBall _ _).image G.symm.continuous).isBounded
    obtain ⟨M, hM⟩ := hb.subset_closedBall (0 : ℂ)
    have hM0 : 0 ≤ |M| := abs_nonneg M
    let p : C(I, ℂ) := ⟨fun t => G ((1 + (t : ℝ) * |M| : ℝ) • G.symm 0), by fun_prop⟩
    have hnorm : ∀ t : I, 1 + (t : ℝ) * |M| ≤ ‖(1 + (t : ℝ) * |M| : ℝ) • G.symm 0‖ := by
      intro t
      have := mul_nonneg t.2.1 hM0
      rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      nlinarith
    have hl := P372.hasLog_of_escape (K := range c) (z := 0) (r := r / 2) (R := R)
      (isCompact_range c.continuous) hR.le (fun w hw => ⟨by
        have : w ∉ ball (0 : ℂ) r := fun h => disjoint_left.1 h1 h hw
        rw [mem_ball, not_lt] at this; linarith, h2 hw⟩) p (by simp [p, hr]) ?_ ?_
    · simpa [Function.id_def] using hl
    · by_contra hle
      have hm := hM ⟨p 1, by simpa using hle, rfl⟩
      have := hnorm 1
      simp only [p, ContinuousMap.coe_mk, G.symm_apply_apply, mem_closedBall_zero_iff] at hm
      have := le_abs_self M
      simp only [Set.Icc.coe_one, one_mul] at *
      linarith
    · intro t ht
      rw [← hsph] at ht
      obtain ⟨w, hw, he⟩ := ht
      have hw' := G.injective he
      have := hnorm t
      rw [← hw', mem_sphere_zero_iff_norm.1 hw] at this
      have h3 : (t : ℝ) * |M| = 0 := le_antisymm (by linarith) (mul_nonneg t.2.1 hM0)
      rw [h3, add_zero, one_smul] at hw'
      rw [← hw', mem_sphere_zero_iff_norm.1 hw] at hx
      exact lt_irrefl _ hx
  refine ⟨G '' ball 0 1, hopen, ?_, hfr, ?_, ?_⟩
  · exact ⟨⟨0, hin⟩, (convex_ball _ _).isPreconnected.image _ G.continuous.continuousOn⟩
  · rcases side hopen (convex_ball (0 : ℂ) r).isPreconnected (hfr ▸ h1) with h | h
    · exact h
    · exact (h (mem_ball_self hr) (subset_closure hin)).elim
  · have hd : Disjoint {u : ℂ | R ≤ dist u 0} (frontier (G '' ball 0 1)) := by
      rw [hfr, disjoint_left]; intro u hu hu'
      exact not_lt.2 (show R ≤ dist u 0 from hu) (h2 hu')
    rcases side hopen (P301.preconnected_outside 0 hR) hd with h | h
    · exfalso
      obtain ⟨M, hM⟩ := hcomp.isBounded.subset_closedBall (0 : ℂ)
      have h3 : ((R + |M| + 1 : ℝ) : ℂ) ∈ {u : ℂ | R ≤ dist u 0} := by
        change R ≤ dist _ _
        rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
        exact (by linarith [abs_nonneg M] : R ≤ R + |M| + 1).trans (le_abs_self _)
      have h4 := hM (hcl ▸ subset_closure (h h3))
      rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] at h4
      linarith [le_abs_self (R + |M| + 1), le_abs_self M]
    · intro u hu
      by_contra hn
      exact h (show R ≤ dist u 0 from not_lt.1 hn) hu

end CriticalFK.P1439
