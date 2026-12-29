import CriticalFK.P541Budget
import CriticalFK.P351Quarter
import CriticalFK.P516Topology

/-! P541: density budgets of charts which converge to a Möbius map, continued: the rings of all sizes in all Möbius
charts, with a constant which depends on the ratio only, and the curves of positive advance. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal
namespace CriticalFK.P541
open CriticalFK.S15 CriticalFK.P30

/-- One ring for one chart which is close to the Möbius map N on a disc. -/
theorem ring_le {g N : ST2.Sphere ≃ₜ ST2.Sphere} (hN : ST2.IsMobius N) {x : ℂ} {r q : ℝ} (hr : 0 < r) (hq : 1 < q)
    (hnp : ∀ z ∈ Metric.closedBall x (q * r), (g.trans N.symm) (pt z) ≠ pole ∧
      ‖S16.planarVersion (g.trans N.symm) z - z‖ < r * ((q - 1) / 3)) :
    ENNReal.ofReal (((q - 1) / 3) ^ 2 / (Real.pi * ((1 + 2 * q) / 3) ^ 2)) ≤
      S16.imageEL g (S16.planarRing x r (q * r)) := by
  have h0 : ENNReal.ofReal (((q - 1) / 3) ^ 2 / (Real.pi * ((1 + 2 * q) / 3) ^ 2)) =
      ENNReal.ofReal ((r * ((q - 1) / 3)) ^ 2 / (Real.pi * (r * ((1 + 2 * q) / 3)) ^ 2)) := by
    congr 1; have := Real.pi_pos; field_simp
  rw [h0]
  refine (le_EL_runs x (R := r * ((1 + 2 * q) / 3)) (d := r * ((q - 1) / 3)) (by nlinarith) (by nlinarith)).trans ?_
  rw [← EL_mobius hN]
  have e : S16.imageEL g (S16.planarRing x r (q * r)) = extremalLength (X := ST2.Sphere) roundArea
    (S16.mappedFamily g (S16.planarRing x r (q * r))) := P703.EL_metric _ _
  rw [e]
  refine P30.comparison' (X := ST2.Sphere) roundArea ?_
  rintro _ ⟨γ, hγ, rfl⟩
  have hγ' : γ ∈ crossingFamily (X := ST2.Sphere) (pt '' {z | r < dist z x ∧ dist z x < q * r})
    (pt '' Metric.sphere x r) (pt '' Metric.sphere x (q * r)) := hγ
  rw [crossing_lift] at hγ'
  obtain ⟨p, ⟨h0, h1, h2⟩, rfl⟩ := hγ'
  have h0' : dist (p ⟨0, by norm_num⟩) x = r := h0
  have h1' : dist (p ⟨1, by norm_num⟩) x = q * r := h1
  have hrq : r < q * r := by nlinarith
  have hin : ∀ t, p t ∈ Metric.closedBall x (q * r) := by
    intro t
    rcases eq_or_lt_of_le t.2.1 with h | h
    · have : t = ⟨0, by norm_num⟩ := Subtype.ext h.symm
      rw [this, Metric.mem_closedBall, h0']; exact hrq.le
    rcases eq_or_lt_of_le t.2.2 with h' | h'
    · have : t = ⟨1, by norm_num⟩ := Subtype.ext h'
      rw [this, Metric.mem_closedBall, h1']
    · exact Metric.mem_closedBall.2 (h2 t h h').2.le
  let u : Curve ℂ := ⟨fun t => S16.planarVersion (g.trans N.symm) (p t), continuous_iff_continuousAt.2 fun t =>
    ContinuousAt.comp (g := val) (f := fun t => (g.trans N.symm) (pt (p t))) (continuousAt_val (hnp _ (hin t)).1)
      ((g.trans N.symm).continuous.comp (isOpenEmbedding_pt.continuous.comp p.continuous)).continuousAt⟩
  have hu : ∀ t, N (pt (u t)) = g (pt (p t)) := fun t => by
    have : (pt (u t) : ST2.Sphere) = (g.trans N.symm) (pt (p t)) := pt_val (hnp _ (hin t)).1
    rw [this, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]
  have hd : ∀ t, |dist (u t) x - dist (p t) x| < r * ((q - 1) / 3) := fun t =>
    (abs_dist_sub_le _ _ _).trans_lt (by rw [dist_eq_norm]; exact (hnp _ (hin t)).2)
  obtain ⟨s, t, -, hst, -, es, et, hint⟩ := P516.crossing_times (a := ⟨0, by norm_num⟩) (b := ⟨1, by norm_num⟩)
    ⟨fun t => dist (u t) x, by fun_prop⟩ (u := r * ((2 + q) / 3)) (v := r * ((1 + 2 * q) / 3))
    (by change (0 : ℝ) ≤ 1; norm_num)
    (by have := (abs_lt.1 (hd ⟨0, by norm_num⟩)).2; rw [h0'] at this; change dist (u _) x < _; linarith)
    (by nlinarith)
    (by have := (abs_lt.1 (hd ⟨1, by norm_num⟩)).1; rw [h1'] at this; change _ < dist (u _) x; linarith)
  have es' : dist (u s) x = r * ((2 + q) / 3) := es
  have et' : dist (u t) x = r * ((1 + 2 * q) / 3) := et
  let k := P516.subclock s t hst.le
  refine ⟨_, ⟨u.comp k, ⟨fun w => ?_, ?_⟩, rfl⟩, k, Or.inl (P516.subclock_mono s t hst.le), ?_⟩
  · rw [Metric.mem_closedBall]
    rcases eq_or_lt_of_le w.2.1 with h | h
    · have e : w = ⟨0, by norm_num⟩ := Subtype.ext h.symm
      change dist (u (k w)) x ≤ _
      rw [e, show k ⟨0, by norm_num⟩ = s from P516.subclock_zero s t hst.le, es']; nlinarith
    rcases eq_or_lt_of_le w.2.2 with h' | h'
    · have e : w = ⟨1, by norm_num⟩ := Subtype.ext h'
      change dist (u (k w)) x ≤ _
      rw [e, show k ⟨1, by norm_num⟩ = t from P516.subclock_one s t hst.le, et']
    · have hw := P516.subclock_interior s t w hst h h'
      exact (hint (k w) hw.1 hw.2).2.le
  · change _ ≤ dist (u (k _)) (u (k _))
    rw [show k ⟨0, by norm_num⟩ = s from P516.subclock_zero s t hst.le,
      show k ⟨1, by norm_num⟩ = t from P516.subclock_one s t hst.le]
    have h := dist_triangle (u t) (u s) x
    rw [et', es'] at h
    rw [dist_comm (u s)]
    linarith
  · ext w; exact hu _

/-- The rings of all sizes, for charts which converge to a Möbius map. -/
theorem rings_of_tendsto {g : ℕ → ST2.Sphere ≃ₜ ST2.Sphere} {N : ST2.Sphere ≃ₜ ST2.Sphere} (hN : ST2.IsMobius N)
    (h : TendstoUniformly (fun n => g n) N atTop) {x : ℂ} {r q : ℝ} (hr : 0 < r) (hq : 1 < q) :
    ∀ᶠ n in atTop, ENNReal.ofReal (((q - 1) / 3) ^ 2 / (Real.pi * ((1 + 2 * q) / 3) ^ 2)) ≤
      S16.imageEL (g n) (S16.planarRing x r (q * r)) := by
  have h1 : TendstoUniformly (fun n => (g n).trans N.symm) (Homeomorph.refl ST2.Sphere) atTop := by
    have hu : UniformContinuous N.symm := CompactSpace.uniformContinuous_of_continuous N.symm.continuous
    have e : (⇑(Homeomorph.refl ST2.Sphere)) = fun p => N.symm (N p) :=
      funext fun p => (N.symm_apply_apply p).symm
    rw [e]
    exact hu.comp_tendstoUniformly h
  filter_upwards [P351.planar_uniform h1 (x := x) (R := q * r) (fun z _ => OnePoint.coe_ne_infty z)
    (ε := r * ((q - 1) / 3)) (by nlinarith)] with n hn
  exact ring_le hN hr hq hn

end CriticalFK.P541
