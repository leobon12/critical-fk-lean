import CriticalFK.P201AvoidMain

/-! P201: the mean of the final value at a point; the probabilities of the two values. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open IGBlueprint.Lib.N5_3Fin (shore)
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed

variable {T : Tr} {B : ℝ}

/-- Two nodes with a common point: the shorter one is a tail. -/
theorem tail_of (h : T.Ok B) {z : ℂ} {ω : Om} {ν : Nd} (hν : T.on z ν ω) : ∀ {κ : Nd}, T.on z κ ω →
    ν.length ≤ κ.length → ∃ l, κ = l ++ ν
  | [], hκ, hl => ⟨[], h.same_gen (by simp at hl ⊢; simp [hl]) hκ.1 hν.1 hκ.2 hν.2⟩
  | i :: κ, hκ, hl => by
    rcases hl.eq_or_lt with e | e
    · exact ⟨[], h.same_gen e.symm hκ.1 hν.1 hκ.2 hν.2⟩
    · obtain ⟨l, rfl⟩ := tail_of h hν (h.on_cons.1 hκ).1 (by simpa [Nat.lt_succ_iff] using e)
      exact ⟨i :: l, rfl⟩

namespace Typed
variable {p : Ps} {τ : Nd → Ty}

theorem leaf_app (hT : Typed T p τ 0) {ν : Nd} (hν : p.Leaf (τ ν)) : ∀ l : Nd, τ (l ++ ν) = τ ν
  | [] => rfl
  | i :: l => by
    have h1 := hT.nx (l ++ ν) (Nat.zero_le _) i
    rw [leaf_app hT hν l] at h1
    exact h1.trans (ite_eq_left hν)

theorem mem_nf {ν : Nd} : ν ∉ Nf p τ 0 ↔ p.Leaf (τ ν) := by
  simp [Nf]

theorem vl_leaf (hT : Typed T p τ 0) {ν : Nd} (hν : p.Leaf (τ ν)) : T.vl ν = ((τ ν).x, (τ ν).x) := by
  rw [hT.vl ν (Nat.zero_le _)]
  have key : ∀ t : Ty, t.k = .P → p.yl t = (t.x, t.x) := fun ⟨k, x⟩ h => by
    obtain rfl : k = .P := h
    rfl
  exact key _ hν.1

/-- **The mean of the final value at a point.** -/
theorem mean (hT : Typed T p τ 0) (h : T.Ok B) {z : ℂ} (hz : z ∈ H) :
    ∫ ω, T.vf (Nf p τ 0) ω z ∂T.P = P25.two T.x0.1 T.x0.2 z := by
  have hP := h.prob
  have h1 : ∀ n, ∫ ω, T.Un z n ω ∂T.P = P25.two T.x0.1 T.x0.2 z := fun n => by
    have h2 := (h.mart z).setIntegral_eq (Nat.zero_le n) (s := univ) MeasurableSet.univ
    rw [setIntegral_univ, setIntegral_univ] at h2
    rw [← h2]
    have h3 : ∀ ω, T.Un z 0 ω = P25.two T.x0.1 T.x0.2 z := fun ω => by
      have hon : T.on z [] ω := ⟨mem_univ _, by show z ∈ V _root_.id; rw [V_id]; exact hz⟩
      rw [show (0 : ℕ) = ([] : Nd).length from rfl, h.Un_eq hon]
      refine (ite_eq_left hon).trans ?_
      rw [show iv (T.ch [] ω) z = z from gd_id.iv_coord hz]; rfl
    simp [h3]
  have h4 : ∀ᵐ ω ∂T.P, Tendsto (fun n => T.Un z n ω) atTop (𝓝 (T.vf (Nf p τ 0) ω z)) := by
    filter_upwards [hT.ae_rg h hz, h.ae_on hz] with ω h5 h6
    obtain ⟨ν, hν, hzν⟩ := h.mem_cl h5
    have hl : p.Leaf (τ ν) := mem_nf.1 hν.1.2
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ν.length] with n hn
    obtain ⟨κ, rfl, hκ⟩ := h6 n
    rw [h.vf_eq hzν]
    rw [Tr.cl_eq hν] at hzν
    obtain ⟨l, rfl⟩ := tail_of h ⟨hν.2, hzν⟩ hκ hn
    have e := hT.leaf_app hl l
    rw [h.Un_eq hκ]
    refine Eq.trans ?_ (ite_eq_left hκ).symm
    rw [hT.vl_leaf hl, hT.vl_leaf (by rw [e]; exact hl), e]
    exact (two_same _ _).symm
  have h5 := tendsto_integral_of_dominated_convergence (fun _ => B)
    (fun n => (h.mUn z n).aestronglyMeasurable) (integrable_const B)
    (fun n => ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact h.Un_le z n ω) h4
  simp only [h1] at h5
  exact (tendsto_nhds_unique h5 tendsto_const_nhds)

theorem Ev_univ {D : Set ℂ} {m : ℂ → ℝ} {w : ℂ} {v : ℝ} : Ev D m w v univ ↔ w ∈ D ∧ m w = v := by
  unfold Ev
  rw [inter_univ]
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2,
    (Set.Nonempty.image _ ⟨w, mem_connectedComponentIn h.1⟩).closure⟩⟩

/-- **The probability of the upper value.** -/
theorem prob_up (hT : Typed T p τ 0) (h : T.Ok B) {y : ℝ} (h0 : T.x0 = (y, y)) {z : ℂ} (hz : z ∈ H) :
    T.P.real {ω | Ev (T.rg (Nf p τ 0) ω) (T.vf (Nf p τ 0) ω) z p.b univ} = (y + p.a) / (p.a + p.b) := by
  have hP := h.prob
  have ha := p.ha
  have hb := p.hb
  set E := {ω | Ev (T.rg (Nf p τ 0) ω) (T.vf (Nf p τ 0) ω) z p.b univ} with hE
  have hmE : MeasurableSet E :=
    (measurable_id.prodMk (measurable_const (a := z))) (meas_Ev h (Nf p τ 0) p.b isClosed_univ univ_nonempty)
  have h1 : ∀ᵐ ω ∂T.P, T.vf (Nf p τ 0) ω z = E.indicator (fun _ => p.a + p.b) ω - p.a := by
    filter_upwards [hT.ae_rg h hz] with ω h5
    obtain ⟨ν, hν, hzν⟩ := h.mem_cl h5
    have hl : p.Leaf (τ ν) := mem_nf.1 hν.1.2
    have hv : T.vf (Nf p τ 0) ω z = (τ ν).x := by rw [h.vf_eq hzν, hT.vl_leaf hl]
    by_cases hω : ω ∈ E
    · rw [indicator_of_mem hω, (Ev_univ.1 hω).2]; ring
    · rw [indicator_of_notMem hω, hv]
      rcases hl.2 with e | e
      · rw [e]; ring
      · exact absurd (Ev_univ.2 ⟨h5, hv.trans e⟩) hω
  have h2 := hT.mean h hz
  rw [integral_congr_ae h1, h0, two_same, integral_sub
    ((integrable_const (p.a + p.b)).indicator hmE) (integrable_const _),
    integral_indicator_const _ hmE, integral_const, probReal_univ, one_smul, smul_eq_mul] at h2
  rw [eq_div_iff (by linarith)]; linarith

end Typed
end CriticalFK.P201
