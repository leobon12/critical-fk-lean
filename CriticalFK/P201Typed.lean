import CriticalFK.P201Ends
import CriticalFK.P25Cover

/-! P201: trees whose nodes from some generation on belong to a phase system: the final cells fill the
half-plane; the random open set (as `P25Cover`, `P25Rg`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P201
open CriticalFK.P25 hiding Typed

/-- A tree whose nodes from the generation `m` on have types. -/
structure Typed (T : Tr) (p : Ps) (τ : Nd → Ty) (m : ℕ) : Prop where
  S : ∀ ν, m ≤ ν.length → T.S ν = p.St (τ ν)
  vt : ∀ ν, m ≤ ν.length → p.Vt (τ ν)
  nx : ∀ ν, m ≤ ν.length → ∀ i : Ix, τ (i :: ν) = p.nx (τ ν) i.1
  vl : ∀ ν, m ≤ ν.length → T.vl ν = p.yl (τ ν)

namespace Typed
variable {T : Tr} {p : Ps} {m : ℕ} {τ : Nd → Ty} {B : ℝ}

/-- The nodes which are not final. -/
def Nf (p : Ps) (τ : Nd → Ty) (m : ℕ) : Set Nd := {ν | ¬ (m ≤ ν.length ∧ p.Leaf (τ ν))}

theorem arg_step (hT : Typed T p τ m) (h : T.Ok B) {z : ℂ} {i : Ix} {ν : Nd} {ω : Om} (hν : m ≤ ν.length)
    (hz : T.on z (i :: ν) ω) (hl : ¬ p.Leaf (τ ν)) :
    (i.1 = .left → (iv (T.ch (i :: ν) ω) z).arg ≤ (iv (T.ch ν ω) z).arg) ∧
      (i.1 = .right → (iv (T.ch ν ω) z).arg ≤ (iv (T.ch (i :: ν) ω) z).arg) := by
  have h1 := (h.on_cons.1 hz).2.1
  have h2 := h.iv_cons hz
  have h3 := (iv_mem hz.2).1
  have e : T.S ν = std (p.yl (τ ν)) (p.ht (τ ν).x) (Pm.sg (τ ν).k) := by
    rw [hT.S ν hν]; exact ite_eq_right hl
  rw [e] at h1 h2
  rw [← h2]
  exact std_arg h1 h3

theorem reach (hT : Typed T p τ m) (h : T.Ok B) {z : ℂ} (hz : z ∈ H) :
    ∀ᵐ ω ∂T.P, ∃ ν : Nd, m ≤ ν.length ∧ p.Leaf (τ ν) ∧ T.on z ν ω := by
  filter_upwards [h.conv z, h.ae_on hz] with ω ⟨u, hu⟩ hon
  choose f hf hfz using hon
  have hstep : ∀ n, ∃ i : Ix, f (n + 1) = i :: f n := fun n => by
    rcases e : f (n + 1) with _ | ⟨i, κ⟩
    · have := hf (n + 1); rw [e] at this; simp at this
    · have h1 := hf (n + 1)
      have h2 := hfz (n + 1)
      rw [e] at h1 h2
      have h3 := (h.on_cons.1 h2).1
      exact ⟨i, by rw [h.same_gen (by rw [hf n]; simpa using h1) h3.1 (hfz n).1 h3.2 (hfz n).2]⟩
  choose i hi using hstep
  have hne : ∀ n, m ≤ (f (n + m)).length := fun n => by rw [hf]; omega
  have hH : ∀ n, iv (T.ch (f n) ω) z ∈ H := fun n => (iv_mem (hfz n).2).1
  have hpi := Real.pi_pos
  have hend : ∃ n, p.Leaf (τ (f (n + m))) := by
    have hi' : ∀ n, f (n + 1 + m) = i (n + m) :: f (n + m) := fun n => by
      rw [show n + 1 + m = n + m + 1 by omega]; exact hi _
    refine Ps.ends (p := p) (t := fun n => τ (f (n + m)))
      (α := fun n => (iv (T.ch (f (n + m)) ω) z).arg / Real.pi) (s := fun n => (i (n + m)).1) (u := u)
      (fun n => ⟨div_pos (arg_mem (hH _)).1 hpi, (div_lt_one hpi).2 (arg_mem (hH _)).2⟩)
      (fun n => hT.vt _ (hne n)) (fun n => ?_) (fun n hk hs => ?_) (fun n hk hs => ?_) ?_
    · show τ (f (n + 1 + m)) = _
      rw [hi' n]; exact hT.nx _ (hne n) _
    · have hl : ¬ p.Leaf (τ (f (n + m))) := fun hl => by
        rcases hk with hk | hk <;> exact absurd (hl.1.symm.trans hk) (by simp)
      have h1 := hfz (n + 1 + m)
      rw [hi' n] at h1
      have h2 := (hT.arg_step h (hne n) h1 hl).1 hs
      rw [← hi' n] at h2
      exact div_le_div_of_nonneg_right h2 hpi.le
    · have hl : ¬ p.Leaf (τ (f (n + m))) := fun hl => by
        rcases hk with hk | hk <;> exact absurd (hl.1.symm.trans hk) (by simp)
      have h1 := hfz (n + 1 + m)
      rw [hi' n] at h1
      have h2 := (hT.arg_step h (hne n) h1 hl).2 hs
      rw [← hi' n] at h2
      exact div_le_div_of_nonneg_right h2 hpi.le
    · refine ((tendsto_add_atTop_iff_nat m).2 hu).congr fun n => ?_
      have h1 := h.Un_eq (hfz (n + m))
      rw [hf (n + m)] at h1
      rw [h1]
      have h2 : T.va z (f (n + m)) ω = two (T.vl (f (n + m))).1 (T.vl (f (n + m))).2
        (iv (T.ch (f (n + m)) ω) z) := ite_eq_left (hfz (n + m))
      rw [h2, hT.vl _ (hne n)]
      unfold two Ps.uv
      ring
  obtain ⟨n, hn⟩ := hend
  exact ⟨f (n + m), hne n, hn, hfz _⟩

theorem ae_rg (hT : Typed T p τ m) (h : T.Ok B) {z : ℂ} (hz : z ∈ H) :
    ∀ᵐ ω ∂T.P, z ∈ T.rg (Nf p τ m) ω := by
  filter_upwards [hT.reach h hz] with ω ⟨ν, h1, h2, h3⟩
  obtain ⟨κ, h4, h5⟩ : ∃ κ, T.bd (Nf p τ m) ω κ ∧ z ∈ V (T.ch κ ω) := by
    rcases P25.Typed.first h (A := Nf p τ m) h3 with h4 | h4
    · exact ⟨ν, ⟨⟨h4, fun hn => hn ⟨h1, h2⟩⟩, h3.1⟩, h3.2⟩
    · exact h4
  exact mem_iUnion.2 ⟨κ, mem_iUnion.2 ⟨h4, h5⟩⟩

/-- **The final cells fill almost all of the half-plane.** -/
theorem full (hT : Typed T p τ m) (h : T.Ok B) :
    ∀ᵐ ω ∂T.P, volume (H \ T.rg (Nf p τ m) ω) = 0 := by
  have hP := h.prob
  have hm : MeasurableSet {q : Om × ℂ | q.2 ∈ H → q.2 ∈ T.rg (Nf p τ m) q.1} := by
    have e : {q : Om × ℂ | q.2 ∈ H → q.2 ∈ T.rg (Nf p τ m) q.1} =
        (Prod.snd ⁻¹' H)ᶜ ∪ {q : Om × ℂ | q.2 ∈ T.rg (Nf p τ m) q.1} := by
      ext q; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]
    rw [e]
    exact (measurable_snd QuantumZipper.isOpen_H.measurableSet).compl.union (h.meas_rg _)
  have h1 : ∀ᵐ z : ℂ, ∀ᵐ ω ∂T.P, z ∈ H → z ∈ T.rg (Nf p τ m) ω := ae_of_all _ fun z => by
    by_cases hz : z ∈ H
    · filter_upwards [hT.ae_rg h hz] with ω hω _ using hω
    · exact ae_of_all _ fun ω hz' => absurd hz' hz
  have h2 := (Measure.ae_ae_comm (μ := T.P) (ν := (volume : Measure ℂ))
    (p := fun ω z => z ∈ H → z ∈ T.rg (Nf p τ m) ω) hm).2 h1
  filter_upwards [h2] with ω hω
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hω] with z hz hz' using hz'.2 (hz hz'.1)

/-- **The identity of the final cells.** -/
theorem id (hT : Typed T p τ m) (h : T.Ok B) (Φ : HTest) :
    ∫ ω, Complex.exp (∑' ν, T.term Φ (Nf p τ m) ω ν) ∂T.P = Complex.exp (ee _root_.id T.x0 Φ) :=
  h.lim_id (hT.full h) Φ

end Typed

/-- **The random set of a typed tree.** -/
theorem Typed.rgn {T : Tr} {p : Ps} {m : ℕ} {τ : Nd → Ty} {B : ℝ} (hT : Typed T p τ m) (h : T.Ok B)
    (h0 : T.x0 = (0, 0)) (hN : ∀ ν, ∀ᵐ c ∂(T.S ν).law, NI H ((T.S ν).reg c)) :
    Rgn T.P p.a p.b (T.rg (Typed.Nf p τ m)) (T.vf (Typed.Nf p τ m)) := by
  have hleaf : ∀ {ω ν}, T.bd (Typed.Nf p τ m) ω ν → m ≤ ν.length ∧ p.Leaf (τ ν) := fun hν => not_not.1 hν.1.2
  have hvl : ∀ {ω ν}, T.bd (Typed.Nf p τ m) ω ν → T.vl ν = ((τ ν).x, (τ ν).x) := fun {ω ν} hν => by
    obtain ⟨h1, h2, -⟩ := hleaf hν
    rw [hT.vl ν h1]
    have key : ∀ t : Ty, t.k = .P → p.yl t = (t.x, t.x) := fun ⟨k, x⟩ h => by
      obtain rfl : k = .P := h
      rfl
    exact key _ h2
  have hsum := fun ω Φ => h.sum_eq (A := Typed.Nf p τ m) (ω := ω) (fun ν hν => by rw [hvl hν]) Φ
  refine ⟨h.rg_open _, h.rg_sub _, fun K hK => ?_, h.mvf _, ⟨B, h.vf_le _⟩, fun ω z hz => ?_,
    h.vf_cont _, hT.full h, ?_, fun Φ => ?_, fun Φ => ?_⟩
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
    funext z; exact two_same 0 _


end CriticalFK.P201
