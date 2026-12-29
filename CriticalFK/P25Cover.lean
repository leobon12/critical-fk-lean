import CriticalFK.P25Conv2
import CriticalFK.P25TreeLim2
import CriticalFK.P25Types
import CriticalFK.P25Ends
import CriticalFK.P25Arg

/-! P25, existence: almost surely the final cells of the tree fill almost all of the half-plane. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace IGBlueprint
open scoped ENNReal Classical
namespace CriticalFK.P25

/-- The old side of a pocket is a part of the old side of the half-plane. -/
theorem pocket_arg {q : Pocket} {c : Curve} (hq : q.ofChord c) {w : ℂ} (hw : w ∈ H) :
    (q.side = .left → w.arg ≤ (localCoord q.chart w).arg) ∧
      (q.side = .right → (localCoord q.chart w).arg ≤ w.arg) := by
  have hG := (gd_chart hq).1
  have hb : ∀ x ∈ q.side.ray, ∃ y ∈ q.side.ray, q.chart (pt x) = pt y := fun x hx => by
    obtain ⟨y, hy, e⟩ := hq.2.2.2.2.2.1 (show q.chart (pt x) ∈ q.base from ⟨pt x, ⟨x, hx, rfl⟩, rfl⟩)
    exact ⟨y, hy, e.symm⟩
  constructor
  · intro hs
    refine arg_le hG (fun x hx => ?_) hw
    obtain ⟨y, hy, e⟩ := hb x (by rw [hs]; show 0 < (-1 : ℝ) * x; linarith)
    rw [hs] at hy
    have : 0 < (-1 : ℝ) * y := hy
    exact ⟨y, by linarith, e⟩
  · intro hs
    refine arg_ge hG (fun x hx => ?_) hw
    obtain ⟨y, hy, e⟩ := hb x (by rw [hs]; show 0 < (1 : ℝ) * x; linarith)
    rw [hs] at hy
    have : 0 < (1 : ℝ) * y := hy
    exact ⟨y, by linarith, e⟩

theorem std_arg {x : ℝ × ℝ} {s σ : ℝ} {i : Ix} {c : Curve} (hc : c ∈ (std x s σ).ok i) {w : ℂ}
    (hw : w ∈ H) : (i.1 = .left → w.arg ≤ (localCoord ((std x s σ).kid i c) w).arg) ∧
      (i.1 = .right → (localCoord ((std x s σ).kid i c) w).arg ≤ w.arg) := by
  have hc' : c ∈ oks (wl x s σ) (wr x s σ) i := hc
  have h1 := pocket_arg hc'.1.1 hw
  have e : (std x s σ).kid i c = (pk (wl x s σ) (wr x s σ) i.1 i.2 c).chart := kd_eq hc'
  rw [e]
  rw [hc'.1.2.1] at h1
  exact h1

/-- A tree whose nodes, with the possible exception of the root, have types. -/
structure Typed (T : Tr) (p : Pm) (τ : Nd → Ty) : Prop where
  S : ∀ ν, ν ≠ [] → T.S ν = p.St (τ ν)
  vt : ∀ ν, ν ≠ [] → p.Vt (τ ν)
  nx : ∀ ν, ν ≠ [] → ∀ i : Ix, τ (i :: ν) = p.nx (τ ν) i.1
  vl : ∀ ν, ν ≠ [] → T.vl ν = p.yl (τ ν)

namespace Typed
variable {T : Tr} {p : Pm} {τ : Nd → Ty} {B : ℝ}

/-- The nodes which are not final. -/
def Nf (p : Pm) (τ : Nd → Ty) : Set Nd := {ν | ¬ (ν ≠ [] ∧ p.Leaf (τ ν))}

theorem arg_step (hT : Typed T p τ) (h : T.Ok B) {z : ℂ} {i : Ix} {ν : Nd} {ω : Om} (hν : ν ≠ [])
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

theorem reach (hT : Typed T p τ) (h : T.Ok B) {z : ℂ} (hz : z ∈ H) :
    ∀ᵐ ω ∂T.P, ∃ ν : Nd, ν ≠ [] ∧ p.Leaf (τ ν) ∧ T.on z ν ω := by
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
  have hne : ∀ n, f (n + 1) ≠ [] := fun n => by rw [hi n]; simp
  have hH : ∀ n, iv (T.ch (f n) ω) z ∈ H := fun n => (iv_mem (hfz n).2).1
  have hpi := Real.pi_pos
  have hend : ∃ n, p.Leaf (τ (f (n + 1))) := by
    refine Pm.ends (p := p) (t := fun n => τ (f (n + 1)))
      (α := fun n => (iv (T.ch (f (n + 1)) ω) z).arg / Real.pi) (s := fun n => (i (n + 1)).1) (u := u)
      (fun n => ⟨div_pos (arg_mem (hH _)).1 hpi, (div_lt_one hpi).2 (arg_mem (hH _)).2⟩)
      (fun n => hT.vt _ (hne n)) (fun n => ?_) (fun n hk hs => ?_) (fun n hk hs => ?_) ?_
    · show τ (f (n + 1 + 1)) = _
      rw [hi (n + 1)]; exact hT.nx _ (hne n) _
    · have hl : ¬ p.Leaf (τ (f (n + 1))) := fun hl => by
        rcases hk with hk | hk <;> exact absurd (hl.1.symm.trans hk) (by simp)
      have h1 := hfz (n + 1 + 1)
      rw [hi (n + 1)] at h1
      have h2 := (hT.arg_step h (hne n) h1 hl).1 hs
      rw [← hi (n + 1)] at h2
      exact div_le_div_of_nonneg_right h2 hpi.le
    · have hl : ¬ p.Leaf (τ (f (n + 1))) := fun hl => by
        rcases hk with hk | hk <;> exact absurd (hl.1.symm.trans hk) (by simp)
      have h1 := hfz (n + 1 + 1)
      rw [hi (n + 1)] at h1
      have h2 := (hT.arg_step h (hne n) h1 hl).2 hs
      rw [← hi (n + 1)] at h2
      exact div_le_div_of_nonneg_right h2 hpi.le
    · refine ((tendsto_add_atTop_iff_nat 1).2 hu).congr fun n => ?_
      have h1 := h.Un_eq (hfz (n + 1))
      rw [hf (n + 1)] at h1
      rw [h1]
      have h2 : T.va z (f (n + 1)) ω = two (T.vl (f (n + 1))).1 (T.vl (f (n + 1))).2
        (iv (T.ch (f (n + 1)) ω) z) := ite_eq_left (hfz (n + 1))
      rw [h2, hT.vl _ (hne n)]
      unfold two Pm.uv
      ring
  obtain ⟨n, hn⟩ := hend
  exact ⟨f (n + 1), hne n, hn, hfz _⟩

/-- The first final node above a point. -/
theorem first (h : T.Ok B) {A : Set Nd} {z : ℂ} {ω : Om} : ∀ {ν : Nd}, T.on z ν ω →
    Tr.tl A ν ∨ ∃ κ, T.bd A ω κ ∧ z ∈ V (T.ch κ ω)
  | [], _ => Or.inl trivial
  | i :: ν, hz => by
    have h1 := (h.on_cons.1 hz).1
    rcases first h (A := A) h1 with h2 | h2
    · by_cases hν : ν ∈ A
      · exact Or.inl ⟨h2, hν⟩
      · exact Or.inr ⟨ν, ⟨⟨h2, hν⟩, h1.1⟩, h1.2⟩
    · exact Or.inr h2

theorem ae_rg (hT : Typed T p τ) (h : T.Ok B) {z : ℂ} (hz : z ∈ H) :
    ∀ᵐ ω ∂T.P, z ∈ T.rg (Nf p τ) ω := by
  filter_upwards [hT.reach h hz] with ω ⟨ν, h1, h2, h3⟩
  obtain ⟨κ, h4, h5⟩ : ∃ κ, T.bd (Nf p τ) ω κ ∧ z ∈ V (T.ch κ ω) := by
    rcases first h (A := Nf p τ) h3 with h4 | h4
    · exact ⟨ν, ⟨⟨h4, fun hn => hn ⟨h1, h2⟩⟩, h3.1⟩, h3.2⟩
    · exact h4
  exact mem_iUnion.2 ⟨κ, mem_iUnion.2 ⟨h4, h5⟩⟩

theorem _root_.CriticalFK.P25.Tr.Ok.meas_rg (h : T.Ok B) (A : Set Nd) :
    MeasurableSet {q : Om × ℂ | q.2 ∈ T.rg A q.1} := by
  have e : {q : Om × ℂ | q.2 ∈ T.rg A q.1} = ⋃ ν : Nd, ({q | Tr.tl A ν ∧ ν ∉ A} ∩ (Prod.fst ⁻¹' T.ex ν ∩
      {q : Om × ℂ | q.2 ∈ localCoord (T.ch ν q.1) '' H})) := by
    ext q
    simp only [Tr.rg, Tr.bd, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, exists_prop, V]
    exact exists_congr fun ν => and_assoc
  rw [e]
  exact MeasurableSet.iUnion fun ν => (MeasurableSet.const _).inter ((measurable_fst (h.mex ν)).inter
    (meas_image (h.gd ν) (h.mch ν) QuantumZipper.isOpen_H.measurableSet subset_rfl))

/-- **The final cells fill almost all of the half-plane.** -/
theorem full (hT : Typed T p τ) (h : T.Ok B) :
    ∀ᵐ ω ∂T.P, volume (H \ T.rg (Nf p τ) ω) = 0 := by
  have hP := h.prob
  have hm : MeasurableSet {q : Om × ℂ | q.2 ∈ H → q.2 ∈ T.rg (Nf p τ) q.1} := by
    have e : {q : Om × ℂ | q.2 ∈ H → q.2 ∈ T.rg (Nf p τ) q.1} =
        (Prod.snd ⁻¹' H)ᶜ ∪ {q : Om × ℂ | q.2 ∈ T.rg (Nf p τ) q.1} := by
      ext q; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_preimage, imp_iff_not_or]
    rw [e]
    exact (measurable_snd QuantumZipper.isOpen_H.measurableSet).compl.union (h.meas_rg _)
  have h1 : ∀ᵐ z : ℂ, ∀ᵐ ω ∂T.P, z ∈ H → z ∈ T.rg (Nf p τ) ω := ae_of_all _ fun z => by
    by_cases hz : z ∈ H
    · filter_upwards [hT.ae_rg h hz] with ω hω _ using hω
    · exact ae_of_all _ fun ω hz' => absurd hz' hz
  have h2 := (Measure.ae_ae_comm (μ := T.P) (ν := (volume : Measure ℂ))
    (p := fun ω z => z ∈ H → z ∈ T.rg (Nf p τ) ω) hm).2 h1
  filter_upwards [h2] with ω hω
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [hω] with z hz hz' using hz'.2 (hz hz'.1)

/-- **The identity of the final cells.** -/
theorem id (hT : Typed T p τ) (h : T.Ok B) (Φ : HTest) :
    ∫ ω, Complex.exp (∑' ν, T.term Φ (Nf p τ) ω ν) ∂T.P = Complex.exp (ee _root_.id T.x0 Φ) :=
  h.lim_id (hT.full h) Φ

end Typed
end CriticalFK.P25
