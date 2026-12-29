import CriticalFK.P464KG
import CriticalFK.P465Same2
import MoT.S29N1B
import IGBlueprint.Lib.N10_6Grow
import CriticalFK.P464Walk

/-! P464, `Q13_grid`, 28: **the trunk in the time of its own capacity**: `kap h s` is the trunk time at which the trunk has the capacity `s`;
initial pieces of the trunk with the same points have the same capacity. Deterministic. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Classical
namespace CriticalFK.P464
open IGBlueprint.Lib S44

theorem Whole.drives {c : Curve} (h : Whole w1 c) : MoT.Zip.Drives (sW c) c :=
  ⟨h.facts.gen, h.life, h.facts.frozen.1, h.facts.zero, h.path⟩

/-- The head of a curve. -/
theorem head_trace {c : Curve} (h : Whole w1 c) (T : ℝ≥0) : (sg w1 T c).finiteTrace = (sW c).η '' Icc 0 T := by
  have hc := N4_3Start.eta_continuous h.facts.gen
  show (N42_1StageCurve.segment (sW c) T).finiteTrace = _
  rw [N42_1StageCurve.segment_eq (sW c) T hc]
  exact N10_6.finiteTrace_segment h.facts.gen T

/-- The trunk time at the own capacity `s`. -/
def kap (h : HField) (s : ℝ≥0) : ℝ≥0 := sInf {u | trunkAt h u = (sW (S44.line h)).η s}

theorem qt_mem (u : ℝ≥0) : (u : ℝ) / (1 + u) ∈ Ico (0 : ℝ) 1 := by
  have h : (0 : ℝ) ≤ u := u.2
  exact ⟨by positivity, by rw [div_lt_one (by positivity)]; linarith⟩

theorem qt_mono : StrictMono fun u : ℝ≥0 => (u : ℝ) / (1 + u) := fun u v huv => by
  have h : (0 : ℝ) ≤ u := u.2
  have h' : (0 : ℝ) ≤ v := v.2
  have h2 : (u : ℝ) < v := huv
  show (u : ℝ) / (1 + u) < v / (1 + v)
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith

section
variable {h : HField} (N : P465.Nice h) (W : Whole w1 (S44.line h))
include N W

/-- The own capacity as a function of the trunk time. -/
theorem own_cap : ∃ K : ℝ≥0 → ℝ≥0, StrictMono K ∧ Function.Surjective K ∧ ∀ u, trunkAt h u = (sW (S44.line h)).η (K u) := by
  obtain ⟨T, h1, h2, h3⟩ := MoT.S29N1.clock_time W.drives
  refine ⟨fun u => T ((u : ℝ) / (1 + u)), fun u v huv => h1 (qt_mem u) (qt_mem v) (qt_mono huv), fun s => ?_, fun u => ?_⟩
  · obtain ⟨r, hr, e⟩ : s ∈ T '' Ico 0 1 := by rw [h2]; trivial
    exact ⟨P465.inv r, by show T _ = s; rw [P465.inv_spec hr.1 hr.2]; exact e⟩
  · exact OnePoint.coe_injective ((N.pt_trunk u).trans (h3 _ (qt_mem u)))

theorem kap_spec : StrictMono (kap h) ∧ Function.Surjective (kap h) ∧ (∀ s, trunkAt h (kap h s) = (sW (S44.line h)).η s) := by
  obtain ⟨K, h1, h2, h3⟩ := own_cap N W
  have e : ∀ u, kap h (K u) = u := fun u => by
    have : {v | trunkAt h v = (sW (S44.line h)).η (K u)} = {u} := by
      ext v
      simp only [mem_ofPred_eq, mem_singleton_iff, ← h3 u]
      exact ⟨fun k => N.inj k, fun k => by rw [k]⟩
    unfold kap; rw [this, csInf_singleton]
  refine ⟨fun s t hst => ?_, fun u => ⟨K u, e u⟩, fun s => ?_⟩
  · obtain ⟨u, rfl⟩ := h2 s
    obtain ⟨v, rfl⟩ := h2 t
    rw [e, e]; exact h1.lt_iff_lt.1 hst
  · obtain ⟨u, rfl⟩ := h2 s
    rw [e, h3]

theorem kap_cont : Continuous (kap h) := by
  obtain ⟨h1, h2, -⟩ := kap_spec N W
  exact h1.monotone.continuous_of_surjective h2

theorem kap_zero : kap h 0 = 0 := by
  obtain ⟨h1, h2, -⟩ := kap_spec N W
  obtain ⟨s, hs⟩ := h2 0
  exact le_antisymm ((h1.monotone (zero_le : 0 ≤ s)).trans hs.le) zero_le

theorem kap_image (s : ℝ≥0) : kap h '' Icc 0 s = Icc 0 (kap h s) := by
  obtain ⟨h1, h2, -⟩ := kap_spec N W
  refine Subset.antisymm ?_ fun u hu => ?_
  · rintro _ ⟨r, hr, rfl⟩; exact ⟨zero_le, h1.monotone hr.2⟩
  · obtain ⟨r, rfl⟩ := h2 u
    exact ⟨r, ⟨zero_le, h1.le_iff_le.1 hu.2⟩, rfl⟩

theorem trunk_image (s : ℝ≥0) : trunkAt h '' Icc 0 (kap h s) = (sW (S44.line h)).η '' Icc 0 s := by
  rw [← kap_image N W s, image_image]
  exact image_congr fun r _ => (kap_spec N W).2.2 r

theorem trunk_zero : trunkAt h 0 = 0 := by
  have h1 := (kap_spec N W).2.2 0
  rw [kap_zero N W, N4_1.eta_zero W.facts.gen] at h1
  exact h1

end

/-- **Pieces with the same points have the same capacity.** -/
theorem cap_eq {h h' : HField} (N : P465.Nice h) (W : Whole w1 (S44.line h)) (N' : P465.Nice h') (W' : Whole w1 (S44.line h')) {s s' : ℝ≥0}
    (e : trunkAt h '' Icc 0 (kap h s) = trunkAt h' '' Icc 0 (kap h' s')) : s = s' := by
  rw [trunk_image N W, trunk_image N' W'] at e
  have D := W.drives
  have D' := W'.drives
  have hT : ∀ {a : Stage}, a.life = ⊤ → ∀ s : ℝ≥0, (s : ℝ≥0∞) < a.life := fun h s => by rw [h]; exact ENNReal.coe_lt_top
  exact N37_3Ed.time_eq_of_hull D.cont D'.cont D.zero D'.zero
    (N37_3Ed.hull_eq_of_image (N4_3Start.eta_continuous D.gen) (D.gen.1.2.2 s (hT D.life s)) (D'.gen.1.2.2 s' (hT D'.life s')) e)

/-- **Two simple paths with the same points correspond.** -/
theorem track_of {T T' : ℝ≥0 → ℂ} (hc : Continuous T) (hi : Function.Injective T) (hc' : Continuous T') (hi' : Function.Injective T')
    (h0 : T 0 = T' 0) {U U' : ℝ≥0} (e : T '' Icc 0 U = T' '' Icc 0 U') : ∃ ψ, P466.Track T T' ψ U ∧ ψ U = U' := by
  have hex : ∀ u, ∃ v, u ≤ U → v ≤ U' ∧ T' v = T u := fun u => by
    by_cases hu : u ≤ U
    · obtain ⟨v, hv, k⟩ : T u ∈ T' '' Icc 0 U' := e ▸ mem_image_of_mem T ⟨zero_le, hu⟩
      exact ⟨v, fun _ => ⟨hv.2, k⟩⟩
    · exact ⟨0, fun k => absurd k hu⟩
  choose ψ hψ using hex
  have him : ψ '' Icc 0 U = Icc 0 U' := by
    refine Subset.antisymm ?_ fun v hv => ?_
    · rintro _ ⟨u, hu, rfl⟩; exact ⟨zero_le, (hψ u hu.2).1⟩
    · obtain ⟨u, hu, k⟩ : T' v ∈ T '' Icc 0 U := e ▸ mem_image_of_mem T' hv
      exact ⟨u, hu, hi' ((hψ u hu.2).2.trans k)⟩
  have hinj : InjOn ψ (Icc 0 U) := fun u hu v hv k => hi ((hψ u hu.2).2.symm.trans ((congrArg T' k).trans (hψ v hv.2).2))
  have hcont : ContinuousOn ψ (Icc 0 U) := by
    let f : Icc (0 : ℝ≥0) U' → ℂ := fun v => T' v
    have hf : Topology.IsClosedEmbedding f := (hc'.comp continuous_subtype_val).isClosedEmbedding (hi'.comp Subtype.val_injective)
    let g : Icc (0 : ℝ≥0) U → Icc (0 : ℝ≥0) U' := fun u => ⟨ψ u, zero_le, (hψ u u.2.2).1⟩
    have hg : Continuous g := by
      rw [hf.isEmbedding.continuous_iff]
      have : f ∘ g = fun u : Icc (0 : ℝ≥0) U => T u := funext fun u => (hψ u u.2.2).2
      rw [this]; exact hc.comp continuous_subtype_val
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp hg)
  have h00 : ψ 0 = 0 := hi' ((hψ 0 zero_le).2.trans h0)
  have hm : StrictMonoOn ψ (Icc 0 U) := by
    rcases hcont.strictMonoOn_of_injOn_Icc' (zero_le : 0 ≤ U) hinj with k | k
    · exact k
    · intro u hu v hv huv
      have h1 := k ⟨le_rfl, zero_le⟩ hv ((zero_le : 0 ≤ u).trans_lt huv)
      rw [h00] at h1
      exact absurd h1 not_lt_zero
  have hU : ψ U = U' := by
    obtain ⟨u, hu, k⟩ : U' ∈ ψ '' Icc 0 U := by rw [him]; exact ⟨zero_le, le_rfl⟩
    exact le_antisymm (hψ U le_rfl).1 (k ▸ hm.monotoneOn hu ⟨zero_le, le_rfl⟩ hu.2)
  exact ⟨ψ, ⟨hm, by rw [him, hU], fun u hu => (hψ u hu).2⟩, hU⟩

end CriticalFK.P464
