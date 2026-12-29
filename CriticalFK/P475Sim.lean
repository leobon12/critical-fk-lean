import CriticalFK.P475Joint

/-! P475: **similar laws of rooted disks.** Two laws are similar if all invariant Borel tests have the same integrals. `transfer`: then all
functions of (disk, fraction, free field) which do not depend on the chart have the same integrals. The chart is removed by an essential
supremum over the automorphisms, which is exactly invariant although `automorphismLaw` is only quasi-invariant. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P475
open S05
open S04 (diskState DiskAut autMap automorphismLaw)
open S07 (freshMarked)
open S44 (levelLaw)
open P88 (autI autM)
open P231 (mv)

/-! ## An invariant version of a function -/

section Sup
variable {X G : Type} [MeasurableSpace G]

/-- The essential supremum over the group. -/
def supG (ν : Measure G) (T : X × G → X) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ := essSup (fun g => f (T (x, g))) ν

theorem lt_supG {ν : Measure G} {T : X × G → X} {f : X → ℝ≥0∞} {x : X} {q : ℝ≥0∞} :
    q < supG ν T f x ↔ ν {g | q < f (T (x, g))} ≠ 0 := by
  constructor
  · intro h h0
    refine absurd h (not_lt.2 (essSup_le_of_ae_le q ?_))
    show ∀ᵐ g ∂ν, f (T (x, g)) ≤ q
    rw [ae_iff]; simpa only [not_le] using h0
  · intro h
    by_contra hn
    refine h ?_
    have h1 : ∀ᵐ g ∂ν, f (T (x, g)) ≤ q := (ENNReal.ae_le_essSup (fun g => f (T (x, g)))).mono fun g hg => hg.trans (not_lt.1 hn)
    rw [ae_iff] at h1; simpa only [not_le] using h1

theorem measurable_supG [MeasurableSpace X] {ν : Measure G} [SFinite ν] {T : X × G → X} (hT : Measurable T) {f : X → ℝ≥0∞} (hf : Measurable f) :
    Measurable (supG ν T f) := by
  refine measurable_of_Ioi fun q => ?_
  have e : supG ν T f ⁻¹' Ioi q = {x | ν (Prod.mk x ⁻¹' {p | q < f (T p)}) ≠ 0} := by
    ext x; exact lt_supG
  rw [e]
  have h1 : MeasurableSet {p | q < f (T p)} := (hf.comp hT) measurableSet_Ioi
  exact (measurable_measure_prodMk_left h1 (measurableSet_singleton 0)).compl

theorem supG_comp {ν : Measure G} {T : X × G → X} {f : X → ℝ≥0∞} {x x' : X} {σ τ : G → G} (h1 : Measure.QuasiMeasurePreserving σ ν ν)
    (h2 : Measure.QuasiMeasurePreserving τ ν ν) (h3 : ∀ g, σ (τ g) = g) (h : ∀ g, T (x', g) = T (x, σ g)) :
    supG ν T f x' = supG ν T f x := by
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (essSup_le_of_ae_le _ ?_)
  · filter_upwards [h1.ae (ENNReal.ae_le_essSup (fun g => f (T (x, g))))] with g hg
    show f (T (x', g)) ≤ _
    rw [h]; exact hg
  · filter_upwards [h2.ae (ENNReal.ae_le_essSup (fun g => f (T (x', g))))] with g hg
    rw [h, h3] at hg; exact hg

end Sup

/-! ## Invariant tests from invariant functions of field and root -/

theorem autM_cancel' (g h : DiskAut) : autM g (autM (autI g) h) = h := P88.autM_cancel g h

theorem supG_act (f : HField × ℂ → ℝ≥0∞) (x : HField × ℂ) (θ : DiskAut) :
    supG automorphismLaw act2 f (act2 (x, θ)) = supG automorphismLaw act2 f x :=
  supG_comp (P88.qmp_left θ) (P88.qmp_left (autI θ)) (fun g => autM_cancel' θ g) fun g => act2_act2 θ g x

/-- A Borel function of field and root which does not change under the automorphisms is a test (a constant `c` if the root is not on the circle). -/
theorem tst_of {f : HField × ℂ → ℝ≥0∞} (mf : Measurable f) (hf : ∀ x θ, f (act2 (x, θ)) = f x) (h1 : ∀ x, f x ≤ 1) {c : ℝ≥0∞} (hc1 : c ≤ 1) :
    Tst fun d => if ‖d.2‖ = 1 then f (rd d) else c := by
  have hr : ∀ d d' θ, Rel θ d d' → ‖d'.2‖ = 1 → ‖d.2‖ = 1 ∧ f (rd d) = f (rd d') := fun d d' θ r hr =>
    ⟨by rw [← r.2]; exact P88.autMap_circle θ hr, by rw [r.rd hr, hf]⟩
  refine ⟨Measurable.ite (measurableSet_eq_fun measurable_snd.norm measurable_const) (mf.comp measurable_rd) measurable_const, ?_, fun d => ?_,
    fun d d' θ r hn => ?_⟩
  · intro d d' g hd hd' hg hc hs _ hb
    obtain ⟨θ, hθ⟩ := P104.exists_aut hg hc
    have h := hs; unfold rootSurface Srf.pull at h
    injection h with _ h2 h3
    have hk := congrFun h3 0
    have key : (‖d.2‖ = 1 ∨ ‖d'.2‖ = 1) → Rel θ d d' ∧ ‖d'.2‖ = 1 := by
      intro hn
      obtain ⟨n1, n2⟩ := P104.mark_map hg hc hk (hn.imp le_of_eq le_of_eq)
      rw [hθ (mem_closedBall_zero_iff.2 n1)] at n2
      refine ⟨⟨?_, n2.symm⟩, ?_⟩
      · rw [h2]
        exact S03S2.chg_congr' 2 (fun z hz => hθ (mem_closedBall_zero_iff.2 (P88.mem_disk.1 hz).le)) _
      · rcases hn with hn | hn
        · have := P88.autMap_circle (autI θ) hn
          rwa [n2, P88.autI_autMap θ n1] at this
        · exact hn
    show (if ‖d.2‖ = 1 then f (rd d) else c) = if ‖d'.2‖ = 1 then f (rd d') else c
    by_cases hn : ‖d.2‖ = 1 ∨ ‖d'.2‖ = 1
    · obtain ⟨r, n⟩ := key hn
      obtain ⟨n', e⟩ := hr _ _ _ r n
      rw [ite_eq_left n, ite_eq_left n', e]
    · rw [ite_eq_right fun h => hn (.inl h), ite_eq_right fun h => hn (.inr h)]
  · show (if ‖d.2‖ = 1 then f (rd d) else c) ≤ 1
    split_ifs
    · exact h1 _
    · exact hc1
  · show (if ‖d.2‖ = 1 then f (rd d) else c) = if ‖d'.2‖ = 1 then f (rd d') else c
    obtain ⟨n', e⟩ := hr _ _ _ r hn
    rw [ite_eq_left hn, ite_eq_left n', e]

end CriticalFK.P475
