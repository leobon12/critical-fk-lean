import CriticalFK.P1307Wall
import CriticalFK.P1307Count

/-! P1307: avoidance locality at almost every fixed outer wall. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint LQGMetric
open scoped Classical ENNReal Distributions
namespace CriticalFK.P1307
open S10 P801 P202 P1171
open IGBlueprint.Root80_5 (block exists_block Disc)

/-- One window at almost every fixed outer wall. -/
theorem fresh_one {Λ : Measure Marked} [SigmaFinite (Λ.map Prod.snd)] (M : Kernel S10.Wall Marked)
    [IsMarkovKernel M] (hM : Λ.map (fun y => (y.2, y)) = (Λ.map Prod.snd).compProd M)
    {t : Side} {N : Marked → PlaneField} (hN : Measurable N) {E : Marked → Window}
    (hE : Measurable E) {B₀ : Set S10.Wall} (hB₀ : MeasurableSet B₀) (hBv : ∀ V ∈ B₀, V.Valid)
    (h : CellFresh Λ t N E) (n : ℕ) :
    ∀ᵐ V ∂Λ.map Prod.snd, V ∈ B₀ → closure (points (stab n)) ⊆ points (sideWindow V t) →
      ∃ g : Marked → Fld (stab n),
        Measurable[exteriorRecord (sideWindow V t) (stab n)
          (fun y => restrictField (sideWindow V t) (N y))] g ∧
        (∀ᵐ y ∂M V, HarmonicMean (stab n) (g y)) ∧
        ∀ A, MeasurableSet[exteriorRecord (sideWindow V t) (stab n)
            (fun y => restrictField (sideWindow V t) (N y)) ⊔
          MeasurableSpace.generateFrom {below (stab n) E}] A → ∀ φ : Test (stab n),
          (∫ y in A, cis (restrictField (stab n) (restrictField (sideWindow V t) (N y)) φ) ∂M V) =
            ∫ y in A, charGaussian (g y φ) (greenCov (points (stab n)) φ φ) ∂M V := by
  obtain ⟨g, hg, hh, hc⟩ := h n
  have hadm : ZBAdmissible (stab n) := P201.adm (stab_stable n).2
  generalize hDe : stab n = D at *
  have hK : IsCompact (closure (points D)) := hDe ▸ compact_stab n
  let := standardBorelSpace_distOn D
  obtain ⟨G, hG, hgG⟩ := (hg.mono (sideExt_le t D N) le_rfl).exists_eq_measurable_comp
  have hgG' : ∀ y : Marked, g y = G (y.2, seen D (sideWindow y.2 t) (N y)) := congrFun hgG
  have hgm : ∀ y : Marked, y.2.Valid → mn t D N G y = g y := fun y hy => by
    rw [hgG', mn, sw_eq hy]
  have hbel : MeasurableSet (below D E) := hE (MoT.S05M2.meas_sub hK)
  have hρ : Measurable (crec D (sw t) N E) :=
    measurable_crec (measurable_seen D (measurable_sw t) hN) hbel
  have := crec_cg D
  let B : Set S10.Wall := B₀ ∩ {V | closure (points D) ⊆ points (sw t V)}
  have hB : MeasurableSet B := hB₀.inter (measurable_sw t (MoT.S05M2.meas_sub hK))
  have hBw : ∀ V ∈ B, V.Valid ∧ closure (points D) ⊆ points (sideWindow V t) := fun V hV =>
    ⟨hBv V hV.1, by rw [← sw_eq (hBv V hV.1)]; exact hV.2⟩
  have key : ∀ᵐ V ∂Λ.map Prod.snd, ∀ (l : {l : List Disc // (block l : Set ℂ) ⊆ points D}),
      ∀ p ∈ allT l.1, V ∈ B → ∀ C, MeasurableSet C →
        ∫ y in crec D (sw t) N E ⁻¹' C, dif t D N G l.2 p y ∂M V = 0 :=
    ae_all_iff.2 fun l => (ae_ball_iff (allT_countable l.1)).2 fun p _ =>
      slice measurable_snd M hM hB hρ (measurable_dif t hN hG l.2 p) (fun y => norm_diff _ _ _)
        fun B' hB' hBm hfin C hC =>
          counted hN hadm hbel hG hgm hc hBm (fun V hV => hBw V (hB' hV)) hfin hC l.2 p
  filter_upwards [key, ae_marked M hM hh] with V hV hhV hV0 hDU
  have hVv := hBv V hV0
  have hVB : V ∈ B := ⟨hV0, by rw [mem_ofPred_eq, sw_eq hVv]; exact hDU⟩
  refine ⟨fun y => G (V, seen D (sideWindow V t) (N y)),
    measurable_frozen (ext_seen D N (sideWindow V t)) hG V, ?_, fun A hA φ =>
      fresh_at hN hG hadm hVv (hhV.mono fun y hy => hy.1) hDU
        (fun l hl p hp => hV ⟨l, hl⟩ p hp hVB) hA φ⟩
  filter_upwards [hhV] with y hy
  obtain ⟨hyV, h2⟩ := hy
  have h3 := h2 (by rw [hyV]; exact hDU)
  rwa [hgG', hyV] at h3

end CriticalFK.P1307
