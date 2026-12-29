import CriticalFK.P469Decoder
import CriticalFK.P469GaugeNest
import MoT.S15O3

/-! A Borel path read from the canonical gauge of the pair of fields. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint MoT
open scoped ENNReal NNReal Classical

namespace CriticalFK.P469
open S41 S44

def rootLengths (x : Duo) : S07.Side → ℝ :=
  fun s => (len 2 (ofSide7 s) x.1).toReal

def duoNests (x : Duo) : S07.Side → S42.Nest := fun s => nestLens (ofSide7 s) x

theorem nest_pair_decoded (hF : Q14_family) (h12 : S42.Q12_pair) :
    ∃ V : Duo → S07.CornerPath,
      AEMeasurable (fun x => (rootLengths x, V x)) duoLaw ∧
      (∃ k : ℝ≥0∞, 0 < k ∧ k < ⊤ ∧
        duoLaw.map (fun x => (rootLengths x, V x)) = k • S42.cornerMix) ∧
      ∀ᵐ x ∂duoLaw, FitsNests (duoNests x) (V x) := by
  obtain ⟨c, Q, B, hm, hQ, hB, hFam, _⟩ := hF
  obtain ⟨V, hVm, ⟨k, hk, hkf, hlaw⟩, hV⟩ :=
    h12 Duo _ _ _ c Q B duoLaw _ _ _ hm hQ hB hFam
  have hz := Measure.ae_smul_measure P459.cornerMix_zero k
  rw [← hlaw] at hz
  have hz' := ae_of_ae_map hVm hz
  refine ⟨V, hVm, ⟨k, hk, hkf, hlaw⟩, ?_⟩
  filter_upwards [hFam.top, hV, hz'] with x h0 hv hzero
  exact ⟨rootLengths x, (trunkLen .left x).toReal, h0,
    fun s => (hv.2.2 s).1, fun s => (hv.2.2 s).2.1,
    fun s => (hv.2.2 s).2.2, hv.2.1, hzero⟩

theorem exists_gauge_path (hB : Q14_beads) (hF : Q14_family) (h12 : S42.Q12_pair)
    {G : Set HField} (hG : MeasurableSet G)
    (hg : ∀ h ∈ G, P282.Dil 2 h ∧ P282.Mass 2 h)
    (hGa : ∀ᵐ h ∂D2, h ∈ G) :
    ∃ g : Duo → S07.CornerPath, Measurable g ∧
      (∃ k : ℝ≥0∞, 0 < k ∧ k < ⊤ ∧
        duoLaw.map (fun x => (rootLengths x, g (gaugeDuo G x))) = k • S42.cornerMix) ∧
      ∀ᵐ x ∂duoLaw, FitsNests (duoNests (gaugeDuo G x)) (g (gaugeDuo G x)) := by
  let : StandardBorelSpace HField := S15O3.stdFld hWin
  let : Nonempty S07.CornerPath := ⟨(0, S05.constantLengths 0)⟩
  obtain ⟨V, hVm, hk, hV⟩ := nest_pair_decoded hF h12
  have hN := ae_gauge_nests hB hF h12 hg hGa
  have he : ∀ᵐ x ∂duoLaw, V x = decodeNests (duoNests (gaugeDuo G x)) := by
    filter_upwards [hV, hN] with x hv hn
    have he : duoNests (gaugeDuo G x) = duoNests x := funext fun s => hn.1 _
    rw [he]
    exact (decodeNests_eq hv).symm
  obtain ⟨g, hgm, hge⟩ := exists_ae_measurable_factor
    (ψ := fun x => decodeNests (duoNests x)) (measurable_gaugeDuo hG) hVm.snd he
  refine ⟨g, hgm, ?_, ?_⟩
  · obtain ⟨k, hk, hkf, hlaw⟩ := hk
    refine ⟨k, hk, hkf, ?_⟩
    rw [← hlaw]
    exact Measure.map_congr (hge.mono fun x hx => congrArg (Prod.mk (rootLengths x)) hx.symm)
  · filter_upwards [hV, hN, hge] with x hv hn he
    have hne : duoNests (gaugeDuo G x) = duoNests x := funext fun s => hn.1 _
    rwa [hne, ← he]

end CriticalFK.P469

#print axioms CriticalFK.P469.exists_gauge_path
