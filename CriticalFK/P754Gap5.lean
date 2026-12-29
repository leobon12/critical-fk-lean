import CriticalFK.P754Prefix
import CriticalFK.P754Real
import CriticalFK.P754Mix
import CriticalFK.P471Plan

/-! P754: jump matching and the intrinsic clock for every split and for every mixture of splits (`P471.Gap5`). -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P754
open S05 S44 P471
open S07 (cutReadout branchPath MatchedJumps IntrinsicClock CornerRegular)

theorem fixed_good (hend : CompletedEndpoint) (hcrit : CritMap_exists) (htransport : Q13_transport) (hdense : Q13_dense)
    (hpath : Q15_path) (happroach : Q17_approach) {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    ∀ᵐ w ∂(K 2 s).prod (levelLaw c), Good (cutReadout 2 (labelSample c u w)) := by
  obtain ⟨v, hv, hgood⟩ := forSplits_sequence hpath hs hu
  have hvs : ∀ n, v n ∈ Ioo (0 : ℝ) 1 := by
    have h := hv.2
    rw [ae_dirac_eq] at h
    exact fun n => ⟨(h.2.2.2.1 n).1, (h.2.2.2.1 n).2.1⟩
  have hgood' : ∀ n, u < v n ∧ ∀ᵐ p ∂cutLaw (s * v n, s * (1 - v n)), CornerRegular (branchPath (cutReadout 2 p)) :=
    fun n => ⟨(hgood n).1, (hgood n).2.2.mono fun _ h => h.1⟩
  have hG : ∀ n, ∀ᵐ w ∂(K 2 s).prod (levelLaw c), Good (cutReadout 2 (labelSample c (v n) w)) := fun n =>
    fixed_sample_ae htransport hs (hvs n) c (R := fun p => Good (cutReadout 2 p))
      ((hgood n).2.2.mono fun _ h => ⟨h.2.2.1, h.2.2.2⟩)
  filter_upwards [hend s u hs hu c, fixed_real hcrit htransport hs hu c,
    ae_all_iff.2 (fun n => fixed_real hcrit htransport hs (hvs n) c),
    fixed_clock_regular hcrit hdense hpath happroach htransport hs hu c,
    ae_all_iff.2 (fun n => fixed_clock_regular hcrit hdense hpath happroach htransport hs (hvs n) c),
    fixed_sequence_clock happroach htransport hv c,
    fixed_local_shift hcrit hdense hpath happroach htransport hs hu hv hgood' c,
    fixed_length_extensions hcrit hdense hpath happroach htransport hs hu c,
    fixed_completed_ae hcrit hdense hpath happroach htransport hs hu c,
    fixed_clock_nonterminal hcrit hdense hpath happroach htransport hs hu c,
    ae_all_iff.2 hG] with w he hr hrn hc hcn hpre hsh hext hae hnt hGn
  have key : ∀ T : ℝ≥0, (T : ℝ≥0∞) < duration 2 (labelSample c u w).1 (labelSample c u w).2 →
      ∃ n, Agree (cutReadout 2 (labelSample c u w)) (cutReadout 2 (labelSample c (v n) w)) T := by
    intro T hT
    obtain ⟨S, hS⟩ := clock_above hT
    obtain ⟨n, ⟨H, hclock⟩, hn⟩ := ((hpre S).and (hsh T hT)).exists
    refine ⟨n, agree_of_prefix H hr (hrn n) rfl hclock hc.2.1 (hcn n).2.1 hS ⟨(s * (v n - u), -(s * (v n - u))), fun t ht => ?_⟩⟩
    have hl := lengths_eq he.2.1 hext hae he.2.2 ((ENNReal.coe_le_coe.2 ht).trans_lt hT)
    have e : ∀ (x : ℝ × ℝ) (q : ℝ), (x.1 + q, x.2 - q) = x + (q, -q) := fun x q => Prod.ext rfl (sub_eq_add_neg _ _)
    exact (hn t ht).trans ((e _ _).trans (congrArg (· + (s * (v n - u), -(s * (v n - u)))) hl.symm))
  constructor
  · refine matched_of_agree (fun n k hk => ?_) fun T hT => ?_
    · change (rawCut 2 _ _ n).map (pinchChild 2 _ _) = some k at hk
      obtain ⟨k₀, -, rfl⟩ := Option.map_eq_some_iff.1 hk
      exact hnt k₀.time
    · obtain ⟨n, hn⟩ := key T hT
      exact ⟨_, (hGn n).1, hn⟩
  · refine clock_of_agree fun T hT => ?_
    obtain ⟨n, hn⟩ := key T hT
    exact ⟨_, (hGn n).2, hn⟩

/-- **Gap 5 of the plan of P471.** -/
theorem Gap5_of : CriticalFK.P471.Gap5 := by
  intro hend hcrit _ htransport hdense hpath happroach ρ hρ
  exact mix_of_fixed hcrit htransport
    (fun s u hs hu => fixed_good hend hcrit htransport hdense hpath happroach hs hu 0) hρ

example : CriticalFK.P471.Gap5 := CriticalFK.P754.Gap5_of
#print axioms Gap5_of
end CriticalFK.P754
