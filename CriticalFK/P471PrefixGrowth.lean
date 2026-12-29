import CriticalFK.P471FixedGeometry
import CriticalFK.P471FixedClock

/-! A prescribed-target clock cannot stop while raw positive cuts remain. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 S07 P230

variable {d d' : MarkedD} {g g' : Geometry} {S : ℝ≥0}

theorem CommonPrefix.positive_index (H : CommonPrefix d d' g g' S)
    (hd : P112.Marks d) (hg : Toured g) (hg' : Toured g')
    (hf : d'.1.1 = d.1.1)
    (hclock : ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 d' g' (H.time r))
    {n : ℕ} (hn : n ∈ posi d g) (ht : rawT d g n ≤ S) :
    n ∈ posi d' g' ∧ qT d' g' n = qT d g n := by
  obtain ⟨c, hc, hp⟩ := hn
  have he := (raw_fields hc).2.1
  obtain ⟨c', hc', hp', ht', -⟩ := H.raw_positive hd hg hg' hf hc (he ▸ ht) hp
  refine ⟨⟨c', hc', hp'⟩, ?_⟩
  unfold qT
  rw [← (raw_fields hc').2.1, ht', he, ← hclock _ ht]

theorem positive_fiber_card (hM : MatchedJumps (cutReadout 2 (d, g)))
    (t : ℝ≥0) : {n | n ∈ posi d g ∧ qT d g n = t}.ncard ≤ 3 := by
  have hi : InjOn (fun n => ((cutReadout 2 (d, g)).exploration.offspring n).map
      PinchDisk.side) {n | n ∈ posi d g ∧ qT d g n = t} := by
    rintro n ⟨hn, h1⟩ m ⟨hm, h2⟩ he
    obtain ⟨-, c, hc, ht, -⟩ := posi_jump hM hn
    obtain ⟨-, e, he', ht', -⟩ := posi_jump hM hm
    simp only [hc, he', Option.map_some, Option.some.injEq] at he
    exact jump_unique hM hc he' (by rw [ht, ht', h1, h2]) he
  simpa using ncard_le_ncard_of_injOn _ (fun _ _ => mem_univ _) hi
    (finite_univ : (univ : Set (Option Bool)).Finite)

theorem clock_nonterminal_of_prefixes (hd : P112.Marks d) (hg : Toured g)
    (hL : Late d g) (hm : Monotone (quantumClock 2 d g))
    (h0 : ∀ r, 0 ≤ quantumClock 2 d g r)
    (hpre : ∀ S, ∃ d' g', ∃ H : CommonPrefix d d' g g' S,
      d'.1.1 = d.1.1 ∧ Toured g' ∧ MatchedJumps (cutReadout 2 (d', g')) ∧
      ∀ r ≤ S, quantumClock 2 d g r = quantumClock 2 d' g' (H.time r))
    (s : ℝ≥0) : ENNReal.ofReal (quantumClock 2 d g s) < duration 2 d g := by
  by_contra hlt
  have hbound : duration 2 d g ≤ ENNReal.ofReal (quantumClock 2 d g s) := not_lt.1 hlt
  have hconst : ∀ t, s ≤ t → quantumClock 2 d g t = quantumClock 2 d g s := by
    intro t ht
    apply le_antisymm _ (hm ht)
    apply (ENNReal.ofReal_le_ofReal_iff (h0 s)).1
    exact (le_iSup (fun r => ENNReal.ofReal (quantumClock 2 d g r)) t).trans hbound
  let A := {n | n ∈ posi d g ∧ s < rawT d g n}
  have hA : A.Infinite := by
    intro hfin
    obtain ⟨n, hn, hsn⟩ := hL s
    obtain ⟨m, hm, hmax⟩ := Set.exists_max_image A (rawT d g) hfin ⟨n, hn, hsn⟩
    obtain ⟨k, hk, hmk⟩ := hL (rawT d g m)
    exact hmk.not_ge (hmax k ⟨hk, hm.2.trans hmk⟩)
  obtain ⟨B, hBA, hB, hcard⟩ := hA.exists_subset_ncard_eq 4
  obtain ⟨S, hS⟩ := (hB.image (rawT d g)).bddAbove
  obtain ⟨d', g', H, hf, hg', hM, hclock⟩ := hpre S
  have hsub : B ⊆ {n | n ∈ posi d' g' ∧ qT d' g' n =
      (quantumClock 2 d g s).toNNReal} := by
    intro n hn
    obtain ⟨hp, he⟩ := H.positive_index hd hg hg' hf hclock (hBA hn).1
      (hS (mem_image_of_mem _ hn))
    exact ⟨hp, he.trans (congrArg Real.toNNReal (hconst _ (hBA hn).2.le))⟩
  have hle := (ncard_le_ncard hsub (positive_clock_fiber hM _)).trans
    (positive_fiber_card hM _)
  omega

theorem fixed_clock_nonterminal (hcrit : S44.CritMap_exists) (hdense : S44.Q13_dense)
    (hpath : S44.Q15_path) (happroach : S44.Q17_approach) (htransport : S44.Q13_transport)
    {s u : ℝ} (hs : 0 < s) (hu : u ∈ Ioo (0 : ℝ) 1) (c : ℝ) :
    ∀ᵐ w ∂(K 2 s).prod (S44.levelLaw c),
      let p := labelSample c u w
      ∀ r, ENNReal.ofReal (quantumClock 2 p.1 p.2 r) < duration 2 p.1 p.2 := by
  obtain ⟨v, hv, hgood⟩ := forSplits_sequence hpath hs hu
  have hvs : ∀ n, v n ∈ Ioo (0 : ℝ) 1 := by
    have h := hv.2
    rw [ae_dirac_eq] at h
    exact fun n => ⟨(h.2.2.2.1 n).1, (h.2.2.2.1 n).2.1⟩
  have hM : ∀ n, ∀ᵐ w ∂(K 2 s).prod (S44.levelLaw c),
      MatchedJumps (cutReadout 2 (labelSample c (v n) w)) := fun n =>
    fixed_sample_ae htransport hs (hvs n) c ((hgood n).2.2.mono fun _ h => h.2.2.1)
  have hL := fixed_sample_ae htransport hs hu c
    (cutLaw_late hcrit hdense (z := (s * u, s * (1 - u)))
      ⟨mul_pos hs hu.1, mul_pos hs (sub_pos.2 hu.2)⟩)
  filter_upwards [fixed_marks hs hu c, fixed_toured htransport hs hu c, hL,
    fixed_clock_regular hcrit hdense hpath happroach htransport hs hu c,
    fixed_sequence_clock happroach htransport hv c, ae_all_iff.2 hM,
    ae_all_iff.2 (fun n => fixed_toured htransport hs (hvs n) c)]
    with w hd hg hL hr hpre hM hg'
  apply clock_nonterminal_of_prefixes hd hg hL hr.2.1 hr.2.2
  intro S
  obtain ⟨n, H, he⟩ := (hpre S).exists
  exact ⟨_, _, H, rfl, hg' n, hM n, he⟩

#print axioms fixed_clock_nonterminal
end CriticalFK.P471
