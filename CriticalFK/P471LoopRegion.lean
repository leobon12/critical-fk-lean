import CriticalFK.P471LoopBirth
import CriticalFK.P229Track

/-! A completed loop is born at its end; strict domain growth excludes an earlier birth. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 P211 P212
variable {d : MarkedD} {g : Geometry}

theorem born_of_loop_region (hd : P112.Marks d) (hg : P106.Gen g)
    {C : Set ℂ} (hCo : IsOpen C) (hCc : IsPreconnected C) (hCn : C.Nonempty)
    (hCD : C ⊆ IGBlueprint.D) (hy : d.2 ∉ closure C)
    {a b : ℝ≥0} (hab : a < b) (hoff : ∀ t ≤ b, parentTrace d g t ∉ C)
    (hrim : frontier C = parentTrace d g '' Icc a b) :
    ∃ q, P100.Cuts d g q ∧ bornRegion d g q = C ∧ (birthTime d g q).toNNReal = b := by
  obtain ⟨q, hq⟩ := hCn
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl d.2 hy
  have hgone : q ∉ targetComponent d g b := by
    intro hqT
    obtain ⟨e, he, hed⟩ := target_close hd hg.tame b hr
    obtain ⟨w, hw, hwf⟩ := meets_frontier (P112.comp_conn (P112.target_spec hd hg.tame b).1)
      hCo ⟨q, hqT, hq⟩ ⟨e, he, fun k => hb hed (subset_closure k)⟩
    rw [hrim] at hwf
    exact (target_off hd hg.tame b hw).2 (image_mono (Icc_subset_Icc_left zero_le) hwf)
  have hfin : birthTime d g q < ⊤ :=
    lt_of_le_of_lt (iInf_le_of_le ⟨b, hgone⟩ le_rfl) ENNReal.coe_lt_top
  set s := (birthTime d g q).toNNReal with hs
  have hsb : s ≤ b := ENNReal.toNNReal_mono ENNReal.coe_ne_top
    (iInf_le_of_le ⟨b, hgone⟩ le_rfl : birthTime d g q ≤ (b : ℝ≥0∞))
  have hnot := not_mem_birth hd hg.tame hfin
  have hCs : C ⊆ IGBlueprint.D \ parentTrace d g '' Icc 0 s := by
    intro x hx
    exact ⟨hCD hx, by rintro ⟨u, hu, rfl⟩; exact hoff u (hu.2.trans hsb) hx⟩
  have hqB : q ∈ bornRegion d g q := mem_connectedComponentIn (hCs hq)
  have hB : IsComp (IGBlueprint.D \ parentTrace d g '' Icc 0 s) (bornRegion d g q) :=
    ⟨q, hCs hq, rfl⟩
  have hTd : Disjoint (bornRegion d g q) (targetComponent d g s) :=
    disjoint_left.2 fun x hx hx' =>
      hnot (P112.comp_eq hB (P112.target_spec hd hg.tame s).1 hx hx' ▸ hqB)
  have hBo := P112.comp_open (P104.trace_closed hg.tame s) hB
  have hreg : bornRegion d g q = C := by
    refine Subset.antisymm ?_ (P112.comp_max hB hCc hCs hq hqB)
    intro x hx
    by_contra hxc
    obtain ⟨w, hw, hwf⟩ := meets_frontier (P112.comp_conn hB) hCo ⟨q, hqB, hq⟩ ⟨x, hx, hxc⟩
    rw [hrim] at hwf
    obtain ⟨t, -, rfl⟩ := hwf
    rcases le_total t s with ht | ht
    · exact (P112.comp_sub hB hw).2 ⟨t, ⟨zero_le, ht⟩, rfl⟩
    · exact no_return hd hg ht hBo hTd hw
  have hcut : P100.Cuts d g q := ⟨hCD hq, hfin, hqB, fun he => hnot (he ▸ hqB)⟩
  have hbs : b ≤ s := by
    by_contra hn
    have hlt : s < b := not_le.1 hn
    have hfr : parentTrace d g '' Icc a b ⊆
        sphere (0 : ℂ) 1 ∪ parentTrace d g '' Icc 0 s := by
      rw [← hrim]
      exact P112.frontier_rim (isCompact_Icc.image (P103.parentTrace_continuous d hg.tame))
        (hreg ▸ hB)
    have he : complementAt d g (max s a) = complementAt d g b := by
      apply Subset.antisymm
      · rintro x ⟨hx, hxoff⟩
        refine ⟨hx, ?_⟩
        rintro ⟨t, ht, rfl⟩
        by_cases ht' : t ≤ max s a
        · exact hxoff ⟨t, ⟨zero_le, ht'⟩, rfl⟩
        · rcases hfr ⟨t, ⟨(le_max_right s a).trans (not_le.1 ht').le, ht.2⟩, rfl⟩ with h | h
          · have h1 := mem_ball_zero_iff.1 hx
            have h2 := mem_sphere_zero_iff_norm.1 h
            linarith
          · exact hxoff (image_mono (Icc_subset_Icc_right (le_max_left s a)) h)
      · exact fun x hx => ⟨hx.1, fun hx' => hx.2
          (image_mono (Icc_subset_Icc_right (max_le hsb hab.le)) hx')⟩
    have htarg : targetComponent d g (max s a) = targetComponent d g b := by
      apply P103.target_unique (d := d) (g := g) (s := b)
      · exact ⟨he ▸ (P112.target_spec hd hg.tame (max s a)).1,
          (P112.target_spec hd hg.tame (max s a)).2⟩
      · exact P112.target_spec hd hg.tame b
    exact (max_lt hlt hab).ne (P229.target_inj hd hg htarg)
  exact ⟨q, hcut, hreg, hsb.antisymm hbs⟩

theorem raw_of_loop_region (hd : P112.Marks d) (hg : P106.Gen g)
    {C : Set ℂ} (hCo : IsOpen C) (hCc : IsPreconnected C) (hCn : C.Nonempty)
    (hCD : C ⊆ IGBlueprint.D) (hy : d.2 ∉ closure C)
    {a b : ℝ≥0} (hab : a < b) (hoff : ∀ t ≤ b, parentTrace d g t ∉ C)
    (hrim : frontier C = parentTrace d g '' Icc a b) (hp : isPositiveBirth g b) :
    ∃ n c, rawCut 2 d g n = some c ∧ c.time = b ∧ c.positive = true := by
  obtain ⟨q, hq, -, htime⟩ := born_of_loop_region hd hg hCo hCc hCn hCD hy hab hoff hrim
  have hf : P100.Fair g := ⟨hg.tame, hg.full0⟩
  have ht := hq.birth_eq hd hf (hq.probe hd hf)
  refine ⟨_, _, hq.raw hd hf 2, ?_, ?_⟩
  · change (birthTime d g _).toNNReal = b
    rw [ht, htime]
  · change decide (isPositiveBirth g (birthTime d g _).toNNReal) = true
    rw [ht, htime]
    exact decide_eq_true hp

#print axioms raw_of_loop_region
end CriticalFK.P471
