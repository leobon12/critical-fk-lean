import CriticalFK.P212Birth
import CriticalFK.P100Match

/-! A region bounded by a completed tour is recorded at the end of that tour. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint Metric
open scoped ENNReal NNReal Classical
namespace CriticalFK.P471
open S05 P211 P212
variable {d : MarkedD} {g : Geometry}

theorem born_of_loop (hd : P112.Marks d) (hg : P106.Gen g)
    {C : Set ℂ} (hCo : IsOpen C) (hCc : IsPreconnected C) (hCn : C.Nonempty)
    (hCD : closure C ⊆ IGBlueprint.D) (hoff : ∀ t, parentTrace d g t ∉ C)
    {a b : ℝ≥0} (hab : a < b)
    (hrim : frontier C = parentTrace d g '' Icc a b)
    (hnew : Disjoint (parentTrace d g '' Ioo a b) (parentTrace d g '' Icc 0 a))
    (hinj : InjOn (parentTrace d g) (Ico a b)) :
    ∃ q, P100.Cuts d g q ∧ bornRegion d g q = C ∧ (birthTime d g q).toNNReal = b := by
  obtain ⟨q, hq⟩ := hCn
  have hyC : d.2 ∉ closure C := fun k => by
    have h1 := mem_ball_zero_iff.1 (hCD k)
    have h2 : ‖d.2‖ = 1 := hd.2.1
    linarith
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl d.2 hyC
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
  have hnot := not_mem_birth hd hg.tame hfin
  have hCs : ∀ t : ℝ≥0, C ⊆ IGBlueprint.D \ parentTrace d g '' Icc 0 t := by
    intro t x hx
    exact ⟨hCD (subset_closure hx), by rintro ⟨u, -, rfl⟩; exact hoff u hx⟩
  have hqB : q ∈ bornRegion d g q := mem_connectedComponentIn (hCs s hq)
  have hB : IsComp (IGBlueprint.D \ parentTrace d g '' Icc 0 s) (bornRegion d g q) :=
    ⟨q, hCs s hq, rfl⟩
  have hTd : Disjoint (bornRegion d g q) (targetComponent d g s) :=
    disjoint_left.2 fun x hx hx' =>
      hnot (P112.comp_eq hB (P112.target_spec hd hg.tame s).1 hx hx' ▸ hqB)
  have hBo := P112.comp_open (P104.trace_closed hg.tame s) hB
  have hreg : bornRegion d g q = C := by
    refine Subset.antisymm ?_ (P112.comp_max hB hCc (hCs s) hq hqB)
    intro x hx
    by_contra hxc
    obtain ⟨w, hw, hwf⟩ := meets_frontier (P112.comp_conn hB) hCo ⟨q, hqB, hq⟩ ⟨x, hx, hxc⟩
    rw [hrim] at hwf
    obtain ⟨t, -, rfl⟩ := hwf
    rcases le_total t s with ht | ht
    · exact (P112.comp_sub hB hw).2 ⟨t, ⟨zero_le, ht⟩, rfl⟩
    · exact no_return hd hg ht hBo hTd hw
  have hcut : P100.Cuts d g q :=
    ⟨hCD (subset_closure hq), hfin, hqB, fun he => hnot (he ▸ hqB)⟩
  have hsb : s ≤ b := by
    have := ENNReal.toNNReal_mono ENNReal.coe_ne_top
      (iInf_le_of_le ⟨b, hgone⟩ le_rfl : birthTime d g q ≤ (b : ℝ≥0∞))
    change (birthTime d g q).toNNReal ≤ b
    exact this
  have hbs : b ≤ s := by
    by_contra hn
    have hlt : s < b := not_le.1 hn
    have hfr : parentTrace d g '' Icc a b ⊆ parentTrace d g '' Icc 0 s := by
      rw [← hrim]
      intro x hx
      have h2 := P112.frontier_rim (isCompact_Icc.image (P103.parentTrace_continuous d hg.tame))
        (hreg ▸ hB) hx
      refine h2.resolve_left fun h3 => ?_
      have h4 := mem_ball_zero_iff.1 (hCD (frontier_subset_closure hx))
      have h5 := mem_sphere_zero_iff_norm.1 h3
      linarith
    obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt hab hlt)
    have hat : a < t := (le_max_left _ _).trans_lt ht1
    have hst : s < t := (le_max_right _ _).trans_lt ht1
    obtain ⟨t', ht', e⟩ := hfr ⟨t, ⟨hat.le, ht2.le⟩, rfl⟩
    rcases le_or_gt t' a with k | k
    · exact disjoint_left.1 hnew ⟨t, ⟨hat, ht2⟩, rfl⟩ ⟨t', ⟨zero_le, k⟩, e⟩
    · have he := hinj ⟨k.le, ht'.2.trans_lt hlt⟩ ⟨hat.le, ht2⟩ e
      exact hst.not_ge (he ▸ ht'.2)
  exact ⟨q, hcut, hreg, hsb.antisymm hbs⟩

theorem raw_of_loop (hd : P112.Marks d) (hg : P106.Gen g)
    {C : Set ℂ} (hCo : IsOpen C) (hCc : IsPreconnected C) (hCn : C.Nonempty)
    (hCD : closure C ⊆ IGBlueprint.D) (hoff : ∀ t, parentTrace d g t ∉ C)
    {a b : ℝ≥0} (hab : a < b)
    (hrim : frontier C = parentTrace d g '' Icc a b)
    (hnew : Disjoint (parentTrace d g '' Ioo a b) (parentTrace d g '' Icc 0 a))
    (hinj : InjOn (parentTrace d g) (Ico a b)) (hp : isPositiveBirth g b) :
    ∃ n c, rawCut 2 d g n = some c ∧ c.time = b ∧ c.positive = true := by
  obtain ⟨q, hq, -, htime⟩ := born_of_loop hd hg hCo hCc hCn hCD hoff hab hrim hnew hinj
  have hf : P100.Fair g := ⟨hg.tame, hg.full0⟩
  have ht := hq.birth_eq hd hf (hq.probe hd hf)
  refine ⟨_, _, hq.raw hd hf 2, ?_, ?_⟩
  · change (birthTime d g _).toNNReal = b
    rw [ht, htime]
  · change decide (isPositiveBirth g (birthTime d g _).toNNReal) = true
    rw [ht, htime]
    exact decide_eq_true hp

#print axioms raw_of_loop
end CriticalFK.P471
