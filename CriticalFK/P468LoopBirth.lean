import CriticalFK.P468ComponentBirth

/-! The birth time and domain determined by a simple loop tour. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint Metric
open scoped Classical NNReal ENNReal
namespace CriticalFK.P468
open S05 hiding D
open P211 P212

theorem Born.full_free {d : MarkedD} {g : Geometry} {C : Set ℂ} {s : ℝ≥0}
    (B : Born d g C s) (hd : P112.Marks d) (hg : P106.Gen g) :
    C ⊆ D \ insert d.2 (range (parentTrace d g)) := by
  rw [← B.region, cuts_full_component hd hg (born_cuts B)]
  exact connectedComponentIn_subset _ _

theorem loop_birth_time {d : MarkedD} {g : Geometry} {V : Set ℂ} {s a b : ℝ≥0}
    (hd : P112.Marks d) (hg : P106.Gen g) (B : Born d g V s)
    (hin : closure V ⊆ D)
    (hloop : IsLoopTour (parentTrace d g) a b)
    (hdis : Disjoint (parentTrace d g '' Ioo a b) (parentTrace d g '' Icc 0 a))
    (hrim : frontier V = parentTrace d g '' Icc a b) : s = b := by
  have hVo : IsOpen V := P112.comp_open (P104.trace_closed hg.tame s) B.comp
  have hsb : s ≤ b := by
    by_contra hlt
    have hVT := B.before b (not_le.1 hlt)
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isClosed_closure (s := V)).isOpen_compl d.2
      (fun h => by
        have h1 := mem_ball_zero_iff.1 (hin h)
        rw [hd.2.1] at h1
        exact lt_irrefl _ h1)
    obtain ⟨e, he, hed⟩ := target_close hd hg.tame b hr
    obtain ⟨w, hw, hwf⟩ := meets_frontier (P112.comp_conn (P112.target_spec hd hg.tame b).1)
      hVo ⟨_, hVT B.probe, B.probe⟩ ⟨e, he, fun k => hb hed (subset_closure k)⟩
    rw [hrim] at hwf
    exact (target_off hd hg.tame b hw).2 (image_mono (Icc_subset_Icc_left zero_le) hwf)
  rcases hsb.eq_or_lt with he | hlt
  · exact he
  exfalso
  have hfr : parentTrace d g '' Icc a b ⊆ parentTrace d g '' Icc 0 s := by
    rw [← hrim]
    intro x hx
    have h2 := P112.frontier_rim (isCompact_Icc.image (P103.parentTrace_continuous d hg.tame)) B.comp hx
    refine h2.resolve_left fun h3 => ?_
    have h4 := mem_ball_zero_iff.1 (hin (frontier_subset_closure hx))
    have h5 := mem_sphere_zero_iff_norm.1 h3
    linarith
  obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt hloop.1 hlt)
  have hat : a < t := (le_max_left _ _).trans_lt ht1
  have hst : s < t := (le_max_right _ _).trans_lt ht1
  obtain ⟨t', ht', he⟩ := hfr ⟨t, ⟨hat.le, ht2.le⟩, rfl⟩
  rcases le_or_gt t' a with hta | hta
  · exact disjoint_left.1 hdis ⟨t, ⟨hat, ht2⟩, rfl⟩ ⟨t', ⟨zero_le, hta⟩, he⟩
  · have he' := hloop.2.2 ⟨hta.le, ht'.2.trans_lt hlt⟩ ⟨hat.le, ht2⟩ he
    exact hst.not_ge (he' ▸ ht'.2)

theorem born_at_loop_end {d : MarkedD} {g : Geometry} {C V : Set ℂ} {a b : ℝ≥0}
    (hd : P112.Marks d) (hg : P106.Gen g) (B : Born d g C b)
    (hVo : IsOpen V) (hVc : IsPreconnected V) (hVn : V.Nonempty) (hin : closure V ⊆ D)
    (hfree : V ⊆ D \ insert d.2 (range (parentTrace d g)))
    (hloop : IsLoopTour (parentTrace d g) a b)
    (hdis : Disjoint (parentTrace d g '' Ioo a b) (parentTrace d g '' Icc 0 a))
    (hrim : frontier V = parentTrace d g '' Icc a b) : C = V := by
  obtain ⟨e, he1, he2⟩ := jordan_homeo hVo hVc hVn
    ((isBounded_ball : Bornology.IsBounded (ball (0 : ℂ) 1)).subset (subset_closure.trans hin))
    (by rw [hrim]; exact tour_jordan (P103.parentTrace_continuous d hg.tame) hloop)
  have hcl : closure V = V ∪ frontier V := closure_eq_self_union_frontier V
  have hK : e '' closedBall 0 1 = closure V := by
    rw [hcl, ← ball_union_sphere, image_union, he1, he2]
  have hCfree := Born.full_free B hd hg
  have hCK : C ⊆ closure V := by
    apply no_split hd hg B hloop.1 (hK ▸ (isCompact_closedBall _ _).image e.continuous)
      (compl_disc e hK) (by rw [← hrim]; exact frontier_subset_closure)
    · refine Set.Subsingleton.isPreconnected ?_
      have key : ∀ x ∈ (sphere (0 : ℂ) 1 ∪ parentTrace d g '' Icc 0 a) ∩ closure V,
          x = parentTrace d g a := by
        rintro x ⟨hx | ⟨t, ht, rfl⟩, hxV⟩
        · have h1 := mem_ball_zero_iff.1 (hin hxV)
          have h2 := mem_sphere_zero_iff_norm.1 hx
          linarith
        · rw [hcl] at hxV
          rcases hxV with hxV | hxV
          · exact False.elim ((hfree hxV).2 (mem_insert_of_mem _ ⟨t, rfl⟩))
          · rw [hrim] at hxV
            obtain ⟨t', ht', he⟩ := hxV
            rcases ht'.1.eq_or_lt with rfl | h1
            · exact he.symm
            · rcases ht'.2.eq_or_lt with rfl | h2
              · exact he.symm.trans hloop.2.1.symm
              · exact False.elim (disjoint_left.1 hdis ⟨t', ⟨h1, h2⟩, he⟩ ⟨t, ht, rfl⟩)
      exact fun x hx y hy => (key x hx).trans (key y hy).symm
    · intro h
      have h1 := mem_ball_zero_iff.1 (hin h)
      rw [hd.2.1] at h1
      exact lt_irrefl _ h1
  have hCV : C ⊆ V := by
    intro x hx
    have h := hCK hx
    rw [hcl] at h
    refine h.resolve_right fun hr => ?_
    rw [hrim] at hr
    exact (hCfree hx).2 (mem_insert_of_mem _ (image_subset_range _ _ hr))
  refine Subset.antisymm hCV ?_
  exact P112.comp_max B.comp hVc
    (fun x hx => ⟨(hfree hx).1, fun h => (hfree hx).2
      (mem_insert_of_mem _ (image_subset_range _ _ h))⟩) (hCV B.probe) B.probe

end CriticalFK.P468

#print axioms CriticalFK.P468.loop_birth_time
#print axioms CriticalFK.P468.born_at_loop_end
