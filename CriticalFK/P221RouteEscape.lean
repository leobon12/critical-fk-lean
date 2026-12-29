import CriticalFK.P220Routes
import IGBlueprint.Lib.N11_4AvtJoin
import IGBlueprint.Lib.N1_1Join

/-! A finite wall route can be stopped on its first exit from an open set.
The stopped route stays in the closure, including when the exit is a contact. -/
noncomputable section
open Set Topology IGBlueprint
open scoped Classical
namespace CriticalFK.P221
open S11

theorem curve_first_exit {C : Set Sph} (hC : IsOpen C)
    (a : DirectedPortion) (ha : a.start ∈ C) (hout : ¬ a.trace ⊆ C) :
    ∃ b : DirectedPortion, b.start = a.start ∧ b.finish ∈ frontier C ∧
      b.trace ⊆ a.trace ∧ b.trace ⊆ closure C := by
  obtain ⟨z, hz, hzC⟩ := not_subset.mp hout
  obtain ⟨u, hu, rfl⟩ := hz
  obtain ⟨t, ht, htC, hbefore, hlimit⟩ := Lib.N11_4Avt.first_exit hu.1
    (Lib.N17_2Window.continuous_run a).continuousOn hC ha hzC
  have hpart : (a.part 0 t).trace = a.run '' Icc 0 t :=
    Lib.N15_1.trace_part a le_rfl ht.1.le (ht.2.trans hu.2)
  have hlim : a.run t ∈ closure C := closure_mono
    (by rintro _ ⟨r, hr, rfl⟩; exact hbefore r hr) hlimit
  refine ⟨a.part 0 t, Lib.N1_1J.part_start _ _ _, ?_, ?_, ?_⟩
  · rw [Lib.N1_1J.part_finish, hC.frontier_eq]
    exact ⟨hlim, htC⟩
  · rw [hpart]
    exact image_mono (Icc_subset_Icc le_rfl (ht.2.trans hu.2))
  · rw [hpart]
    rintro _ ⟨r, hr, rfl⟩
    rcases hr.2.eq_or_lt with rfl | hrt
    · exact hlim
    · exact subset_closure (hbefore r ⟨hr.1, hrt⟩)

theorem route_prepend_nonempty {S : S10.WallSystem} {U : Set Sph}
    {x y : WallPoint} {r : List WallArc} {e : WallArc}
    (he : e.In S U) (hend : e.arc.finish = x.2)
    (hr : IsLocalRoute S U x y r) (hne : r ≠ []) :
    IsLocalRoute S U (e.vertex, e.arc.start) y (e :: r) := by
  rcases hr with ⟨hr, _⟩ | ⟨a, b, ha, hb, hav, hbv, has, hbf, hi, hc⟩
  · exact (hne hr).elim
  refine Or.inr ⟨e, b, rfl, ?_, rfl, hbv, rfl, hbf, ?_, ?_⟩
  · cases r with
    | nil => exact (hne rfl).elim
    | cons f r => simpa using hb
  · intro c hcr
    rcases List.mem_cons.mp hcr with rfl | hcr
    · exact he
    · exact hi c hcr
  · cases r with
    | nil => exact (hne rfl).elim
    | cons f r =>
      have hfa : f = a := by simpa using ha
      subst f
      exact ⟨hend.trans has.symm, hc⟩

theorem chain_first_exit {S : S10.WallSystem} {C : Set Sph} (hC : IsOpen C)
    (r : List WallArc) (e : WallArc)
    (htr : ∀ c ∈ e :: r, c.arc.trace ⊆ wallTrace S c.vertex)
    (hch : ArcChain (e :: r)) (hstart : e.arc.start ∈ C)
    (hend : ∃ b, (e :: r).getLast? = some b ∧ b.arc.finish ∉ C) :
    ∃ y : WallPoint, ∃ t, y.2 ∈ frontier C ∧ t ≠ [] ∧
      IsLocalRoute S (closure C) (e.vertex, e.arc.start) y t := by
  induction r generalizing e with
  | nil =>
    obtain ⟨b, hb, hbC⟩ := hend
    have heb : e = b := by simpa using hb
    subst b
    obtain ⟨a, has, haf, hat, haC⟩ := curve_first_exit hC e.arc hstart
      (fun h => hbC (h (P220.curve_finish_mem _)))
    let c : WallArc := ⟨e.vertex, a⟩
    refine ⟨(e.vertex, a.finish), [c], haf, by simp, Or.inr
      ⟨c, c, rfl, rfl, rfl, rfl, has, rfl, ?_, trivial⟩⟩
    simpa [c, WallArc.In] using And.intro (hat.trans (htr e (by simp))) haC
  | cons f r ih =>
    by_cases heC : e.arc.trace ⊆ C
    · have hfC : f.arc.start ∈ C := hch.1 ▸ heC (P220.curve_finish_mem _)
      obtain ⟨y, t, hy, hne, ht⟩ := ih f
        (fun c hc => htr c (List.mem_cons_of_mem _ hc)) hch.2 hfC
        (by simpa using hend)
      exact ⟨y, e :: t, hy, by simp, route_prepend_nonempty
        ⟨htr e (by simp), heC.trans subset_closure⟩ hch.1 ht hne⟩
    · obtain ⟨a, has, haf, hat, haC⟩ := curve_first_exit hC e.arc hstart heC
      let c : WallArc := ⟨e.vertex, a⟩
      refine ⟨(e.vertex, a.finish), [c], haf, by simp, Or.inr
        ⟨c, c, rfl, rfl, rfl, rfl, has, rfl, ?_, trivial⟩⟩
      simpa [c, WallArc.In] using And.intro (hat.trans (htr e (by simp))) haC

theorem route_first_exit {S : S10.WallSystem} {C : Set Sph} (hC : IsOpen C)
    {x y : WallPoint} {r : List WallArc} (hr : IsLocalRoute S univ x y r)
    (hx : x.2 ∈ C) (hy : y.2 ∉ C) :
    ∃ z : WallPoint, z.2 ∈ frontier C ∧
      localWallDistance S (closure C) x z < ⊤ := by
  rcases hr with ⟨rfl, rfl, _⟩ | ⟨a, b, ha, hb, hav, hbv, has, hbf, hi, hc⟩
  · exact (hy hx).elim
  cases r with
  | nil => simp at ha
  | cons e r =>
    have hea : e = a := by simpa using ha
    subst e
    obtain ⟨z, t, hz, _, ht⟩ := chain_first_exit hC r a
      (fun c hc => (hi c hc).1) hc (has.symm ▸ hx) ⟨b, hb, hbf.symm ▸ hy⟩
    refine ⟨z, hz, (P220.localWallDistance_lt_top_iff _ _ _ _).mpr ⟨t, ?_⟩⟩
    have he : (a.vertex, a.arc.start) = x := Prod.ext hav has
    rwa [he] at ht

end CriticalFK.P221
