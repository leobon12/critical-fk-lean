import CriticalFK.P439Outside
import MoT.S28C1D
import IGBlueprint.Lib.N14_1

/-! P611, part 3: the chart of a piece is injective on the closed half-plane; the pasted map near a point of the edge of the hole. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0
open MoT.S12E1 hiding Lists agree arc_all arc_chord arc_ray bank_part bank_total bank_wall chord_cover chord_gap contact_lt contact_null contact_one contact_order contact_sum contact_transfer exists_lists exists_pocket glue_bij glue_cont glue_cont_arc glue_inv glue_maps glue_measure glue_piece glue_run glue_seam glue_top glue_zero good match_lists piece_order piece_overlap piece_pocket pocket_piece ray_atom ray_cover ray_len ray_part_pos rho_abs rho_glue rho_map rho_mono rho_onto rho_ray rho_spec rho_zero same_times sh_bank sh_eq sh_marks sh_mem sh_mono sh_one sh_zero side_unique sum_eq total_eq
open CriticalFK.S41 (Weldable2 bank PairRem OutsideMatch closedH IsCut inSurface lenM)
open scoped ENNReal Classical

namespace CriticalFK.P611
open CriticalFK.P439
open Way (dom dom_le)

variable {x y : Weld} {s : Side} {p : Piece}

theorem piece_inj (hx : Weldable2 x) (hp : PieceOf x s p) : InjOn p.F (closure half) := by
  obtain ⟨q, hq, hU⟩ := P436.exists_pocket hx (S12E2.piece_comp hp)
  obtain ⟨_, _, c⟩ := S12E2.piece_chart hp
  exact S28C1.chart_inj c.1 (hU ▸ hq.2.2.2.2.1) fun z hz => (S12E2.piece_sub hp hz).1

/-- Only ∞ can go to ∞. -/
theorem piece_fin (hx : Weldable2 x) (hp : PieceOf x s p) {z : Sph} (hz : z ∈ closure half) (hn : z ≠ pole) : p.F z ≠ pole := by
  have h1 : ∀ i, (G x i).run 1 = pole := fun i => by
    cases i with
    | none => exact hx.chord.2.1
    | some t => exact ray_one t
  have key : ∀ i, ∀ u ∈ Ico (0 : ℝ) 1, (G x i).run u ≠ pole := fun i u hu h =>
    hu.2.ne ((P436.arc_all hx i).simple ⟨hu.1, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans (h1 i).symm))
  by_cases hh : z ∈ half
  · obtain ⟨_, _, c⟩ := S12E2.piece_chart hp
    exact fun h => S12E2.pole_not_half (h ▸ (S12E2.piece_sub hp (c.1.1.2.2.1.mapsTo hh)).1)
  · rcases bdry_cases hz hh with rfl | rfl | ⟨t, r, hr, rfl⟩
    · exact absurd rfl hn
    · rw [(piece_in hp).1.2.1]
      have h2 := mem_times (t := s.opp) hp
      exact key none _ ⟨h2.1, h2.2.1.trans_le h2.2.2⟩
    · obtain ⟨p0, -, p2, -, -, pi, pf⟩ := (hp.2 t).2
      have hu : p.u t r ∈ Ioo (p.a t) (p.b t) := pi ▸ mem_image_of_mem _ (show r ∈ Ioi (0 : ℝ) from hr)
      rw [pf r hr, wall_eq]
      exact key _ _ ⟨p0.trans hu.1.le, hu.2.trans_le p2⟩

/-- Points of the real line at the same length are carried to each other. -/
theorem real_mate (hx : Weldable2 x) (hy : Weldable2 y) (hl : ∀ s, ∃ J P Q, Lists x y s J P Q) (rx : x.ray = lenM 2 x.h)
    (ry : y.ray = lenM 2 y.h) (s : Side) {r : ℝ} (hr0 : 0 < r) : ∃ r' : ℝ, 0 < r' ∧
      glue x y (realPt (s.sign * r)) = realPt (s.sign * r') ∧ bank 2 x.h s (Ioc 0 r) = bank 2 y.h s (Ioc 0 r') := by
  have hs : s.sign * (s.sign * r) = r := by cases s <;> simp [Side.sign]
  obtain ⟨-, -, -, h1, -, h2⟩ := rho_spec (s := s) hx hy hl (a := s.sign * r) (by rw [hs]; exact hr0.le)
  set b := rho x y (s.sign * r) with hb
  have hb0 : b ≠ 0 := fun h => by
    have h3 := (rho_mono hx hy hl).injective ((hb.symm.trans h).trans (rho_zero hx hy hl).symm)
    rw [h3, mul_zero] at hs; exact hr0.ne hs
  have hb1 : s.sign * b ≠ 0 := mul_ne_zero (Lib.N4_5G.sign_ne s) hb0
  have hss : s.sign * (s.sign * b) = b := by cases s <;> simp [Side.sign]
  have hpos := lt_of_le_of_ne h2 hb1.symm
  refine ⟨s.sign * b, hpos, by rw [hss, h1], ?_⟩
  rw [bank_ray _ _ Ioc_subset_Ioi_self measurableSet_Ioc, bank_ray _ _ Ioc_subset_Ioi_self measurableSet_Ioc, ← rx, ← ry,
    ← rho_ray hx hy hl s hr0.le, ← hb]
  congr 3
  rw [← abs_of_pos hpos, abs_mul, Lib.N14_1.abs_sign, one_mul]

/-- `P439.outside` with its map. -/
theorem outside {J : Side → Set ℕ} {P Q : Side → ℕ → Piece} {K K' : Set ℂ} {φ : ℂ → ℂ} (hx : Weldable2 x) (hy : Weldable2 y)
    (rx : x.ray = lenM 2 x.h) (ry : y.ray = lenM 2 y.h) (hr : PairRem H x.c.finiteTrace y.c.finiteTrace)
    (hL : ∀ t, Lists x y t (J t) (P t) (Q t)) (i₀ : Σ t, J t)
    (hf : ∀ i : Σ t, J t, i ≠ i₀ → fieldOf x (P i.1 i.2) = fieldOf y (Q i.1 i.2))
    (M : OutsideMatch (fieldOf x (P i₀.1 i₀.2)) (fieldOf y (Q i₀.1 i₀.2)) K K' φ) :
    OutsideMatch x.h y.h (inSurface (P i₀.1 i₀.2) K) (inSurface (Q i₀.1 i₀.2) K')
      (psiC x (glue x y) (fun i : Σ t, J t => P i.1 i.2) (fun i => Q i.1 i.2) (mapAt i₀ φ)) := by
  have hl : ∀ s, ∃ J P Q, Lists x y s J P Q := fun s => ⟨_, _, _, hL s⟩
  have f := fine_piece hx ((hL i₀.1).left _ i₀.2.2)
  have f' := fine_piece hy ((hL i₀.1).right _ i₀.2.2)
  have W := way hx hy hL i₀ hf M (φ' := back K φ) fun z hz => back_left M hz
  have W' := way hy hx (fun t => (hL t).symm) i₀ (fun i h => (hf i h).symm) (symm M f f') (φ' := φ) fun z hz => (back_mem M hz).2
  obtain ⟨_, _, c⟩ := W.chart i₀
  obtain ⟨_, _, c'⟩ := W.chart' i₀
  have hE : holeAt i₀ K i₀ ⊆ closure half := holeAt_self i₀ K ▸ hole_sub K
  have hE' : holeAt i₀ K' i₀ ⊆ closure half := holeAt_self i₀ K' ▸ hole_sub K'
  have o1 : offHole (P i₀.1 i₀.2) (holeAt i₀ K i₀) = closedH \ inSurface (P i₀.1 i₀.2) K := by rw [holeAt_self]; exact off_eq c K
  have o2 : offHole (Q i₀.1 i₀.2) (holeAt i₀ K' i₀) = closedH \ inSurface (Q i₀.1 i₀.2) K' := by rw [holeAt_self]; exact off_eq c' K'
  have o3 : H ∩ offHole (P i₀.1 i₀.2) (holeAt i₀ K i₀) = H \ inSurface (P i₀.1 i₀.2) K := by rw [holeAt_self]; exact half_off c K
  have d1 : dom (holeAt i₀ K) i₀ = win (H \ K) := by
    refine congrArg win (Set.ext fun z => and_congr_right fun hz => not_congr ?_)
    show pt z ∈ holeAt i₀ K i₀ ↔ _
    rw [holeAt_self, mem_hole M.closed.1]
    exact ⟨fun h => h.1, fun h => ⟨h, le_of_lt (show 0 < z.im from hz)⟩⟩
  have hw : points (win (H \ K)) = H \ K := (open_diff M).interior_eq
  have hg : ∀ i, Conf (localCoord (mapAt i₀ φ i)) (dom (holeAt i₀ K) i) hWin := fun i => by
    by_cases h : i = i₀
    · subst h
      rw [d1, mapAt_self]
      refine ⟨?_, ?_, ?_⟩ <;> rw [hw]
      exacts [M.conf.1, M.bij.injOn.mono (sub_diff M), M.conf.2]
    · rw [mapAt_ne h]; exact conf_id (dom_le i)
  have hfield : ∀ i : Σ t, J t, chg 2 (dom (holeAt i₀ K) i) (localCoord (mapAt i₀ φ i)) (chg 2 hWin (localCoord (Q i.1 i.2).F) y.h) =
      restrictField (dom (holeAt i₀ K) i) (chg 2 hWin (localCoord (P i.1 i.2).F) x.h) := fun i => by
    by_cases h : i = i₀
    · subst h
      rw [d1, mapAt_self]; exact M.field
    · rw [mapAt_ne h]
      have h1 := hf i h
      unfold fieldOf at h1
      rw [h1]; exact (Pf.S17_N7.restr_eq 2 (dom_le i) _).symm
  exact
    { closed := ⟨isClosed_closure.preimage OnePoint.continuous_coe, isClosed_closure.preimage OnePoint.continuous_coe⟩
      bij := by rw [← o1, ← o2]; exact W.psiC_bij W'
      cont := by rw [← o1]; exact W.psiC_cont W' hE
      inv := ⟨_, by rw [← o2]; exact W'.psiC_cont W hE', by rw [← o1]; exact W.psiC_left W'⟩
      conf := by rw [← o3]; exact ⟨W.psiC_diff W' hE hr hg, W.psiC_half W'⟩
      field := by rw [← o3]; exact W.psiC_field W' hE hr hg hx.sobolev hy.sobolev hx.thin hfield
      total := fun s => by
        rw [len_ray, len_ray, ← rx, ← ry, ← len_one, ← len_one]
        exact total_eq hx hy hl (some s)
      length := fun s r hr0 _ => by
        obtain ⟨r', h1, h2, h3⟩ := real_mate hx hy hl rx ry s hr0
        refine ⟨r', h1, ?_, h3⟩
        show value (psi x (glue x y) _ _ _ (realPt (s.sign * r))) = _
        rw [psi_arcs (Or.inr (Or.inr ⟨_, rfl⟩)), h2]; rfl }

/-! ## The limit at a point of the edge of the hole -/

section
attribute [local instance] Lib.CurveBorel.sphMetric
variable {φ φ' : SphereMap} {ι : Type} {P Q : ι → Piece} {E E' : ι → Set Sph} {g g' : ι → SphereMap} {i₀ : ι}

/-- Off the open piece with the hole the pasted map is continuous (first part of the proof of `Way.psi_cont`). -/
theorem cont_off (W : Way x y φ φ' P Q E E' g g' i₀) : ContinuousOn (psi x φ P Q g) (closure half \ (P i₀).U) := by
  have cl : ∀ i, (P i).F '' closure half = closure (P i).U := fun i => by
    obtain ⟨_, _, c⟩ := W.chart i; exact S12E2.chart_closure c
  have cl' : ∀ i, (Q i).F '' closure half = closure (Q i).U := fun i => by
    obtain ⟨_, _, c⟩ := W.chart' i; exact S12E2.chart_closure c
  have hK : IsCompact (closure half) := isClosed_closure.isCompact
  have h1 : ContinuousOn (psi x φ P Q g) (arcs x ∪ ⋃ i : {i // i ≠ i₀}, (P i).F '' closure half) := by
    have hp : ∀ i : {i // i ≠ i₀}, ∀ w ∈ closure half, psi x φ P Q g ((P i).F w) = (Q i).F w := fun i w hw => by
      rw [W.psi_piece i hw (by rw [W.only i i.2]; exact notMem_empty _), W.gid i i.2]; rfl
    refine S12E2.paste_cont (S12E2.arcs_closed x) (fun i => cl i ▸ isClosed_closure) (W.cont.congr fun z hz => psi_arcs hz)
      (fun i => ?_) (fun i => ?_) (fun ε hε => ?_) fun ε hε => ?_
    · obtain ⟨_, _, c1⟩ := W.chart i
      obtain ⟨_, _, c2⟩ := W.chart' i
      exact S12E2.cont_image hK c1.1.2 (c2.1.2.congr fun w hw => hp i w hw)
    · exact ⟨_, mem_image_of_mem _ Lib.N1_1.pole_mem_closure_half, W.on_arcs i Lib.N1_1.pole_mem_closure_half S12E2.pole_not_half⟩
    · refine ((W.small ε hε).preimage (f := fun i : {i // i ≠ i₀} => (i : ι)) Subtype.val_injective.injOn).subset fun i hi h => hi ?_
      rw [cl i]; exact h
    · refine ((W.small' ε hε).preimage (f := fun i : {i // i ≠ i₀} => (i : ι)) Subtype.val_injective.injOn).subset fun i hi h => hi ?_
      rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      rw [hp i u hu, hp i v hv]
      exact h _ (cl' i ▸ mem_image_of_mem _ hu) _ (cl' i ▸ mem_image_of_mem _ hv)
  refine h1.mono ?_
  rintro z ⟨hz, hn⟩
  rcases W.cases hz with h | ⟨i, w, hw, rfl⟩
  · exact Or.inl h
  · exact Or.inr (mem_iUnion.2 ⟨⟨i, fun h => hn (h ▸ W.in_half i hw)⟩, w, subset_closure hw, rfl⟩)

/-- **The pasted map near the image of a point `w` of the edge of the hole.** -/
theorem lim_edge (W : Way x y φ φ' P Q E E' g g' i₀) (hi : InjOn (P i₀).F (closure half)) {w w' : Sph} (hw : w ∈ closure half)
    (hw' : w' ∈ closure half) (hl : Tendsto (g i₀) (𝓝[closure half \ E i₀] w) (𝓝 w'))
    (hb : w ∉ half → φ ((P i₀).F w) = (Q i₀).F w') :
    Tendsto (psi x φ P Q g) (𝓝[closure half \ (P i₀).F '' E i₀] ((P i₀).F w)) (𝓝 ((Q i₀).F w')) := by
  obtain ⟨_, _, c⟩ := W.chart i₀
  obtain ⟨_, _, c'⟩ := W.chart' i₀
  have hsub : closure half \ (P i₀).F '' E i₀ ⊆ (closure half \ (P i₀).U) ∪ (P i₀).F '' (closure half \ E i₀) := by
    rintro z ⟨hz, hn⟩
    by_cases hU : z ∈ (P i₀).U
    · obtain ⟨u, hu, rfl⟩ := c.1.1.2.2.1.surjOn hU
      exact Or.inr ⟨u, ⟨subset_closure hu, fun h => hn ⟨u, h, rfl⟩⟩, rfl⟩
    · exact Or.inl ⟨hz, hU⟩
  refine Tendsto.mono_left ?_ (nhdsWithin_mono _ hsub)
  rw [nhdsWithin_union]
  refine Tendsto.sup ?_ ?_
  · by_cases hh : w ∈ half
    · have hU := W.in_half i₀ hh
      have h1 : 𝓝[closure half \ (P i₀).U] ((P i₀).F w) = ⊥ :=
        notMem_closure_iff_nhdsWithin_eq_bot.1 fun h => ((isClosed_closure.sdiff c.1.1.2.1.1).closure_eq ▸ h).2 hU
      rw [h1]; exact tendsto_bot
    · have ha := W.on_arcs i₀ hw hh
      have h1 := cont_off W _ ⟨W.sub ha, fun h => W.off i₀ h ha⟩
      rw [ContinuousWithinAt, psi_arcs ha, hb hh] at h1; exact h1
  · have hK : IsCompact (closure half) := isClosed_closure.isCompact
    have hI := Lib.N14_1.continuousOn_inverseOn hK c.1.2 hi
    have hIl : ∀ u ∈ closure half, InverseOn (P i₀).F (closure half) ((P i₀).F u) = u := fun u hu => by
      have h1 := Lib.N14_1.inverseOn_spec (mem_image_of_mem (P i₀).F hu)
      exact hi h1.1 hu h1.2
    have h1 : Tendsto (InverseOn (P i₀).F (closure half)) (𝓝[(P i₀).F '' (closure half \ E i₀)] ((P i₀).F w)) (𝓝[closure half \ E i₀] w) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h2 := hI _ (mem_image_of_mem _ hw)
        rw [ContinuousWithinAt, hIl w hw] at h2
        exact h2.mono_left (nhdsWithin_mono _ (image_mono sdiff_subset))
      · filter_upwards [self_mem_nhdsWithin] with z hz
        obtain ⟨u, hu, rfl⟩ := hz
        rw [hIl u hu.1]; exact hu
    have h2 : Tendsto (g i₀) (𝓝[closure half \ E i₀] w) (𝓝[closure half] w') :=
      tendsto_nhdsWithin_iff.2 ⟨hl, by filter_upwards [self_mem_nhdsWithin] with z hz using (W.gmaps i₀ hz).1⟩
    refine ((c'.1.2 _ hw').tendsto.comp (h2.comp h1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨u, hu, rfl⟩ := hz
    show (Q i₀).F (g i₀ (InverseOn (P i₀).F (closure half) ((P i₀).F u))) = _
    rw [hIl u hu.1, W.psi_piece i₀ hu.1 hu.2]
end

end CriticalFK.P611
