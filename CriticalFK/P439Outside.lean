import CriticalFK.P439Pair
import CriticalFK.P439Build
import CriticalFK.P439Plane

/-! P439, part 11: **U4_outside**. No hypotheses. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0
open MoT.S12E1 hiding Lists agree arc_all arc_chord arc_ray bank_part bank_total bank_wall chord_cover chord_gap contact_lt contact_null contact_one contact_order contact_sum contact_transfer exists_lists exists_pocket glue_bij glue_cont glue_cont_arc glue_inv glue_maps glue_measure glue_piece glue_run glue_seam glue_top glue_zero good match_lists piece_order piece_overlap piece_pocket pocket_piece ray_atom ray_cover ray_len ray_part_pos rho_abs rho_glue rho_map rho_mono rho_onto rho_ray rho_spec rho_zero same_times sh_bank sh_eq sh_marks sh_mem sh_mono sh_one sh_zero side_unique sum_eq total_eq
open CriticalFK.S41 (Weldable2 bank PairRem OutsideMatch closedH IsCut inSurface lenM)
open scoped ENNReal Classical

namespace CriticalFK.P439

open Way (dom dom_le)

variable {x y : Weld} {s : Side} {p : Piece}

theorem raySet_eq (s : Side) (B : Set ℝ) : raySet s B = (fun v => s.sign * v) ⁻¹' B := by
  have h : ∀ v : ℝ, s.sign * (s.sign * v) = v := fun v => by cases s <;> simp [Side.sign]
  ext v
  exact ⟨by rintro ⟨u, hu, rfl⟩; show s.sign * (s.sign * u) ∈ B; rwa [h], fun hv => ⟨_, hv, h v⟩⟩

theorem bank_ray (h : HField) (s : Side) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hm : MeasurableSet B) :
    bank 2 h s B = lenM 2 h (raySet s B) := by
  rw [raySet_eq, S41.bank, Measure.restrict_apply hm, inter_eq_left.2 hB, Measure.map_apply (measurable_const_mul _) hm]

theorem len_ray (h : HField) (s : Side) : S41.len 2 s h = lenM 2 h (raySet s (Ioi 0)) := by
  rw [← bank_Ioi, bank_ray h s Subset.rfl measurableSet_Ioi]

/-- The whole ray. -/
theorem len_one (x : Weld) (s : Side) : len (N x (some s)) (G x (some s)) 1 = x.ray (raySet s (Ioi 0)) := by
  rw [len, N_ray, show (G x (some s)).run '' Ioo 0 1 = s.physicalRay from ray_open s]
  congr 1
  ext v
  rw [raySet_eq]
  constructor
  · rintro ⟨u, hu, e⟩
    rw [← Lib.N4_5D.realPt_inj e]; exact hu
  · exact fun hv => ⟨v, hv, rfl⟩

/-- The set of the statement, on the sphere. -/
theorem image_hole {a b : Sph} {U : Region} (h : ChordChart p.F U a b) (K : Set ℂ) :
    closure (p.F '' (pt '' (K ∩ closedH))) = p.F '' hole K := by
  have hc : ContinuousOn p.F (hole K) := h.1.2.mono (hole_sub K)
  refine Subset.antisymm (closure_minimal (image_mono subset_closure) ?_) hc.image_closure
  exact ((isClosed_closure (s := pt '' (K ∩ closedH))).isCompact.image_of_continuousOn hc).isClosed

theorem off_eq {a b : Sph} {U : Region} (h : ChordChart p.F U a b) (K : Set ℂ) : offHole p (hole K) = closedH \ inSurface p K := by
  ext z
  show pt z ∈ closure half ∧ _ ↔ _ ∧ ¬ (pt z ∈ closure _)
  rw [image_hole h, pt_closed]

theorem half_off {a b : Sph} {U : Region} (h : ChordChart p.F U a b) (K : Set ℂ) : H ∩ offHole p (hole K) = H \ inSurface p K := by
  rw [off_eq h]
  ext z
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, le_of_lt (show 0 < z.im from h.1), h.2⟩⟩

theorem trace_closed (hx : Weldable2 x) {z : ℂ} (hz : z ∈ x.c.finiteTrace) : z ∈ closedH :=
  pt_closed.1 (P436.arcs_sub hx (Or.inl hz))

/-- **U4_outside**, with the lists of the pieces. -/
theorem outside {J : Side → Set ℕ} {P Q : Side → ℕ → Piece} {K K' : Set ℂ} {φ : ℂ → ℂ} (hx : Weldable2 x) (hy : Weldable2 y)
    (rx : x.ray = lenM 2 x.h) (ry : y.ray = lenM 2 y.h) (hr : PairRem H x.c.finiteTrace y.c.finiteTrace)
    (hL : ∀ t, Lists x y t (J t) (P t) (Q t)) (i₀ : Σ t, J t)
    (hf : ∀ i : Σ t, J t, i ≠ i₀ → fieldOf x (P i.1 i.2) = fieldOf y (Q i.1 i.2))
    (M : OutsideMatch (fieldOf x (P i₀.1 i₀.2)) (fieldOf y (Q i₀.1 i₀.2)) K K' φ) :
    ∃ ψ : ℂ → ℂ, OutsideMatch x.h y.h (inSurface (P i₀.1 i₀.2) K) (inSurface (Q i₀.1 i₀.2) K') ψ ∧
      ψ '' (x.c.finiteTrace \ inSurface (P i₀.1 i₀.2) K) = y.c.finiteTrace \ inSurface (Q i₀.1 i₀.2) K' := by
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
  -- the parts of the charts which are compared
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
  refine ⟨psiC x (glue x y) (fun i : Σ t, J t => P i.1 i.2) (fun i => Q i.1 i.2) (mapAt i₀ φ), ?_, ?_⟩
  · exact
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
          have hs : s.sign * (s.sign * r) = r := by cases s <;> simp [Side.sign]
          obtain ⟨-, -, -, h1, -, h2⟩ := rho_spec (s := s) hx hy hl (a := s.sign * r) (by rw [hs]; exact hr0.le)
          set b := rho x y (s.sign * r) with hb
          have hb0 : b ≠ 0 := fun h => by
            have h3 := (rho_mono hx hy hl).injective ((hb.symm.trans h).trans (rho_zero hx hy hl).symm)
            rw [h3, mul_zero] at hs; exact hr0.ne hs
          have hb1 : s.sign * b ≠ 0 := mul_ne_zero (Lib.N4_5G.sign_ne s) hb0
          have hss : s.sign * (s.sign * b) = b := by cases s <;> simp [Side.sign]
          have hpos := lt_of_le_of_ne h2 hb1.symm
          refine ⟨s.sign * b, hpos, ?_, ?_⟩
          · rw [hss]
            show value (psi x (glue x y) _ _ _ (realPt (s.sign * r))) = _
            rw [psi_arcs (Or.inr (Or.inr ⟨_, rfl⟩)), h1]; rfl
          · rw [bank_ray _ _ Ioc_subset_Ioi_self measurableSet_Ioc, bank_ray _ _ Ioc_subset_Ioi_self measurableSet_Ioc, ← rx, ← ry,
              ← rho_ray hx hy hl s hr0.le, ← hb]
            congr 3
            rw [← abs_of_pos hpos, abs_mul, Lib.N14_1.abs_sign, one_mul] }
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨z, hz, rfl⟩
      have h1 : z ∈ offHole (P i₀.1 i₀.2) (holeAt i₀ K i₀) := by rw [o1]; exact ⟨trace_closed hx hz.1, hz.2⟩
      have h2 := W.psiC_maps W' h1
      rw [o2] at h2
      exact ⟨W.psiC_trace W' h1 hz.1, h2.2⟩
    · have h1 : z ∈ offHole (Q i₀.1 i₀.2) (holeAt i₀ K' i₀) := by rw [o2]; exact ⟨trace_closed hy hz.1, hz.2⟩
      have h2 := W'.psiC_maps W h1
      rw [o1] at h2
      exact ⟨_, ⟨W'.psiC_trace W h1 hz.1, h2.2⟩, W'.psiC_left W h1⟩

theorem fieldAt_eq {t : Side} {d : CutData} (hd : d.Of 2 half (walls (sideOf t)) x.raw) {m : ℕ} (hm : (d.out m).isSome) :
    fieldAt d.out m = fieldOf x (d.piece m) := by
  obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  rw [fieldOf, ← ((list_info hd).1 _ _ _ hg).2.2]
  simp [fieldAt, hg]

/-- **U4, glued outside.** No hypotheses. -/
theorem U4_outside_of : CriticalFK.S41.U4_outside := by
  intro x y hx hy rx ry hr d e hd he s m n hm hn hh ho K K' φ M
  rw [fieldAt_eq (hd s) hm, fieldAt_eq (he s) hn] at M
  obtain ⟨J, P, Q, hL, hmJ, e1, e2, hf⟩ := lists_all hx hy hd he hm hh ho fun u => by
    have h := M.total u
    rwa [← bank_Ioi, ← bank_Ioi] at h
  have h := outside hx hy rx ry hr hL ⟨s, m, hmJ⟩ (fun i hi => hf i.1 i.2 i.2.2 fun ⟨h1, h2⟩ => hi (by
      obtain ⟨t, k, hk⟩ := i
      obtain rfl : t = s := h1
      obtain rfl : k = m := h2
      rfl)) (K := K) (K' := K') (φ := φ) (by
    show OutsideMatch (fieldOf x (P s m)) (fieldOf y (Q s m)) K K' φ
    rw [e1, e2]; exact M)
  change ∃ ψ : ℂ → ℂ, OutsideMatch x.h y.h (inSurface (P s m) K) (inSurface (Q s m) K') ψ ∧
    ψ '' (x.c.finiteTrace \ inSurface (P s m) K) = y.c.finiteTrace \ inSurface (Q s m) K' at h
  rwa [e1, e2] at h

end CriticalFK.P439
