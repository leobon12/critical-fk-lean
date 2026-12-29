import CriticalFK.P439Glue
import CriticalFK.P439Sphere
import CriticalFK.P439Way
import CriticalFK.P436Paste

/-! P439, part 9: the `Way` of two surfaces whose pieces agree but one, which agrees outside a closed set. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0
open MoT.S12E1 hiding Lists agree arc_all arc_chord arc_ray bank_part bank_total bank_wall chord_cover chord_gap contact_lt contact_null contact_one contact_order contact_sum contact_transfer exists_lists exists_pocket glue_bij glue_cont glue_cont_arc glue_inv glue_maps glue_measure glue_piece glue_run glue_seam glue_top glue_zero good match_lists piece_order piece_overlap piece_pocket pocket_piece ray_atom ray_cover ray_len ray_part_pos rho_abs rho_glue rho_map rho_mono rho_onto rho_ray rho_spec rho_zero same_times sh_bank sh_eq sh_marks sh_mem sh_mono sh_one sh_zero side_unique sum_eq total_eq
open CriticalFK.S41 (Weldable2 bank PairRem OutsideMatch closedH)
open scoped ENNReal Classical

namespace CriticalFK.P439

variable {x y : Weld} {s : Side} {p : Piece}

/-- The field of a piece. -/
def fieldOf (x : Weld) (p : Piece) : HField := chg 2 hWin (localCoord p.F) x.h

theorem bank_point (hx : Weldable2 x) (hp : PieceOf x s p) (t : Side) {r : ℝ} (hr : 0 < r) :
    bank 2 (fieldOf x p) t (Ioc 0 r) = bank 2 (fieldOf x p) t (Ioo 0 r) := by
  refine le_antisymm ?_ (measure_mono Ioo_subset_Ioc_self)
  have h0 : bank 2 (fieldOf x p) t {r} = 0 := by
    rw [fieldOf, P436.bank_wall hx hp t (singleton_subset_iff.2 hr) (measurableSet_singleton r), image_singleton, image_singleton]
    exact (P436.arc_all hx _).atom _
  refine (measure_mono (t := Ioo 0 r ∪ {r}) fun u hu => ?_).trans ((measure_union_le _ _).trans (by rw [h0, add_zero]))
  rcases hu.2.eq_or_lt with h | h
  · exact Or.inr h
  · exact Or.inl ⟨hu.1, h⟩

/-- Both banks of a piece have finite length and full support. -/
theorem fine_piece (hx : Weldable2 x) (hp : PieceOf x s p) : Fine (fieldOf x p) where
  pos t a b ha hab := by
    obtain ⟨c, hc1, hc2⟩ := exists_between hab
    obtain ⟨d, hd1, hd2⟩ := exists_between hc2
    have hc0 : 0 < c := ha.trans_lt hc1
    obtain ⟨p0, -, p2, -, pm, pi, -⟩ := (hp.2 t).2
    have m1 : p.u t c ∈ Ioo (p.a t) (p.b t) := pi ▸ mem_image_of_mem _ (show c ∈ Ioi (0 : ℝ) from hc0)
    have m2 : p.u t d ∈ Ioo (p.a t) (p.b t) := pi ▸ mem_image_of_mem _ (show d ∈ Ioi (0 : ℝ) from hc0.trans hd1)
    rw [fieldOf, P436.bank_wall hx hp t (fun u hu => ha.trans_lt hu.1) measurableSet_Ioo]
    refine ((P436.arc_all hx _).pos (p.u t c) (p.u t d) (p0.trans m1.1.le) (pm hc0 (hc0.trans hd1) hd1) (m2.2.le.trans p2)).trans_le
      (measure_mono (image_mono fun v hv => ?_))
    obtain ⟨r, hr, rfl⟩ : v ∈ p.u t '' Ioi 0 := pi ▸ ⟨m1.1.trans hv.1, hv.2.trans m2.2⟩
    exact ⟨r, ⟨hc1.trans ((pm.lt_iff_lt hc0 hr).1 hv.1), ((pm.lt_iff_lt hr (hc0.trans hd1)).1 hv.2).trans hd2⟩, rfl⟩
  fin t := by
    obtain ⟨p0, p1, p2⟩ := mem_times (t := t) hp
    rw [← bank_Ioi, fieldOf, P436.bank_total hx hp t]
    cases h : arcOf s t with
    | none => rw [N_chord]; exact (measure_mono (subset_univ _)).trans_lt hx.total.1
    | some t' =>
      rw [N_ray]
      refine (measure_mono fun a ha => ?_).trans_lt (hx.total.2 t')
      have h1 : 0 < t'.sign * a := (ray_part t' p0 p1 p2).2.2 ha
      exact ⟨t'.sign * a, h1, by cases t' <;> simp [Side.sign]⟩

section
variable (hx : Weldable2 x) (hy : Weldable2 y) (hl : ∀ s, ∃ J P Q, Lists x y s J P Q)
include hx hy hl

/-- To every point of the bank of a piece belongs a point at the same length of the other piece. -/
theorem same_length {J : Set ℕ} {P Q : ℕ → Piece} (h : Lists x y s J P Q) {m : ℕ} (hm : m ∈ J) (t : Side) {r : ℝ} (hr : 0 < r) :
    ∃ r' > 0, bank 2 (fieldOf x (P m)) t (Ioo 0 r) = bank 2 (fieldOf y (Q m)) t (Ioo 0 r') := by
  have hp := h.left m hm
  have hq := h.right m hm
  have h1 := mem_times (t := t) hp
  have h2 := mem_times (t := t) hq
  have pi := (hp.2 t).2.2.2.2.2.2.1
  have qi := (hq.2 t).2.2.2.2.2.2.1
  have m1 : (P m).u t r ∈ Ioo ((P m).a t) ((P m).b t) := pi ▸ mem_image_of_mem _ (show r ∈ Ioi (0 : ℝ) from hr)
  have hu : (P m).u t r ∈ Icc (0 : ℝ) 1 := ⟨h1.1.trans m1.1.le, m1.2.le.trans h1.2.2⟩
  have ha : (P m).a t ∈ Icc (0 : ℝ) 1 := ⟨h1.1, h1.2.1.le.trans h1.2.2⟩
  have hb : (P m).b t ∈ Icc (0 : ℝ) 1 := ⟨h1.1.trans h1.2.1.le, h1.2.2⟩
  obtain ⟨e1, e2⟩ := sh_marks hx hy hl h hm t
  have hmono := sh_mono hx hy hl (arcOf s t)
  have m2 : sh x y (arcOf s t) ((P m).u t r) ∈ Ioo ((Q m).a t) ((Q m).b t) := by
    rw [← e1, ← e2]; exact ⟨hmono ha hu m1.1, hmono hu hb m1.2⟩
  obtain ⟨r', hr', e3⟩ : sh x y (arcOf s t) ((P m).u t r) ∈ (Q m).u t '' Ioi 0 := qi ▸ m2
  refine ⟨r', hr', ?_⟩
  have s1 := (shift_spec (P436.arc_all hx (arcOf s t)) (P436.arc_all hy (arcOf s t)) (total_eq hx hy hl _) hu).2
  have s2 := (shift_spec (P436.arc_all hx (arcOf s t)) (P436.arc_all hy (arcOf s t)) (total_eq hx hy hl _) ha).2
  change len _ _ (sh x y (arcOf s t) _) = _ at s1 s2
  rw [← e3, len_add (P436.arc_all hy _) h2.1 (e3 ▸ m2.1.le) ((e3 ▸ m2.2.le).trans h2.2.2),
    len_add (P436.arc_all hx _) h1.1 m1.1.le hu.2] at s1
  rw [e1] at s2
  rw [s2] at s1
  have hfin : len (N x (arcOf s t)) (G x (arcOf s t)) ((P m).a t) ≠ ⊤ :=
    (len_fin (P436.arc_all hx _) (h1.2.1.trans_le h1.2.2)).ne
  rw [fieldOf, fieldOf, P436.bank_part hx hp t hr, P436.bank_part hy hq t hr']
  exact ((ENNReal.add_right_inj hfin).1 s1).symm

theorem glue_half {z : Sph} (hz : z ∈ arcs x) : glue x y z ∈ half ↔ z ∈ half := by
  have key : ∀ {x y : Weld}, Weldable2 x → Weldable2 y → (∀ s, ∃ J P Q, Lists x y s J P Q) → ∀ {z : Sph}, z ∈ arcs x →
      z ∉ half → glue x y z ∉ half := by
    intro x y hx hy hl z hz hn
    rcases Lib.N53_1Fin.closure_half_cases (P436.arcs_sub hx hz) with h' | rfl | ⟨a, rfl⟩
    · exact absurd h' hn
    · rw [glue_top hx hy hl]; exact S12E2.pole_not_half
    · rw [rho_glue hx hy hl]; exact S12E2.real_not_half _
  have hl' : ∀ s, ∃ J P Q, Lists y x s J P Q := fun s => by obtain ⟨J, P, Q, h⟩ := hl s; exact ⟨J, Q, P, h.symm⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hn; exact key hx hy hl hz hn h
  · by_contra hn
    exact key hy hx hl' (glue_maps hx hy hl hz) hn (by rw [glue_inv hx hy hl hz]; exact h)

end

section
variable {J : Side → Set ℕ} {P Q : Side → ℕ → Piece} {m : ℕ} {K K' : Set ℂ} {φ φ' : ℂ → ℂ}

/-- The holes of the pieces. -/
def holeAt (i₀ : Σ t, J t) (K : Set ℂ) (i : Σ t, J t) : Set Sph := if i = i₀ then hole K else ∅
/-- The maps of the charts. -/
def mapAt (i₀ : Σ t, J t) (φ : ℂ → ℂ) (i : Σ t, J t) : SphereMap := if i = i₀ then atInfinity φ else id

theorem holeAt_self (i₀ : Σ t, J t) (K : Set ℂ) : holeAt i₀ K i₀ = hole K := ite_eq_left rfl
theorem holeAt_ne {i₀ i : Σ t, J t} (h : i ≠ i₀) (K : Set ℂ) : holeAt i₀ K i = ∅ := ite_eq_right h
theorem mapAt_self (i₀ : Σ t, J t) (φ : ℂ → ℂ) : mapAt i₀ φ i₀ = atInfinity φ := ite_eq_left rfl
theorem mapAt_ne {i₀ i : Σ t, J t} (h : i ≠ i₀) (φ : ℂ → ℂ) : mapAt i₀ φ i = id := ite_eq_right h

theorem pieces_inj (hx : Weldable2 x) (h1 : ∀ s, ∀ m ∈ J s, PieceOf x s (P s m)) (h2 : ∀ s, InjOn (fun m => (P s m).U) (J s)) :
    Function.Injective fun i : Σ s, J s => (P i.1 i.2).U := by
  rintro ⟨s, m, hm⟩ ⟨s', m', hm'⟩ e
  obtain rfl := P436.side_unique hx (h1 s m hm) (h1 s' m' hm') e
  obtain rfl := h2 s hm hm' e
  rfl

theorem bdry_cases {w : Sph} (hw : w ∈ closure half) (hn : w ∉ half) :
    w = pole ∨ w = pt 0 ∨ ∃ (t : Side) (r : ℝ), 0 < r ∧ w = realPt (t.sign * r) := by
  rcases Lib.N53_1Fin.closure_half_cases hw with h | h | ⟨a, rfl⟩
  · exact absurd h hn
  · exact Or.inl h
  · rcases real_cases (a : ℂ) (Complex.ofReal_im a) with h | ⟨t, r, hr, h⟩
    · exact Or.inr (Or.inl (congrArg pt h))
    · exact Or.inr (Or.inr ⟨t, r, hr, congrArg pt h⟩)

/-- **The `Way`.** -/
theorem way (hx : Weldable2 x) (hy : Weldable2 y) (hL : ∀ t, Lists x y t (J t) (P t) (Q t)) (i₀ : Σ t, J t)
    (hf : ∀ i : Σ t, J t, i ≠ i₀ → fieldOf x (P i.1 i.2) = fieldOf y (Q i.1 i.2))
    (M : OutsideMatch (fieldOf x (P i₀.1 i₀.2)) (fieldOf y (Q i₀.1 i₀.2)) K K' φ) (hφ : LeftInvOn φ' φ (closedH \ K)) :
    Way x y (glue x y) (glue y x) (fun i : Σ t, J t => P i.1 i.2) (fun i => Q i.1 i.2) (holeAt i₀ K) (holeAt i₀ K')
      (mapAt i₀ φ) (mapAt i₀ φ') i₀ := by
  have hl : ∀ s, ∃ J P Q, Lists x y s J P Q := fun s => ⟨_, _, _, hL s⟩
  have hl' : ∀ s, ∃ J P Q, Lists y x s J P Q := fun s => ⟨_, _, _, (hL s).symm⟩
  have f := fine_piece hx ((hL i₀.1).left _ i₀.2.2)
  have f' := fine_piece hy ((hL i₀.1).right _ i₀.2.2)
  have h0 : (0 : ℂ) ∈ closedH := by show (0 : ℝ) ≤ (0 : ℂ).im; simp
  have hP : ∀ i : Σ t, J t, PieceOf x i.1 (P i.1 i.2) := fun i => (hL i.1).left _ i.2.2
  have hQ : ∀ i : Σ t, J t, PieceOf y i.1 (Q i.1 i.2) := fun i => (hL i.1).right _ i.2.2
  have iP := pieces_inj hx (fun s => (hL s).left) fun s => (hL s).injL
  have iQ := pieces_inj hy (fun s => (hL s).right) fun s => (hL s).injR
  exact
    { piece := fun i => ⟨_, hP i⟩
      piece' := fun i => ⟨_, hQ i⟩
      inj := iP
      inj' := iQ
      cover := fun U hU => by
        obtain ⟨s, p', hp', rfl⟩ := hx.pieces U hU
        obtain ⟨m, hm, e⟩ := (hL s).allL p' hp'
        exact ⟨⟨s, m, hm⟩, e⟩
      small := fun ε hε => P436.pieces_small hx (fun i => ⟨_, hP i⟩) iP hε
      small' := fun ε hε => P436.pieces_small hy (fun i => ⟨_, hQ i⟩) iQ hε
      sub := P436.arcs_sub hx
      sub' := P436.arcs_sub hy
      cont := glue_cont hx hy hl
      maps := glue_maps hx hy hl
      left := fun z hz => glue_inv hx hy hl hz
      inner := fun z hz => glue_half hx hy hl hz
      top := glue_top hx hy hl
      chord := by
        rintro _ ⟨u, hu, rfl⟩
        have := glue_run hx hy hl none hu
        exact this ▸ ⟨_, sh_mem hx hy hl none hu, rfl⟩
      closed := fun i => by
        by_cases h : i = i₀
        · rw [h, holeAt_self]; exact isClosed_closure
        · rw [holeAt_ne h]; exact isClosed_empty
      only := fun i h => holeAt_ne h K
      gsub' := fun i => by
        by_cases h : i = i₀
        · rw [h, holeAt_self]; exact hole_sub K'
        · rw [holeAt_ne h]; exact empty_subset _
      gcont := fun i => by
        by_cases h : i = i₀
        · rw [h, holeAt_self, mapAt_self]; exact cap_cont M f f'
        · rw [mapAt_ne h]; exact continuousOn_id
      gmaps := fun i => by
        by_cases h : i = i₀
        · rw [h, holeAt_self, holeAt_self, mapAt_self]; exact cap_maps M f f'
        · rw [holeAt_ne h, holeAt_ne h, mapAt_ne h]; exact mapsTo_id _
      gleft := fun i => by
        by_cases h : i = i₀
        · rw [h, holeAt_self, mapAt_self, mapAt_self]; exact cap_left M hφ
        · rw [mapAt_ne h, mapAt_ne h]; exact fun _ _ => rfl
      gid := fun i h => mapAt_ne h φ
      ghalf := fun i => by
        by_cases h : i = i₀
        · rw [h, holeAt_self, mapAt_self]; exact cap_half M
        · rw [mapAt_ne h]; exact fun _ hz => hz.1
      bdry := fun i w hw hn hE => by
        have hend := glue_end hx hy hl (hL i.1) i.2.2
        by_cases h : i = i₀
        · subst h
          rw [holeAt_self] at hE
          rw [mapAt_self]
          rcases bdry_cases hw hn with rfl | rfl | ⟨t, r, hr, rfl⟩
          · exact hend.2
          · have h1 : (0 : ℂ) ∉ K := ((off_hole M).1 ⟨hw, hE⟩).2
            rw [atInf_pt, map_zero' M f f' h1]; exact hend.1
          · have h1 : ((t.sign * r : ℝ) : ℂ) ∉ K := ((off_hole M).1 ⟨hw, hE⟩).2
            obtain ⟨r', hr', e1, e2⟩ := M.length t r hr h1
            rw [bank_point hx (hP i) t hr, bank_point hy (hQ i) t hr'] at e2
            show _ = (Q i.1 i.2).F (pt (φ ((t.sign * r : ℝ) : ℂ)))
            rw [e1]
            exact glue_piece hx hy hl (hL i.1) i.2.2 t hr hr' e2
        · rw [mapAt_ne h]
          rcases bdry_cases hw hn with rfl | rfl | ⟨t, r, hr, rfl⟩
          · exact hend.2
          · exact hend.1
          · have e2 := hf i h
            exact glue_piece hx hy hl (hL i.1) i.2.2 t hr hr (congrArg (fun k => bank 2 k t (Ioo 0 r)) e2)
      hole := fun i w' hw' hn => by
        by_cases h : i = i₀
        · subst h
          rw [holeAt_self] at hw' ⊢
          have hend := glue_end hy hx hl' (hL i.1).symm i.2.2
          have hs := symm M f f'
          rcases bdry_cases (hole_sub K' hw') hn with rfl | rfl | ⟨t, r', hr', rfl⟩
          · exact ⟨pole, (pole_iff M f f').2 hw', Lib.N1_1.pole_mem_closure_half, S12E2.pole_not_half, hend.2⟩
          · refine ⟨pt 0, (mem_hole M.closed.1).2 ⟨?_, h0⟩, pt_closed.2 h0, hn, hend.1⟩
            by_contra h1
            have h2 := M.bij.mapsTo ⟨h0, h1⟩
            rw [map_zero' M f f' h1] at h2
            exact h2.2 ((mem_hole M.closed.2).1 hw').1
          · obtain ⟨r, hr, e⟩ := same_length hy hx hl' (hL i.1).symm i.2.2 t hr'
            have e' := e
            rw [← bank_point hx (hP i) t hr, ← bank_point hy (hQ i) t hr'] at e'
            refine ⟨realPt (t.sign * r), (mem_hole M.closed.1).2 ⟨(corr_real M f f' hr hr' e'.symm).1.2 ((mem_hole M.closed.2).1 hw').1, sgn_im _ _⟩,
              Lib.N9_8.realPt_mem_closure_half _, S12E2.real_not_half _, ?_⟩
            exact glue_piece hy hx hl' (hL i.1).symm i.2.2 t hr' hr e
        · rw [holeAt_ne h] at hw'; exact absurd hw' (notMem_empty _) }

end

end CriticalFK.P439
