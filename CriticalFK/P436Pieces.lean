import CriticalFK.S41DefsWeld
import MoT.S12E1
import MoT.S12E2

/-! P436, part 1: `MoT.S12E1` parts A, B, E for the configurations `S41.Weldable2` (lengths `S41.bank 2` in place of `bankLen`).
Only the lemmas which take a configuration as a hypothesis are repeated; the others are used from MoT. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Anc MoT.S13C0 MoT.S12E1
open IGBlueprint.Lib.N5_3Fin (shore contacts contact_order height_inj shore_cases)
open IGBlueprint.Lib.N3_2 (heightOf)
open CriticalFK.S41 (Weldable2 bank PairRem)
open scoped ENNReal Classical

namespace CriticalFK.P436

variable {x y : Weld} {s : Side} {p p' q : Piece}

theorem good (hx : Weldable2 x) : Lib.N5_3Fin.Good x.c := ⟨hx.simple, hx.chord⟩

/-- **Contacts have the same order on the chord and on the ray.** -/
theorem contact_lt (hx : Weldable2 x) {t t' v v' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) (hv' : v' ∈ Icc (0 : ℝ) 1) (e : x.c.run t = (rayCurve s).run v)
    (e' : x.c.run t' = (rayCurve s).run v') : t < t' ↔ v < v' := by
  have h1 : t ∈ contacts s x.c := ⟨ht, by show _ ∈ shore s; rw [e]; exact ray_mem_shore s hv⟩
  have h2 : t' ∈ contacts s x.c := ⟨ht', by show _ ∈ shore s; rw [e']; exact ray_mem_shore s hv'⟩
  rw [← (contact_order (good hx)).lt_iff_lt h1 h2, ← (ray_height s).lt_iff_lt hv hv']
  simp only [Function.comp_apply, e, e']

/-- Every component is a pocket of the library. -/
theorem exists_pocket (hx : Weldable2 x) {U : Region} (hU : IsComp (half \ x.c.trace) U) :
    ∃ q : Pocket, q.ofChord x.c ∧ onSphere q.dom = U := by
  obtain ⟨z, hz, rfl⟩ := hU
  rw [half_sdiff] at hz ⊢
  obtain ⟨w, hw, rfl⟩ := hz
  have hc := good hx
  obtain ⟨q, hq, e⟩ := Lib.N4_5H.all_pocket hc.1 hc.2.1 hc.2.2.1 hc.2.2.2
    (Lib.N6_6Rec.rec_of_simple hc.1 hc.2.1 hc.2.2.1 hc.2.2.2) ⟨w, hw, rfl⟩
  exact ⟨q, hq, by rw [← pt_comp hw, e]; rfl⟩

theorem ray_part_pos (hx : Weldable2 x) (s : Side) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    0 < x.ray (realPt ⁻¹' ((rayCurve s).run '' Ioo u v)) := by
  obtain ⟨h1, h2, h3⟩ := ray_part s hu huv hv
  refine hx.ray_diffuse.2 _ (fun a ha h0 => ?_) h1 h2
  have h4 : 0 < s.sign * a := h3 ha
  rw [mem_singleton_iff.1 h0, mul_zero] at h4; exact lt_irrefl _ h4

/-- **A piece on the side `s` is a pocket on that side, with the same times on the chord.** -/
theorem piece_pocket (hx : Weldable2 x) (hp : PieceOf x s p) : ∃ q : Pocket, q.ofChord x.c ∧ q.side = s ∧
    onSphere q.dom = p.U ∧ q.first = p.a s.opp ∧ q.last = p.b s.opp := by
  have hc := good hx
  have h0 := hp.1
  rw [half_walls] at h0
  obtain ⟨q, hq, hU⟩ := exists_pocket hx h0
  have hside : q.side = s := by
    by_contra hne
    obtain ⟨l0, l1, l2, -, -, li, lf⟩ := (piece_out hp).2
    refine (ray_part_pos hx s l0 l1 l2).ne' (measure_mono_null ?_ hx.contact_ray)
    rintro a ⟨u, hu, e⟩
    show realPt a ∈ x.c.trace
    obtain ⟨r, hr, rfl⟩ : u ∈ p.u s '' Ioi 0 := li ▸ hu
    have h1 : realPt a ∈ closure (onSphere q.dom) := by
      rw [hU, ← e, ← lf r hr]
      exact closure_chart (piece_out hp).1 (Lib.N9_8.realPt_mem_closure_half _)
    have ha : a ∈ s.ray := (ray_part s l0 l1 l2).2.2 ⟨_, hu, e⟩
    rcases Lib.N6_6Region.closed_cases hq h1 with h | h | ⟨t, -, h⟩
    · exact absurd (Lib.N6_6Region.dom_in hq h).1 (S12G.shore_not_half (s := s) (subset_closure ⟨a, ha, rfl⟩))
    · obtain ⟨b, hb, e'⟩ := hq.2.2.2.2.2.1 h
      exact absurd (Lib.N14_1.side_eq_of_ray (Lib.N4_5D.realPt_inj e' ▸ hb) ha) hne
    · exact h ▸ Lib.N9_8.run_mem_trace x.c t
  have key : ∀ t ∈ Icc (0 : ℝ) 1, x.c.run t ∈ closure p.U → x.c.run t ∈ shore s → t = q.first ∨ t = q.last := by
    intro t ht h1 h2
    have h3 := (Lib.N6_6Region.run_mem hq hc.1 ht).1 (hU ▸ h1)
    by_contra! hn
    exact disjoint_left.1 (Lib.N5_3Fin.gap_left hc hq hside)
      ⟨lt_of_le_of_ne h3.1 hn.1.symm, lt_of_le_of_ne h3.2 hn.2⟩ ⟨ht, h2⟩
  obtain ⟨i0, i1, i2⟩ := mem_times (t := s.opp) hp
  obtain ⟨o0, o1, o2⟩ := mem_times (t := s) hp
  obtain ⟨m1, m2⟩ := piece_marks hp
  have ha := key (p.a s.opp) ⟨i0, i1.le.trans i2⟩
    ((piece_in hp).1.2.1 ▸ closure_chart (piece_in hp).1 Lib.N17_2Chart.pt_zero_mem)
    (m1 ▸ ray_mem_shore s ⟨o0, o1.le.trans o2⟩)
  have hb := key (p.b s.opp) ⟨i0.trans i1.le, i2⟩
    ((piece_in hp).1.2.2 ▸ closure_chart (piece_in hp).1 Lib.N17_2Chart.pole_mem)
    (m2 ▸ ray_mem_shore s ⟨o0.trans o1.le, o2⟩)
  have hfl := hq.2.1
  refine ⟨q, hq, hside, hU, ?_⟩
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact absurd (ha.trans hb.symm) i1.ne
  · exact ⟨ha.symm, hb.symm⟩
  · rw [ha, hb] at i1; exact absurd i1 hfl.not_gt
  · exact absurd (ha.trans hb.symm) i1.ne

/-- The piece in a pocket. -/
theorem pocket_piece (hx : Weldable2 x) {q : Pocket} (hq : q.ofChord x.c) : ∃ p : Piece, PieceOf x q.side p ∧
    onSphere q.dom = p.U ∧ q.first = p.a q.side.opp ∧ q.last = p.b q.side.opp := by
  obtain ⟨s, p, hp, hU⟩ := hx.pieces _ (pocket_comp hq)
  obtain ⟨q', hq', hs, hU', h1, h2⟩ := piece_pocket hx hp
  obtain ⟨e1, e2, e3⟩ := S12G.same_pocket (good hx) hq hq' (dom_eq (hU.symm.trans hU'.symm))
  obtain rfl : s = q.side := hs.symm.trans e1.symm
  exact ⟨p, hp, hU.symm, e2.trans h1, e3.trans h2⟩

/-- Every component is on one side only. -/
theorem side_unique (hx : Weldable2 x) {s' : Side} (hp : PieceOf x s p) (hp' : PieceOf x s' p')
    (h : p.U = p'.U) : s = s' := by
  obtain ⟨q, hq, hs, hU, -⟩ := piece_pocket hx hp
  obtain ⟨q', hq', hs', hU', -⟩ := piece_pocket hx hp'
  rw [← hs, ← hs']
  exact (S12G.same_pocket (good hx) hq hq' (dom_eq (hU.trans (h.trans hU'.symm)))).1

/-- Inside the chord interval of a piece there is no contact with its ray. -/
theorem chord_gap (hx : Weldable2 x) (hp : PieceOf x s p) {t : ℝ} (ht : t ∈ Ioo (p.a s.opp) (p.b s.opp)) :
    x.c.run t ∉ shore s := by
  obtain ⟨q, hq, hs, -, h1, h2⟩ := piece_pocket hx hp
  obtain ⟨i0, -, i2⟩ := mem_times (t := s.opp) hp
  exact fun h => disjoint_left.1 (Lib.N5_3Fin.gap_left (good hx) hq hs) (h1 ▸ h2 ▸ ht)
    ⟨⟨i0.trans ht.1.le, ht.2.le.trans i2⟩, h⟩

/-- Every time at which the chord is not on the ray is in the interval of a piece. -/
theorem chord_cover (hx : Weldable2 x) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : x.c.run t ∉ shore s) :
    ∃ p, PieceOf x s p ∧ t ∈ Ioo (p.a s.opp) (p.b s.opp) := by
  obtain ⟨q, hq, rfl, hu⟩ := Lib.N5_3Fin.interval_exists (good hx) ht (fun h' => h h'.2)
  obtain ⟨p, hp, -, h1, h2⟩ := pocket_piece hx hq
  exact ⟨p, hp, h1 ▸ h2 ▸ hu⟩

/-- Every time at which the ray is not on the chord is in the interval of a piece. -/
theorem ray_cover (hx : Weldable2 x) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (h : (rayCurve s).run v ∉ x.c.trace) :
    ∃ p, PieceOf x s p ∧ v ∈ Ioo (p.a s) (p.b s) := by
  have hc := good hx
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact h (by rw [ray_zero, ← show x.c.run 0 = pt 0 from hc.2.1]; exact Lib.N9_8.run_mem_trace x.c 0)
  have hv1 : v ≠ 1 := by
    rintro rfl
    exact h (by rw [ray_one, ← show x.c.run 1 = pole from hc.2.2.1]; exact Lib.N9_8.run_mem_trace x.c 1)
  obtain ⟨a, ha, e⟩ : (rayCurve s).run v ∈ s.physicalRay :=
    ray_open s ▸ mem_image_of_mem _ ⟨lt_of_le_of_ne hv.1 hv0.symm, lt_of_le_of_ne hv.2 hv1⟩
  have hG : Lib.N4_5I.Good x.c := ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2,
    Lib.N6_6Rec.rec_of_simple hc.1 hc.2.1 hc.2.2.1 hc.2.2.2⟩
  obtain ⟨q, hq, rfl, hb⟩ := S12G.exists_base hG ha (e ▸ h)
  obtain ⟨p, hp, -, h1, h2⟩ := pocket_piece hx hq
  refine ⟨p, hp, ?_⟩
  have h3 := mem_image_of_mem heightOf hb
  rw [Lib.N5_3Fin.height_base hc hq rfl, h1, h2, (piece_marks hp).1, (piece_marks hp).2, e] at h3
  obtain ⟨o0, o1, o2⟩ := mem_times (t := q.side) hp
  exact ⟨((ray_height _).lt_iff_lt ⟨o0, o1.le.trans o2⟩ hv).1 h3.1,
    ((ray_height _).lt_iff_lt hv ⟨o0.trans o1.le, o2⟩).1 h3.2⟩

/-- Pieces on one side with overlapping chord intervals have one domain. -/
theorem piece_overlap (hx : Weldable2 x) (hp : PieceOf x s p) (hp' : PieceOf x s p') {t : ℝ}
    (ht : t ∈ Ioo (p.a s.opp) (p.b s.opp)) (ht' : t ∈ Ioo (p'.a s.opp) (p'.b s.opp)) : p.U = p'.U := by
  obtain ⟨q, hq, hs, hU, h1, h2⟩ := piece_pocket hx hp
  obtain ⟨q', hq', hs', hU', h1', h2'⟩ := piece_pocket hx hp'
  rw [← hU, ← hU', Lib.N5_3Fin.dom_of_overlap (good hx) hq hs hq' hs' (h1 ▸ h2 ▸ ht) (h1' ▸ h2' ▸ ht')]

/-- The same for a configuration of 12.2: clause 1 of `anc_12_2`, and every component is in one of the two lists. -/
theorem weld_chain {x : Weld} (hx : Weldable2 x) :
    (∃ d, IsCut 2 x.raw d) ∧
      (∀ d, IsCut 2 x.raw d → x.sides 2 = (plainBeads 2 (d .left).out, plainBeads 2 (d .right).out)) ∧
      ∀ d, IsCut 2 x.raw d → ∀ U, IsComp (half \ x.c.trace) U →
        ∃ s m, ((d s).out m).isSome ∧ ((d s).piece m).U = U := by
  have h := fun s : Side => sector_chain (γ := 2) (r := x.raw) (labelled_single _) (sideOf s) fun i l h c e => by
    obtain ⟨-, e'⟩ := single_eq e
    obtain ⟨-, rfl⟩ := Prod.mk.inj e'
    exact goodWalls_chord (c := fun _ => x.c) hx.simple (fun s => hx.order s) _
  choose h1 h2 using h
  choose d hd using h1
  refine ⟨⟨d, hd⟩, fun d hd => Prod.ext (h2 .left _ (hd .left)) (h2 .right _ (hd .right)), fun d hd U hU => ?_⟩
  obtain ⟨s, p, hp, rfl⟩ := hx.pieces U hU
  obtain ⟨m, hm, -, e⟩ := (hd s).2.2.1 0 0 x.h (fun _ => x.c) rfl p hp
  exact ⟨s, m, hm, e⟩

/-- The order of the pieces on the ray and on the chord is the same. -/
theorem piece_order (hx : Weldable2 x) (hp : PieceOf x s p) (hq : PieceOf x s q) (t : Side) :
    p.a t < q.a t ↔ p.a s.opp < q.a s.opp := by
  have hm : ∀ {p : Piece} {t : Side}, PieceOf x s p → p.a t ∈ Icc (0 : ℝ) 1 := fun h =>
    ⟨(mem_times h).1, (mem_times h).2.1.le.trans (mem_times h).2.2⟩
  have h := contact_lt hx (hm hp) (hm hq) (hm hp) (hm hq) (piece_marks hp).1 (piece_marks hq).1
  rcases eq_or_ne t s with rfl | hne
  · exact h.symm
  · have : t = s.opp := by cases s <;> cases t <;> simp_all [Side.opp]
    rw [this]

/-- **The same chains: lists of the pieces with the same fields and the same order.** -/
theorem match_lists (hx : Weldable2 x) (hy : Weldable2 y) (h : x.sides 2 = y.sides 2) (s : Side) :
    ∃ (J : Set ℕ) (p q : ℕ → Piece),
      (∀ m ∈ J, PieceOf x s (p m) ∧ PieceOf y s (q m) ∧
        chg 2 hWin (localCoord (p m).F) x.h = chg 2 hWin (localCoord (q m).F) y.h) ∧
      (∀ p', PieceOf x s p' → ∃ m ∈ J, (p m).U = p'.U) ∧ (∀ q', PieceOf y s q' → ∃ m ∈ J, (q m).U = q'.U) ∧
      InjOn (fun m => (p m).U) J ∧ InjOn (fun m => (q m).U) J ∧
      ∀ m ∈ J, ∀ m' ∈ J, (p m).a s.opp < (p m').a s.opp ↔ (q m).a s.opp < (q m').a s.opp := by
  -- what a list of one side says
  have info : ∀ {x : Weld}, Weldable2 x → ∀ {d : CutData},
      d.Of 2 half (walls (sideOf s)) x.raw →
      (∀ m l g, d.out m = some (l, g) → d.idx m = 0 ∧ PieceOf x s (d.piece m) ∧
        g = chg 2 hWin (localCoord (d.piece m).F) x.h) ∧
      (∀ p', PieceOf x s p' → ∃ m, (d.out m).isSome ∧ (d.piece m).U = p'.U) := by
    intro x hx d hd
    refine ⟨fun m l g hm => ?_, fun p' hp' => ?_⟩
    · obtain ⟨l', h', c, h1, h2, h3⟩ := hd.1 _ _ _ hm
      obtain ⟨i0, e⟩ := single_eq h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨i0, h2, h3⟩
    · obtain ⟨m, hm, -, e⟩ := hd.2.2.1 0 0 x.h (fun _ => x.c) rfl p' hp'
      exact ⟨m, hm, e⟩
  obtain ⟨⟨d, hd⟩, hd1, -⟩ := weld_chain hx
  obtain ⟨⟨d', hd'⟩, hd1', -⟩ := weld_chain hy
  have hch : plainBeads 2 (d s).out = plainBeads 2 (d' s).out := by
    have := (hd1 d hd).symm.trans (h.trans (hd1' d' hd'))
    cases s
    exacts [congrArg Prod.fst this, congrArg Prod.snd this]
  obtain ⟨i1, i2⟩ := info hx (hd s)
  obtain ⟨i1', i2'⟩ := info hy (hd' s)
  have hs : ∀ (r : RawChain HField) (m : ℕ), (r.map (Bead.of 2) m).isSome ↔ (r m).isSome := fun r m => by
    simp [RawChain.map]
  have hv : ∀ (r : RawChain HField) (m : ℕ) (hm : (r.map (Bead.of 2) m).isSome), ∃ l g, r m = some (l, g) ∧
      (r.map (Bead.of 2) m).get hm = (l, Bead.of 2 g) ∧ lab r m = l := fun r m hm => by
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 ((hs r m).1 hm)
    exact ⟨l, g, hg, by simp [RawChain.map, hg], by simp [lab, hg]⟩
  obtain ⟨e, he1, he2⟩ := Quotient.exact hch
  -- the dilation between the charts of two corresponding pieces
  have hdil : ∀ m : {m // ((d s).out.map (Bead.of 2) m).isSome}, ∃ a : ℝ, 0 < a ∧ PieceOf x s ((d s).piece m) ∧
      PieceOf y s ((d' s).piece (e m)) ∧ chg 2 hWin (localCoord ((d' s).piece (e m)).F) y.h =
        chg 2 hWin (mulChart a) (chg 2 hWin (localCoord ((d s).piece m).F) x.h) := by
    intro m
    obtain ⟨l, g, hg, h1, -⟩ := hv _ m.1 m.2
    obtain ⟨l', g', hg', h1', -⟩ := hv _ (e m).1 (e m).2
    have h2 := he1 m
    rw [h1, h1'] at h2
    obtain ⟨a, ha, h3⟩ := (DBead.mk_eq_iff 2 _ _).1 h2
    obtain ⟨-, h4, rfl⟩ := i1 _ _ _ hg
    obtain ⟨-, h4', rfl⟩ := i1' _ _ _ hg'
    exact ⟨a, ha, h4, h4', congrArg Prod.fst h3⟩
  choose a ha hp hq hf using hdil
  have ord : ∀ {x : Weld}, Weldable2 x → ∀ {d : CutData},
      d.Of 2 half (walls (sideOf s)) x.raw → ∀ m m', (d.out m).isSome → (d.out m').isSome →
      (lab d.out m < lab d.out m' ↔ (d.piece m).a s.opp < (d.piece m').a s.opp) := by
    intro x hx d hd m m' hm hm'
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨⟨l', g'⟩, hg'⟩ := Option.isSome_iff_exists.1 hm'
    obtain ⟨z, h1, -⟩ := (info hx hd).1 _ _ _ hg
    obtain ⟨z', h1', -⟩ := (info hx hd).1 _ _ _ hg'
    rw [hd.2.2.2 m m' hm hm', z, z', ← piece_order hx h1 h1' .left]
    simp
  let J : Set ℕ := {m | ((d s).out.map (Bead.of 2) m).isSome}
  let P : ℕ → Piece := fun m => if hm : m ∈ J then dil (a ⟨m, hm⟩) ((d s).piece m) else default
  let Q : ℕ → Piece := fun m => if hm : m ∈ J then (d' s).piece (e ⟨m, hm⟩) else default
  have hP : ∀ m (hm : m ∈ J), P m = dil (a ⟨m, hm⟩) ((d s).piece m) := fun m hm => dite_eq_left hm
  have hQ : ∀ m (hm : m ∈ J), Q m = (d' s).piece (e ⟨m, hm⟩) := fun m hm => dite_eq_left hm
  refine ⟨J, P, Q, fun m hm => ?_, fun p' hp' => ?_, fun q' hq' => ?_, fun m hm m' hm' hU => ?_,
    fun m hm m' hm' hU => ?_, fun m hm m' hm' => ?_⟩
  · rw [hP m hm, hQ m hm]
    exact ⟨piece_dil (ha _) (hp ⟨m, hm⟩), hq _, (field_dil (ha _) (hp ⟨m, hm⟩) x.h).trans (hf ⟨m, hm⟩).symm⟩
  · obtain ⟨m, hm, hU⟩ := i2 p' hp'
    have hm' : m ∈ J := (hs _ m).2 hm
    exact ⟨m, hm', by rw [hP m hm']; exact hU⟩
  · obtain ⟨n, hn, hU⟩ := i2' q' hq'
    have hn' := (hs _ n).2 hn
    refine ⟨(e.symm ⟨n, hn'⟩).1, (e.symm ⟨n, hn'⟩).2, ?_⟩
    rw [hQ _ (e.symm ⟨n, hn'⟩).2]
    simpa using hU
  · have hU' : ((d s).piece m).U = ((d s).piece m').U := by
      have h1 : (P m).U = (P m').U := hU
      rw [hP m hm, hP m' hm'] at h1; exact h1
    have hz : ∀ m ∈ J, (d s).idx m = 0 := fun m hm => by
      obtain ⟨l, g, hg, -⟩ := hv _ m hm
      exact (i1 _ _ _ hg).1
    exact (hd s).2.1 m m' ((hs _ m).1 hm) ((hs _ m').1 hm') ((hz m hm).trans (hz m' hm').symm) hU'
  · have hU' : ((d' s).piece (e ⟨m, hm⟩)).U = ((d' s).piece (e ⟨m', hm'⟩)).U := by
      have h1 : (Q m).U = (Q m').U := hU
      rw [hQ m hm, hQ m' hm'] at h1; exact h1
    have hz : ∀ n, (((d' s).out.map (Bead.of 2)) n).isSome → (d' s).idx n = 0 := fun n hn => by
      obtain ⟨l, g, hg, -⟩ := hv _ n hn
      exact (i1' _ _ _ hg).1
    have h2 := (hd' s).2.1 _ _ ((hs _ _).1 (e ⟨m, hm⟩).2) ((hs _ _).1 (e ⟨m', hm'⟩).2)
      ((hz _ (e ⟨m, hm⟩).2).trans (hz _ (e ⟨m', hm'⟩).2).symm) hU'
    exact congrArg Subtype.val (e.injective (Subtype.ext h2))
  · rw [hP m hm, hP m' hm', hQ m hm, hQ m' hm']
    show ((d s).piece m).a s.opp < ((d s).piece m').a s.opp ↔ _
    rw [← ord hx (hd s) m m' ((hs _ m).1 hm) ((hs _ m').1 hm'),
      ← ord hy (hd' s) _ _ ((hs _ _).1 (e ⟨m, hm⟩).2) ((hs _ _).1 (e ⟨m', hm'⟩).2)]
    have h2 := he2 ⟨m, hm⟩ ⟨m', hm'⟩
    obtain ⟨l1, g1, -, k1, j1⟩ := hv _ m hm
    obtain ⟨l2, g2, -, k2, j2⟩ := hv _ m' hm'
    obtain ⟨l3, g3, -, k3, j3⟩ := hv _ _ (e ⟨m, hm⟩).2
    obtain ⟨l4, g4, -, k4, j4⟩ := hv _ _ (e ⟨m', hm'⟩).2
    rw [k1, k2, k3, k4] at h2
    rw [j1, j2, j3, j4]; exact h2

end CriticalFK.P436
