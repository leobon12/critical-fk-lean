import CriticalFK.P1486Red
import CriticalFK.P1486Pinch

/-! P1486: the case of a blue rim. A minimal separating set of primal edges and spokes of the cap is a circuit of
primal edges, a path between two rim vertices, or a pinch of the rim. -/
noncomputable section
open Set Function Topology MoT.Top.Moore
open scoped Classical
namespace CriticalFK.P1486
open ST1 S03 I01 P1285 P1287 P1742
open P490 hiding mp

variable {p : ℕ} {D : S03.Disk p} {J : JoinedDisk p D}

theorem path_snoc {X α : Type*} [TopologicalSpace X] {W : Web X α} {S : α → Prop} {a : α} {v : X} :
    ∀ (l : List α) (u : X), W.Path S u (l ++ [a]) v → W.Path S u l (W.org a) ∧ W.org (W.flip a) = v
  | [], u, h => by
    rcases h.inv with ⟨h, -⟩ | ⟨d, l', h1, rfl, -, h3, -⟩
    · simp at h
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h1
      rcases h3.inv with ⟨-, h⟩ | ⟨_, _, h, -⟩
      · exact ⟨.nil _, h⟩
      · simp at h
  | b :: l, u, h => by
    rcases h.inv with ⟨h, -⟩ | ⟨d, l', h1, rfl, h2, h3, -, h5⟩
    · simp at h
    · obtain ⟨rfl, rfl⟩ := List.cons.inj h1
      obtain ⟨i1, i2⟩ := path_snoc l _ h3
      have h5 : W.org b ∉ List.map W.org (l ++ [a]) := h5
      rw [List.map_append, List.mem_append, not_or] at h5
      exact ⟨.cons _ _ _ h2 i1 (fun e => h5.2 (by simp [e])) h5.1, i2⟩

/-- A path of edges and spokes to the cap point has one spoke, at its end. -/
theorem split_path {S : Wire (ST4.size J.index) → Prop} : ∀ (l : List (Wire (ST4.size J.index))) (u),
    (web (mp J)).Path S u l (cap J) → u ≠ cap J → (∀ a ∈ l, (∃ b, a = .inl b ∧ V (mp J) (edgeFlip _ b) ≠ cap J) ∨
      ∃ d b, a = .inr (d, b) ∧ Z (mp J) d = cap J) → ∃ (ds : List (Dart (ST4.size J.index))) (d : Dart (ST4.size J.index)),
        l = ds.map .inl ++ [.inr (d, false)]
  | [], u, h, hu, _ => by
    rcases h.inv with ⟨-, h⟩ | ⟨_, _, h, -⟩
    · exact (hu h).elim
    · simp at h
  | a :: l, u, h, hu, ha => by
    rcases h.inv with ⟨h, -⟩ | ⟨d, l', h1, h0, h2, h3, -, h5⟩
    · simp at h
    obtain ⟨rfl, rfl⟩ := List.cons.inj h1
    rcases ha a (by simp) with ⟨b, rfl, hb⟩ | ⟨d, _ | _, rfl, hd⟩
    · obtain ⟨ds, d, rfl⟩ := split_path l _ h3 hb fun a h => ha a (List.mem_cons_of_mem _ h)
      exact ⟨b :: ds, d, rfl⟩
    · rcases h3.inv with ⟨rfl, -⟩ | ⟨_, _, -, -, -, -, h, -⟩
      · exact ⟨[], d, rfl⟩
      · exact (h hd).elim
    · exact (hu (h0.symm.trans hd)).elim

theorem path_ends {S : Wire (ST4.size J.index) → Prop} {d d' : Dart (ST4.size J.index)}
    {ds : List (Dart (ST4.size J.index))} (hds : ds ≠ []) (hP1 : PathD J.sample S (V (mp J) d) ds (V (mp J) d')) :
    V (mp J) d ∈ (⋃ e ∈ ds, edge (mp J) e) ∧ V (mp J) d' ∈ ⋃ e ∈ ds, edge (mp J) e := by
  have hV1 : V (mp J) d ∈ ⋃ e ∈ ds, edge (mp J) e := by
    cases ds with
    | nil => exact (hds rfl).elim
    | cons e ds => exact mem_iUnion₂.2 ⟨e, by simp, (PathD.inv hP1).1 ▸ (web (mp J)).org_mem (.inl e)⟩
  have hV2 : V (mp J) d' ∈ ⋃ e ∈ ds, edge (mp J) e := by
    rcases (Web.Path.connected hP1).2 with e | e
    · rw [e]; exact hV1
    · obtain ⟨a, ha, hz⟩ := (web (mp J)).mem_un.1 e
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      exact mem_iUnion₂.2 ⟨e, he, hz⟩
  exact ⟨hV1, hV2⟩

theorem path_union (ds : List (Dart (ST4.size J.index))) (d' : Dart (ST4.size J.index)) (z : FlagSphere (mp J).1.val) :
    z ∈ (web (mp J)).un (ds.map .inl ++ [.inr (d', false)]) ↔ z ∈ (⋃ e ∈ ds, edge (mp J) e) ∨ z ∈ link (mp J) d' := by
  rw [Web.mem_un]
  constructor
  · rintro ⟨a, ha, hz⟩
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
      exact .inl (mem_iUnion₂.2 ⟨e, he, hz⟩)
    · rw [List.mem_singleton.1 ha] at hz; exact .inr hz
  · rintro (hz | hz)
    · obtain ⟨e, he, hz⟩ := mem_iUnion₂.1 hz
      exact ⟨.inl e, List.mem_append_left _ (List.mem_map_of_mem he), hz⟩
    · exact ⟨.inr (d', false), by simp, hz⟩

section BlueFacts
variable (h : Coloured.ExactAt false J)
include h

theorem blue_ring (d : Dart (ST4.size J.index)) : RingFlag J (d, false) ↔ Z (mp J) d = cap J := ring_iff h _

theorem ring_link {t} (ht : RingFlag J t) : RingFlag J (linkDart (mp J) t, false) := by
  obtain ⟨d, _ | _⟩ := t
  · exact ht
  · have := (ring_across h (i := 1) (by decide)).2 ht
    simpa [across, linkDart] using this

omit h in
theorem link_eq (t : Flag (ST4.size J.index)) {q : Triangle} (hq : barycentric q 1 = 0) :
    pt (mp J) (linkDart (mp J) t, false) q = pt (mp J) t q := by
  obtain ⟨d, _ | _⟩ := t
  · rfl
  · have := glue_eq (mp J) (d, true) 1 hq
    simpa [across, linkDart] using this

theorem link_cell {d} (hd : RingFlag J (d, false)) : link (mp J) d ∩ K false J ⊆ {V (mp J) d} := by
  rintro _ ⟨⟨q, hq, rfl⟩, hz⟩
  have h0 : barycentric q 2 = 0 := by
    by_contra h0; exact cell_ne_cap h hz h0 hd
  obtain rfl := eq_c0 hq h0
  rfl

/-- The two flags of the ring at one rim edge, and this edge. -/
theorem rim {d} (hd : RingFlag J (d, false)) : ∃ a, V (mp J) d ∈ tutteSideTrace (mp J) ((Coloured.interiorAt false J).dart a) ∧
    range (pt (mp J) (d, false)) ∩ K false J ⊆ tutteSideTrace (mp J) ((Coloured.interiorAt false J).dart a) ∧
    range (pt (mp J) (edgeFlip _ d, true)) ∩ K false J ⊆ tutteSideTrace (mp J) ((Coloured.interiorAt false J).dart a) ∧
    edge (mp J) d ⊆ tutteSideTrace (mp J) ((Coloured.interiorAt false J).dart a) := by
  obtain ⟨a, ha⟩ := ring_base h hd
  have e : seam (mp J) (d, false) = (edgeFlip _ d, true) := by
    rw [ring_seam_eq h hd (i := 0) (by decide) (by decide)]; simp [across]
  have hd' : RingFlag J (edgeFlip _ d, true) := e ▸ (ring_seam_iff h _).2 hd
  rw [e] at ha
  refine ⟨a, (ha _ (by change barycentric (triangleCorner 0) 2 = 0; simp [b2, c0_val])).1, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨q, rfl⟩, hz⟩
    refine (ha q ?_).1
    by_contra h0; exact cell_ne_cap h hz h0 hd
  · rintro _ ⟨⟨q, rfl⟩, hz⟩
    refine (ha q ?_).2
    by_contra h0; exact cell_ne_cap h hz h0 hd'
  · rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact (ha q hq).1
    · have := (ha q hq).2
      rwa [half_true (mp J) _ hq] at this

end BlueFacts

namespace Cut
variable {N F G U : Set (FlagSphere (mp J).1.val)} {w : Finset (Dart (ST4.size J.index))}

/-- The primal edges and the spokes over the separating set. -/
def blueSet (J : JoinedDisk p D) (U : Set (FlagSphere (mp J).1.val)) (w : Finset (Dart (ST4.size J.index))) :
    Finset (Wire (ST4.size J.index)) :=
  w.image .inl ∪ (Finset.univ.filter fun d => RingFlag J (d, false) ∧ V (mp J) d ∈ ZZ false J U w).image
    fun d => .inr (d, false)

theorem mem_blueSet {a} : a ∈ blueSet J U w ↔ (∃ d ∈ w, a = .inl d) ∨
    ∃ d, RingFlag J (d, false) ∧ V (mp J) d ∈ ZZ false J U w ∧ a = .inr (d, false) := by
  unfold blueSet
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨d, h1, rfl⟩ | ⟨d, h1, rfl⟩)
    · exact .inl ⟨d, h1, rfl⟩
    · exact .inr ⟨d, h1.1, h1.2, rfl⟩
  · rintro (⟨d, h1, rfl⟩ | ⟨d, h1, h2, rfl⟩)
    · exact .inl ⟨d, h1, rfl⟩
    · exact .inr ⟨d, ⟨h1, h2⟩, rfl⟩

theorem blue_web (c : Cut false J N F G U w) {x y} (hx : x ∈ N) (hy : y ∈ F) :
    ¬ Off ((web (mp J)).uf (blueSet J U w)) x y := by
  intro hoff
  have h := c.ex
  have hUv : ∀ m ∈ U, ∃ u, m = pt (mp J) u (triangleCorner 0) := by
    intro m hm
    obtain ⟨-, i, -, a, hb, rfl⟩ := c.hV hm
    obtain ⟨q, hq, hq'⟩ := (geo h).colour i a hb
    simp only [Bool.cond_false]
    refine ⟨seam (mp J) (triangleFlag (mp J) q), ?_⟩
    rw [hq]
    have hq' : (triangleFlag (mp J) q).2 = false := by simpa [Coloured.interiorAt] using hq'
    change pt (mp J) _ (triangleCorner (if (triangleFlag (mp J) q).2 then 2 else 0)) = _
    rw [hq']; rfl
  have hZx : ∀ z ∈ N ∪ F, z ∉ {cap J} ∪ U := by
    rintro z hz (rfl | hz')
    · exact cap_not h (hz.elim (fun e => c.hNK e) fun e => c.hFK e)
    · exact hz.elim (c.star_not (sub_star (.inr hz'))).1 (c.star_not (sub_star (.inr hz'))).2
  have h1 := off_finite (sphereLike (mp J)) (Web.uf_closed _) ((finite_singleton (cap J)).union c.U_finite)
    (hZx x (.inl hx)) (hZx y (.inr hy)) hoff
  refine c.cone hx hy ?_ (.inr (.inl rfl)) ?_ h1
  · rintro z (⟨hz, -⟩ | hz)
    · obtain ⟨d, hd, hz⟩ := mem_iUnion₂.1 hz
      exact .inl (Web.mem_uf.2 ⟨.inl d, mem_blueSet.2 (.inl ⟨d, hd, rfl⟩), hz⟩)
    · exact .inr (.inr hz)
  · intro t q ht hq hz hthird
    have g2 : barycentric (pr false q) 2 = 0 := pr_ap hq
    have g1 := pr_zero hq (i := 1) (by decide)
    by_cases hb : barycentric (pr false q) 1 = 0
    · have hb' := g1.1 hb
      have e := eq_c0 hb g2
      rw [e] at hz
      refine .inl (Web.mem_uf.2 ⟨.inr (linkDart (mp J) t, false), mem_blueSet.2 (.inr ⟨_, ring_link h ht, ?_, rfl⟩),
        ⟨q, hb', link_eq t hb'⟩⟩)
      rw [← link_eq t (by simp [b1, c0_val])] at hz; exact hz
    · rcases hz with ⟨hz, hzK⟩ | hz
      · obtain ⟨d, hd, hz⟩ := mem_iUnion₂.1 hz
        have e2 := (edge_point (mp J) hz).2.resolve_right fun e => hb (by rw [e.1]; simp [b1, c0_val])
        rcases hthird with h3 | h3 | h3
        · exact (hb (g1.2 h3)).elim
        · rw [pr_id h3] at hz
          exact .inl (Web.mem_uf.2 ⟨.inl d, mem_blueSet.2 (.inl ⟨d, hd, rfl⟩), hz⟩)
        · refine (h3 fun r hr => ?_).elim
          have key : ∀ u : Flag (ST4.size J.index), u.1.1 = d.1 → pt (mp J) u r ∈ ZZ false J U w := fun u hu =>
            .inl ⟨mem_iUnion₂.2 ⟨d, hd, edge_mem hu hr⟩, c.hw d hd (edge_mem hu hr)⟩
          exact ⟨key t e2, key _ (by rw [P70.seam_edge]; exact e2)⟩
      · obtain ⟨u, hu⟩ := hUv _ hz
        exact (hb (by rw [P1742.share_bary (mp J) hu]; simp [b1, c0_val])).elim

/-- **A path of edges between two rim vertices is a candidate.** -/
theorem blue_path (c : Cut false J N F G U w) {d d' : Dart (ST4.size J.index)} {ds : List (Dart (ST4.size J.index))}
    (hd : RingFlag J (d, false)) (hd' : RingFlag J (d', false)) (hdd : d' ≠ d) (hds : ds ≠ [])
    {S : Wire (ST4.size J.index) → Prop} (hP : (web (mp J)).Path S (V (mp J) d) (ds.map .inl ++ [.inr (d', false)]) (cap J))
    (hK : ∀ e ∈ ds, edge (mp J) e ⊆ K false J)
    (hSt : ∀ e ∈ ds, edge (mp J) e ⊆ P579.starHull (Coloured.interiorAt false J) (ZZ false J U w)) {x y} (hx : x ∈ N)
    (hy : y ∈ F) (hsep : ¬ Off (link (mp J) d ∪ (web (mp J)).un (ds.map .inl ++ [.inr (d', false)])) x y)
    (hcost : ds.length ≤ max 1 w.card) (hG : G = ∅) : Goal false J N F G U w := by
  have h := c.ex
  have hP1 : PathD J.sample S (V (mp J) d) ds (V (mp J) d') := (path_snoc _ _ hP).1
  obtain ⟨h1, h2⟩ := list_vertex d' rfl ds _ hP1
  obtain ⟨n1, -, n3⟩ := PathD.nodup' hP1
  have hinj : Injective fun d : Dart (ST4.size J.index) => cd d false := fun d e hde => by
    have := congrArg (siteDart J.index) hde
    simpa only [(cd_spec _ false).1] using this
  obtain ⟨hV1, hV2⟩ := path_ends hds hP1
  have hCun := fun z => path_union (J := J) ds d' z
  have hcap : (web (mp J)).org (.inr (d, true)) = cap J := (blue_ring h d).1 hd
  have hP2 : (web (mp J)).Path S ((web (mp J)).org ((web (mp J)).flip (.inr (d, true)))) (ds.map .inl ++ [.inr (d', false)])
      ((web (mp J)).org (.inr (d, true))) := by rw [hcap]; exact hP
  have hfl : ∀ a ∈ ds.map .inl ++ [.inr (d', false)], a ≠ (web (mp J)).flip (.inr (d, true)) := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha; exact Sum.inl_ne_inr
    · rw [List.mem_singleton.1 ha]
      exact fun h4 => hdd (congrArg Prod.fst (Sum.inr.inj h4))
  have hlen : 2 ≤ (ds.map (cd · false) ++ [cd d' false]).length := by
    have := List.length_pos_iff.2 hds
    rw [List.length_append, List.length_map, List.length_singleton]; omega
  have hnd : (ds.map (cd · false) ++ [cd d' false]).Nodup := by
    refine List.nodup_append.2 ⟨n1.map hinj, List.nodup_singleton _, ?_⟩
    intro a ha b hb
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    rw [List.mem_singleton.1 hb]
    exact fun h4 => n3 e he (congrArg (V (mp J)) (hinj h4))
  have hcost' : (ds.map (cd · false) ++ [cd d' false]).length - 1 ≤ max 1 w.card := by
    rw [List.length_append, List.length_map, List.length_singleton]; exact hcost
  refine c.done hP2 hfl rfl hx hy hsep _ false hlen h1 ?_ h2 (iUnion₂_subset hK) ?_ ?_ ?_ (iUnion₂_subset hSt)
    (.inl hG) hcost'
  · rw [ite_eq_right Bool.false_ne_true]; exact hnd
  · exact fun z hz => .inr ((hCun z).2 (.inl hz))
  · rintro z ⟨hz | hz, hz'⟩
    · rw [link_cell h hd ⟨hz, hz'⟩]; exact hV1
    · rcases (hCun z).1 hz with hz | hz
      · exact hz
      · rw [link_cell h hd' ⟨hz, hz'⟩]; exact hV2
  · exact fun e => absurd e Bool.false_ne_true

end Cut
end CriticalFK.P1486
