import CriticalFK.P1486Cone
import CriticalFK.P1486Code

/-! P1486: the premises of `GapCut` as one structure, the far set with the exterior, and the last step from a cycle with
a vertex list to a candidate. -/
noncomputable section
open Set Function Topology MoT.Top.Moore
open scoped Classical
namespace CriticalFK.P1486
open ST1 S03 I01 P1285 P1287 P1742
open P490 hiding mp

variable {p : ℕ} {D : S03.Disk p} {red : Bool} {J : JoinedDisk p D}

/-- The separating set. -/
abbrev ZZ (red : Bool) (J : JoinedDisk p D) (U : Set (FlagSphere (mp J).1.val)) (w : Finset (Dart (ST4.size J.index))) :=
  P579.edgesIn (Coloured.interiorAt red J) w ∪ U

/-- The premises of `P579.GapCut`. -/
structure Cut (red : Bool) (J : JoinedDisk p D) (N F G U : Set (FlagSphere (mp J).1.val))
    (w : Finset (Dart (ST4.size J.index))) : Prop where
  ex : Coloured.ExactAt red J
  hN : IsConnected N
  hNK : N ⊆ K red J
  hF : IsConnected F
  hFK : F ⊆ K red J
  un : P579.Unpinched red (Coloured.interiorAt red J) N F
  hG : G = ∅ ∨ G = closure (K red J)ᶜ ∧ G ∩ K red J ⊆ F
  hw : ∀ q ∈ w, P579.part (mp J) red q ⊆ K red J
  hV : U ⊆ P579.rimVertices red (Coloured.interiorAt red J)
  dis : Disjoint (P579.starHull (Coloured.interiorAt red J) (ZZ red J U w)) (N ∪ F)
  sep : ∀ S, IsPreconnected S → S ⊆ K red J → (S ∩ N).Nonempty → (S ∩ F).Nonempty → (S ∩ ZZ red J U w).Nonempty

/-- The claim of `P579.GapCut`. -/
def Goal (red : Bool) (J : JoinedDisk p D) (N F G U : Set (FlagSphere (mp J).1.val))
    (w : Finset (Dart (ST4.size J.index))) : Prop :=
  ∃ j : ℕ, let g := Coloured.geometryOf J red 1 (fun _ => false)
      let q := g.candidates j
      S19.ValidSeparator g q ∧ S19.separatorCost q ≤ max 1 (w.card : ℝ) ∧
      J.place '' N ⊆ q.side ∧ Disjoint (J.place '' (F ∪ G)) (closure q.side) ∧
      J.place ⁻¹' q.realTrace ⊆ P579.starHull (Coloured.interiorAt red J) (ZZ red J U w)

theorem cell_closed (red : Bool) (J : JoinedDisk p D) : IsClosed (K red J) := by
  refine (IsClosed.union ?_ ?_).union ?_
  · refine (Set.toFinite _).isClosed_biUnion fun t _ => ?_
    rw [← image_univ]; exact image_closed (mp J) t isClosed_univ
  · refine isClosed_iUnion_of_finite fun a => ?_
    unfold tutteSideTrace
    split
    · exact segment_closed _ _ _
    · exact (segment_closed _ _ _).union (segment_closed _ _ _)
  · refine Set.Finite.isClosed ((finite_singleton (pt (mp J) J.interior.anchor
      (triangleCorner (if (Coloured.interiorAt red J).blue then 0 else 2)))).subset fun q hq => ?_)
    exact hq.2

section Facts
variable (h : Coloured.ExactAt red J)
include h

theorem ring_ex : ∃ t, RingFlag J t := by
  obtain ⟨i, -, hi⟩ := h.2.2.2.2
  exact ⟨J.anchor, _, hi⟩

theorem cap_not : cap J ∉ K red J := by
  intro hc
  obtain ⟨t, ht⟩ := ring_ex h
  rw [← ring_cap h ht] at hc
  exact cell_ne_cap h hc (by rw [bary_corner]; simp) ht

theorem compl_cell : (K red J)ᶜ = ⋃ t ∈ {t | RingFlag J t}, pt (mp J) t '' {q | barycentric q (ap red) ≠ 0} := by
  ext z; simp only [mem_iUnion, mem_compl_iff]
  constructor
  · intro hz
    induction z using Quotient.inductionOn with | _ z =>
    by_cases ht : RingFlag J z.1
    · exact ⟨z.1, ht, z.2, fun h0 => hz (base_cell h ht h0), rfl⟩
    · exact (hz (flag_cell h ht z.2)).elim
  · rintro ⟨t, ht, q, hq, rfl⟩ hz
    exact cell_ne_cap h hz hq ht

omit h in
theorem tri_star (i : Fin 3) : IsPreconnected {q : Triangle | barycentric q i ≠ 0} := by
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have : Subtype.val '' {q : Triangle | barycentric q i ≠ 0} =
      triangleSet ∩ {x : ℝ × ℝ | 0 < (![1 - x.1 - x.2, x.1, x.2] : Fin 3 → ℝ) i} := by
    ext x; constructor
    · rintro ⟨q, hq, rfl⟩; exact ⟨q.2, lt_of_le_of_ne (bary_nonneg q i) (Ne.symm hq)⟩
    · rintro ⟨hx, hx'⟩; exact ⟨⟨x, hx⟩, ne_of_gt hx', rfl⟩
  rw [this]
  refine (triangle_convex.inter ?_).isPreconnected
  rintro x hx y hy a b ha hb hab
  have hx : 0 < (![1 - x.1 - x.2, x.1, x.2] : Fin 3 → ℝ) i := hx
  have hy : 0 < (![1 - y.1 - y.2, y.1, y.2] : Fin 3 → ℝ) i := hy
  have e : (![1 - (a • x + b • y).1 - (a • x + b • y).2, (a • x + b • y).1, (a • x + b • y).2] : Fin 3 → ℝ) i =
      a * (![1 - x.1 - x.2, x.1, x.2] : Fin 3 → ℝ) i + b * (![1 - y.1 - y.2, y.1, y.2] : Fin 3 → ℝ) i := by
    fin_cases i <;> simp
    linear_combination -hab
  change 0 < (![1 - (a • x + b • y).1 - (a • x + b • y).2, (a • x + b • y).1, (a • x + b • y).2] : Fin 3 → ℝ) i
  rw [e]
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simpa using hy
  · exact add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb hy.le)

theorem compl_conn : IsPreconnected (K red J)ᶜ := by
  rw [compl_cell h]
  refine isPreconnected_of_forall (cap J) fun y hy => ?_
  obtain ⟨t, ht, hy⟩ := mem_iUnion₂.1 hy
  refine ⟨_, subset_iUnion₂_of_subset t ht subset_rfl, ⟨triangleCorner (ap red), ?_, ring_cap h ht⟩, hy,
    (tri_star _).image _ (P84.inclusion_continuous _ t).continuousOn⟩
  rw [mem_ofPred_eq, bary_corner]; simp

/-- Every rim side lies in the closed exterior. -/
theorem base_ext {t} (ht : RingFlag J t) {q : Triangle} (hq : barycentric q (ap red) = 0) :
    pt (mp J) t q ∈ closure (K red J)ᶜ := by
  let c := triangleCorner (ap red)
  let g : unitInterval → Triangle := fun s => ⟨(1 - (s:ℝ)) • q.val + (s:ℝ) • c.val,
    triangle_convex q.2 c.2 (by linarith [s.2.2]) s.2.1 (by ring)⟩
  have hg : Continuous g := Continuous.subtype_mk (by fun_prop) _
  have h0 : g 0 = q := Subtype.ext (by simp [g])
  have hs : ∀ s : unitInterval, 0 < s → pt (mp J) t (g s) ∈ (K red J)ᶜ := by
    intro s hs
    have hs : 0 < (s:ℝ) := hs
    rw [compl_cell h]
    refine mem_iUnion₂.2 ⟨t, ht, g s, ?_, rfl⟩
    have e : barycentric (g s) (ap red) = (1 - (s:ℝ)) * barycentric q (ap red) + s := by
      cases red
      · change ((1 - (s:ℝ)) • q.val + (s:ℝ) • (triangleCorner 2).val).2 = (1 - (s:ℝ)) * q.val.2 + s
        rw [c2_val]; simp
      · change 1 - ((1 - (s:ℝ)) • q.val + (s:ℝ) • (triangleCorner 0).val).1 -
          ((1 - (s:ℝ)) • q.val + (s:ℝ) • (triangleCorner 0).val).2 = (1 - (s:ℝ)) * (1 - q.val.1 - q.val.2) + s
        rw [c0_val]; simp; ring
    rw [mem_ofPred_eq, e, hq]; simpa using hs.ne'
  have hc : (0 : unitInterval) ∈ closure (Ioi 0) := by
    rw [closure_Ioi' ⟨1, by simp⟩]; exact self_mem_Ici
  have h1 := image_closure_subset_closure_image ((P84.inclusion_continuous (mp J).1.val t).comp hg) (mem_image_of_mem _ hc)
  rw [comp_apply, h0] at h1
  exact closure_mono (by rintro _ ⟨s, hs', rfl⟩; exact hs s hs') h1

end Facts

namespace Cut
variable {N F G U : Set (FlagSphere (mp J).1.val)} {w : Finset (Dart (ST4.size J.index))} (c : Cut red J N F G U w)
include c

omit c in
theorem sub_star : ZZ red J U w ⊆ P579.starHull (Coloured.interiorAt red J) (ZZ red J U w) := P579.subset_starHull _ _

theorem star_not {z} (hz : z ∈ P579.starHull (Coloured.interiorAt red J) (ZZ red J U w)) : z ∉ N ∧ z ∉ F :=
  ⟨fun h => disjoint_left.1 c.dis hz (.inl h), fun h => disjoint_left.1 c.dis hz (.inr h)⟩

theorem U_finite : U.Finite := by
  refine Set.Finite.subset ((Set.finite_range fun a : DiskDart D => sideOrigin (mp J) (inn J a)).union
    (Set.finite_range fun a : DiskDart D => P579.sideMiddle (mp J) (inn J a))) fun z hz => ?_
  obtain ⟨-, i, -, a, -, hz⟩ := c.hV hz
  cases red
  · exact .inl ⟨a, hz.symm⟩
  · exact .inr ⟨a, hz.symm⟩

theorem U_cell : U ⊆ K red J := fun _ hz => (c.hV hz).1

theorem Z_cell : ZZ red J U w ⊆ K red J := union_subset inter_subset_right c.U_cell

theorem Z_closed : IsClosed (ZZ red J U w) := by
  refine (IsClosed.inter ?_ (cell_closed red J)).union c.U_finite.isClosed
  exact w.finite_toSet.isClosed_biUnion fun d _ => (web (mp J)).closed (.inl d)

/-- The exterior in the far set excludes the separating set from the rim. -/
theorem no_ext {t} (ht : RingFlag J t) {q : Triangle} (hq : barycentric q (ap red) = 0) (hz : pt (mp J) t q ∈ ZZ red J U w) :
    G = ∅ := by
  refine c.hG.resolve_right fun hG => ?_
  exact (c.star_not (sub_star hz)).2 (hG.2 ⟨hG.1 ▸ base_ext c.ex ht hq, c.Z_cell hz⟩)

theorem far_conn : IsPreconnected (F ∪ G) := by
  rcases c.hG with rfl | ⟨hG, hGF⟩
  · simpa using c.hF.isPreconnected
  · obtain ⟨t, ht⟩ := ring_ex c.ex
    have h1 : barycentric (triangleCorner 1) (ap red) = 0 := by
      cases red <;> simp [ap, cr, bary_corner]
    have h2 : pt (mp J) t (triangleCorner 1) ∈ G := hG ▸ base_ext c.ex ht h1
    exact c.hF.isPreconnected.union _ (hGF ⟨h2, base_cell c.ex ht h1⟩) h2 (hG ▸ (compl_conn c.ex).closure)

/-- From the disk to the sphere. -/
theorem cone {x y W} (hx : x ∈ N) (hy : y ∈ F) (hZW : ZZ red J U w ⊆ W) (hcap : cap J ∈ W)
    (hring : ∀ t q, RingFlag J t → barycentric q (ap red) ≠ 1 → pt (mp J) t (pr red q) ∈ ZZ red J U w →
      (barycentric q 1 = 0 ∨ barycentric q (ap red) = 0 ∨
        ¬ ∀ r, barycentric r (ap red) = 0 → pt (mp J) t r ∈ ZZ red J U w ∧ pt (mp J) (seam (mp J) t) r ∈ ZZ red J U w) →
      pt (mp J) t q ∈ W) : ¬ Off W x y := by
  have hxZ : x ∉ ZZ red J U w := fun h => (c.star_not (sub_star h)).1 hx
  have hyZ : y ∉ ZZ red J U w := fun h => (c.star_not (sub_star h)).2 hy
  refine cone_sep c.ex c.Z_closed ⟨c.hNK hx, hxZ⟩ ⟨c.hFK hy, hyZ⟩ (fun h => ?_) hZW hcap hring
  obtain ⟨z, hz, hz'⟩ := c.sep _ isPreconnected_connectedComponentIn
    ((connectedComponentIn_subset _ _).trans sdiff_subset) ⟨x, mem_connectedComponentIn ⟨c.hNK hx, hxZ⟩, hx⟩ ⟨y, h, hy⟩
  exact (connectedComponentIn_subset _ _ hz).2 hz'

/-- **The last step.** -/
theorem done {S : Wire (ST4.size J.index) → Prop} {e : Wire (ST4.size J.index)} {l : List (Wire (ST4.size J.index))}
    (hP : (web (mp J)).Path S ((web (mp J)).org ((web (mp J)).flip e)) l ((web (mp J)).org e))
    (hfl : ∀ d ∈ l, d ≠ (web (mp J)).flip e) {C R : Set (FlagSphere (mp J).1.val)}
    (hC : (web (mp J)).arc e ∪ (web (mp J)).un l = C) {x y} (hx : x ∈ N) (hy : y ∈ F) (hsep : ¬ Off C x y)
    (vs : List ℕ) (circ : Bool) (h2 : 2 ≤ vs.length) (hch : vs.IsChain (siteAdjacent J.sample))
    (hnod : if circ then vs.dropLast.Nodup ∧ vs.head? = vs.getLast? else vs.Nodup)
    (hR : candidateRealTrace J.sample vs = pl J.sample '' R) (hRK : R ⊆ K red J) (hRC : R ⊆ C) (hCK : C ∩ K red J ⊆ R)
    (hcirc : circ = true → C ⊆ R) (hRS : R ⊆ P579.starHull (Coloured.interiorAt red J) (ZZ red J U w))
    (hG : G = ∅ ∨ C ⊆ K red J) (hcost : vs.length - 1 ≤ max 1 w.card) : Goal red J N F G U w := by
  have hNC : Disjoint N C := disjoint_left.2 fun z hz hz' => (c.star_not (hRS (hCK ⟨hz', c.hNK hz⟩))).1 hz
  have hFC : Disjoint F C := disjoint_left.2 fun z hz hz' => (c.star_not (hRS (hCK ⟨hz', c.hFK hz⟩))).2 hz
  have hGC : Disjoint G C := by
    rcases c.hG with rfl | ⟨-, hGF⟩
    · exact empty_disjoint _
    · rcases hG with rfl | hG
      · exact empty_disjoint _
      · exact disjoint_left.2 fun z hz hz' => disjoint_left.1 hFC (hGF ⟨hz, hG hz'⟩) hz'
  obtain ⟨j, h1, h3, h4, h5, h6⟩ := finish J hP hfl hC hx hy c.hN.isPreconnected c.far_conn hNC (hFC.union_left hGC) hsep
    vs circ h2 hch hnod hR hRK hRC hCK hcirc
  refine ⟨j, h1, ?_, h4, h5, h6.trans_subset hRS⟩
  rw [h3]
  calc ((vs.length - 1 : ℕ) : ℝ) ≤ ((max 1 w.card : ℕ) : ℝ) := by exact_mod_cast hcost
    _ = _ := by push_cast; rfl

/-- **A cycle of primal edges in the disk is a candidate.** -/
theorem circuit {S : Wire (ST4.size J.index) → Prop} {a : Dart (ST4.size J.index)} {ds : List (Dart (ST4.size J.index))}
    (hP : PathD J.sample S (V (mp J) (edgeFlip _ a)) ds (V (mp J) a)) (ha : a ∉ ds) (hfl : edgeFlip _ a ∉ ds)
    {C : Set (FlagSphere (mp J).1.val)} (hC : edge (mp J) a ∪ ⋃ d ∈ ds, edge (mp J) d = C) {x y} (hx : x ∈ N) (hy : y ∈ F)
    (hsep : ¬ Off C x y) (hCK : C ⊆ K red J) (hCS : C ⊆ P579.starHull (Coloured.interiorAt red J) (ZZ red J U w))
    (hcost : ds.length + 1 ≤ max 1 w.card) : Goal red J N F G U w := by
  obtain ⟨h1, h2⟩ := list_vertex a rfl ds _ hP
  have hnd : ds.Nodup := by
    have := (Web.Path.nodup hP).1
    rw [List.map_map] at this; exact this.of_map _
  have hinj : Injective fun d : Dart (ST4.size J.index) => cd d false := fun d e hde => by
    have := congrArg (siteDart J.index) hde
    simpa only [(cd_spec _ false).1] using this
  refine c.done (e := .inl a) (l := ds.map .inl) hP ?_ (C := C) (R := C) ?_ hx hy hsep
    (cd a false :: (ds.map (cd · false) ++ [cd a false])) true (by simp) ?_ ?_ ?_ hCK subset_rfl inter_subset_left
    (fun _ => subset_rfl) hCS (.inr hCK) (by simpa using hcost)
  · rintro d hd rfl
    obtain ⟨d', hd', he⟩ := List.mem_map.1 hd
    exact hfl (Sum.inl.inj he ▸ hd')
  · rw [← hC]; congr 1; ext z; simp [Web.mem_un, web]
  · cases ds with
    | nil =>
      rcases Web.Path.inv hP with ⟨-, h⟩ | ⟨_, _, h, -⟩
      · exact List.isChain_cons_cons.2 ⟨adj_vv h, by simp⟩
      · simp at h
    | cons d ds => exact List.isChain_cons_cons.2 ⟨adj_vv hP.inv.1.symm, h1⟩
  · rw [ite_eq_left rfl]
    constructor
    · rw [← List.cons_append, List.dropLast_concat, ← List.map_cons (f := (cd · false))]
      exact (List.nodup_cons.2 ⟨ha, hnd⟩).map hinj
    · rw [← List.cons_append, List.getLast?_concat]; rfl
  · rw [← hC, image_union, ← h2]
    cases ds with
    | nil => rw [List.map_nil, List.nil_append, real_cons, tr_vv]
    | cons d ds => rw [List.map_cons, List.cons_append, real_cons, tr_vv]

end Cut
end CriticalFK.P1486
