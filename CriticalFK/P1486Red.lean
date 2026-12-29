import CriticalFK.P1486Base

/-! P1486: a minimal separating set of primal edges of the disk is a circuit; the case of a red rim. -/
noncomputable section
open Set Function Topology MoT.Top.Moore
open scoped Classical
namespace CriticalFK.P1486
open ST1 S03 I01 P1285 P1287 P1742
open P490 hiding mp

theorem to_ds {m : ℕ+} {l : List (Wire m)} (h : ∀ d ∈ l, ∃ a, d = .inl a) : ∃ ds : List (Dart m), l = ds.map .inl := by
  have : l ∈ range (List.map (Sum.inl : Dart m → Wire m)) := by
    rw [Set.range_list_map]; exact fun d hd => (h d hd).imp fun _ e => e.symm
  exact this.imp fun _ e => e.symm

variable {p : ℕ} {D : S03.Disk p} {red : Bool} {J : JoinedDisk p D}

theorem PathD.nodup' {S u v} {ds : List (Dart (ST4.size J.index))} (h : PathD J.sample S u ds v) :
    ds.Nodup ∧ (∀ d ∈ ds, edgeFlip _ d ∉ ds) ∧ ∀ d ∈ ds, V (mp J) d ≠ v := by
  have h1 := Web.Path.nodup h
  rw [List.map_map] at h1
  refine ⟨h1.1.of_map _, fun d hd hd' => ?_, fun d hd he => h1.2 (List.mem_map.2 ⟨d, hd, he⟩)⟩
  exact Web.Path.no_flip h (.inl d) (List.mem_map_of_mem hd) (List.mem_map_of_mem hd')

namespace Cut
variable {N F G U : Set (FlagSphere (mp J).1.val)} {w : Finset (Dart (ST4.size J.index))} (c : Cut red J N F G U w)
include c

theorem edges_circuit {E : Finset (Wire (ST4.size J.index))} {x y} (hx : x ∈ N) (hy : y ∈ F)
    (hxE : x ∉ (web (mp J)).uf E) (hyE : y ∉ (web (mp J)).uf E)
    (hE : ¬ Off ((web (mp J)).uf E) x y) (hmin : ∀ E' ⊂ E, Off ((web (mp J)).uf E') x y)
    (hw : ∀ a ∈ E, ∃ d ∈ w, a = .inl d ∧ edge (mp J) d ⊆ K red J) : Goal red J N F G U w := by
  obtain ⟨a₀, ha₀⟩ : E.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; rintro rfl
    exact hE (by simpa [Web.uf] using off_empty (sphereLike (mp J)) x y)
  obtain ⟨a, haw, rfl, haK⟩ := hw a₀ ha₀
  obtain ⟨l, hP, hsep⟩ := Web.cycle_of_minimal (sphereLike (mp J)) hxE hyE hE hmin (.inl ha₀)
  have hS : ∀ d, d ∈ E ∨ (web (mp J)).flip d ∈ E → ∃ b, d = .inl b ∧ (b ∈ w ∨ edgeFlip _ b ∈ w) ∧ edge (mp J) b ⊆ K red J := by
    rintro d (hd | hd)
    · obtain ⟨b, h1, rfl, h2⟩ := hw d hd; exact ⟨b, rfl, .inl h1, h2⟩
    · obtain ⟨b, h1, h3, h2⟩ := hw _ hd
      refine ⟨edgeFlip _ b, ?_, .inr (by rwa [flip_flip]), by rwa [edge_flip]⟩
      rw [← (web (mp J)).flip_flip d, h3]; rfl
  obtain ⟨ds, rfl⟩ := to_ds fun d hd => (hS d (hP.all d hd).1).imp fun _ h => h.1
  have hP : PathD J.sample _ (V (mp J) (edgeFlip _ a)) ds (V (mp J) a) := hP
  have hall : ∀ d ∈ ds, d ≠ a ∧ d ≠ edgeFlip _ a ∧ (d ∈ w ∨ edgeFlip _ d ∈ w) ∧ edge (mp J) d ⊆ K red J := by
    intro d hd
    obtain ⟨h1, h2, h3⟩ := Web.Path.all hP _ (List.mem_map_of_mem hd)
    obtain ⟨b, hb, h4⟩ := hS _ h1
    obtain rfl := Sum.inl.inj hb
    exact ⟨fun e => h2 (e ▸ rfl), fun e => h3 (e ▸ rfl), h4⟩
  obtain ⟨n1, n2, -⟩ := PathD.nodup' hP
  have ha : a ∉ ds := fun h => (hall a h).1 rfl
  have hfl : edgeFlip _ a ∉ ds := fun h => (hall _ h).2.1 rfl
  have hC : (web (mp J)).arc (.inl a) ∪ (web (mp J)).un (ds.map .inl) = edge (mp J) a ∪ ⋃ d ∈ ds, edge (mp J) d := by
    congr 1; ext z; simp [Web.mem_un, web]
  have hCZ : edge (mp J) a ∪ ⋃ d ∈ ds, edge (mp J) d ⊆ ZZ red J U w := by
    have key : ∀ d, (d ∈ w ∨ edgeFlip _ d ∈ w) → edge (mp J) d ⊆ K red J → edge (mp J) d ⊆ ZZ red J U w := by
      intro d hd hK z hz
      refine .inl ⟨?_, hK hz⟩
      rcases hd with hd | hd
      · exact mem_iUnion₂.2 ⟨d, hd, hz⟩
      · exact mem_iUnion₂.2 ⟨_, hd, by rw [← edge_flip] at hz; exact hz⟩
    exact union_subset (key a (.inl haw) haK) (iUnion₂_subset fun d hd => key d (hall d hd).2.2.1 (hall d hd).2.2.2)
  refine c.circuit hP ha hfl rfl hx hy (hC ▸ hsep) (hCZ.trans c.Z_cell) (hCZ.trans sub_star) ?_
  refine le_max_of_le_right (length_le (L := a :: ds) (List.nodup_cons.2 ⟨ha, n1⟩) ?_ ?_)
  · intro d hd hd'
    rcases List.mem_cons.1 hd with rfl | hd <;> rcases List.mem_cons.1 hd' with hd' | hd'
    · exact flip_ne _ hd'
    · exact hfl hd'
    · exact hfl (by rw [← hd', flip_flip]; exact hd)
    · exact n2 d hd hd'
  · intro d hd
    rcases List.mem_cons.1 hd with rfl | hd
    · exact .inl haw
    · exact (hall d hd).2.2.1

end Cut

section RedFacts
variable (h : Coloured.ExactAt true J)
include h

theorem red_ring (t : Flag (ST4.size J.index)) : RingFlag J t ↔ V (mp J) t.1 = cap J := by
  rw [ring_iff h, ← V_eq]; rfl

theorem half_cell {d} (hd : V (mp J) d ≠ cap J) : half (mp J) d ⊆ K true J := by
  rintro _ ⟨q, -, rfl⟩
  exact flag_cell h (fun hr => hd ((red_ring h _).1 hr)) q

theorem half_cap {d} (hd : V (mp J) d = cap J) : half (mp J) d ∩ K true J ⊆ {mid (mp J) d} := by
  rintro _ ⟨⟨q, hq, rfl⟩, hz⟩
  have h0 : barycentric q 0 = 0 := by
    by_contra h0; exact cell_ne_cap h hz h0 ((red_ring h _).2 hd)
  obtain rfl := eq_c1 (by rw [b0] at h0; rw [mem_ofPred_eq, b2] at hq; linarith) hq
  rfl

end RedFacts

/-- The cone over the middle of a rim side. -/
def coneAt (J : JoinedDisk p D) (m : FlagSphere (mp J).1.val) : Set (FlagSphere (mp J).1.val) :=
  {m} ∪ ⋃ t ∈ {t | RingFlag J t ∧ pt (mp J) t (triangleCorner 1) = m}, pt (mp J) t '' {q | barycentric q 2 = 0}

theorem edge_mem {t : Flag (ST4.size J.index)} {d : Dart (ST4.size J.index)} (ht : t.1.1 = d.1) {q : Triangle}
    (hq : barycentric q 2 = 0) : pt (mp J) t q ∈ edge (mp J) d := by
  refine (mem_edge (mp J)).2 ⟨t.1, q, ht, hq, ?_⟩
  obtain ⟨t, _ | _⟩ := t
  · rfl
  · exact (half_true (mp J) t hq).symm

theorem mid_ne : triangleCorner 1 ≠ triangleCorner 0 := fun e => by
  have := congrArg (fun q : Triangle => q.val.1) e
  simp [c1_val, c0_val] at this

namespace Cut
variable {N F G U : Set (FlagSphere (mp J).1.val)} {w : Finset (Dart (ST4.size J.index))}

theorem red_web (c : Cut true J N F G U w) {x y} (hx : x ∈ N) (hy : y ∈ F) : ¬ Off (P579.edges (mp J) w) x y := by
  intro hoff
  have h := c.ex
  have hUmid : ∀ m ∈ U, ∃ u, m = pt (mp J) u (triangleCorner 1) := by
    intro m hm
    obtain ⟨-, i, -, a, -, rfl⟩ := c.hV hm
    simp only [Bool.cond_true]
    unfold P579.sideMiddle
    split
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  have hK : ∀ m, coneAt J m ∩ K true J ⊆ {m} := by
    rintro m _ ⟨rfl | hz, hz'⟩
    · rfl
    · obtain ⟨t, ⟨ht, rfl⟩, q, hq, rfl⟩ := mem_iUnion₂.1 hz
      have h0 : barycentric q 0 = 0 := by
        by_contra h0; exact cell_ne_cap h hz' h0 ht
      obtain rfl := eq_c1 (by rw [b0] at h0; rw [mem_ofPred_eq, b2] at hq; linarith) hq
      rfl
  have hcl : IsClosed (P579.edges (mp J) w) := w.finite_toSet.isClosed_biUnion fun d _ => (web (mp J)).closed (.inl d)
  have h1 : Off (P579.edges (mp J) w ∪ {cap J}) x y :=
    off_finite (sphereLike (mp J)) hcl (finite_singleton _) (fun e => cap_not h (e ▸ c.hNK hx))
      (fun e => cap_not h (e ▸ c.hFK hy)) hoff
  have c0cap : ∀ t, RingFlag J t → pt (mp J) t (triangleCorner 0) = cap J := fun t ht => ring_cap h ht
  have h2 := off_petals (sphereLike (mp J)) c.U_finite.toFinset (coneAt J) (c := cap J)
    (hcl.union (finite_singleton _).isClosed) (fun m _ => by
      refine (finite_singleton m).isClosed.union ((Set.toFinite _).isClosed_biUnion fun t _ => segment_closed _ _ _))
    (fun m hm => by
      have hm := c.U_finite.mem_toFinset.1 hm
      by_cases hmw : m ∈ P579.edges (mp J) w
      · left
        rintro z (rfl | hz)
        · exact .inl hmw
        · obtain ⟨t, ⟨ht, rfl⟩, q, hq, rfl⟩ := mem_iUnion₂.1 hz
          obtain ⟨d, hd, hmd⟩ := mem_iUnion₂.1 hmw
          have := (edge_point (mp J) hmd).2.resolve_right fun e => mid_ne e.1
          exact .inl (mem_iUnion₂.2 ⟨d, hd, edge_mem this hq⟩)
      · right
        constructor
        · rintro z ⟨rfl | hz, hz' | hz'⟩
          · exact (hmw hz').elim
          · exact hz'
          · obtain ⟨t, ⟨ht, rfl⟩, q, hq, rfl⟩ := mem_iUnion₂.1 hz
            obtain ⟨d, hd, hzd⟩ := mem_iUnion₂.1 hz'
            rcases (edge_point (mp J) hzd).2 with e | e
            · exact (hmw (mem_iUnion₂.2 ⟨d, hd, edge_mem e (by simp [b2, c1_val])⟩)).elim
            · rw [e.1]; exact c0cap t ht
          · exact hz'
        · intro m' hm'
          have hm' := c.U_finite.mem_toFinset.1 hm'
          by_cases hmm : m = m'
          · exact .inl (by rw [hmm])
          right
          have key : ∀ m m', m ∈ U → m ≠ m' → m ∉ coneAt J m' := by
            rintro m m' hm hmm (e | hz)
            · exact hmm e
            · obtain ⟨t, ⟨ht, rfl⟩, q, hq, he⟩ := mem_iUnion₂.1 hz
              obtain ⟨u, rfl⟩ := hUmid m hm
              obtain rfl := P1742.share_bary (mp J) he
              exact hmm he.symm
          rintro z ⟨rfl | hz, hz'⟩
          · exact (key _ _ hm hmm hz').elim
          · rcases hz' with rfl | hz'
            · exact (key _ _ hm' (Ne.symm hmm) (.inr hz)).elim
            · obtain ⟨t, ⟨ht, rfl⟩, q, hq, rfl⟩ := mem_iUnion₂.1 hz
              obtain ⟨t', ⟨ht', rfl⟩, q', hq', he⟩ := mem_iUnion₂.1 hz'
              obtain rfl := P1742.share_bary (mp J) he
              by_cases hb : barycentric q' 1 = 0
              · obtain rfl := eq_c0 hb hq
                exact c0cap t ht
              · refine (hmm ?_).elim
                have e := half_edge (mp J) he hb
                change flagInclusion _ _ _ = flagInclusion _ _ _
                rw [P368.corner_one, P368.corner_one, e])
    h1 (fun m hm => by
      have hm := c.U_finite.mem_toFinset.1 hm
      obtain ⟨S, s1, s2, ⟨a, ha, ha'⟩, b, hb, hb'⟩ := c.un rfl m (c.hV hm)
      have hmZ := c.star_not (sub_star (.inr hm))
      refine off_iff.2 ⟨N ∪ S ∪ F, (c.hN.isPreconnected.union a ha' ha s1).union b (.inr hb) hb' c.hF.isPreconnected,
        .inl (.inl hx), .inr hy, disjoint_left.2 ?_⟩
      rintro z ((hz | hz) | hz) hz'
      · obtain rfl := hK m ⟨hz', c.hNK hz⟩; exact hmZ.1 hz
      · obtain rfl := hK m ⟨hz', (s2 hz).1⟩; exact (s2 hz).2 rfl
      · obtain rfl := hK m ⟨hz', c.hFK hz⟩; exact hmZ.2 hz)
  refine c.cone hx hy ?_ (.inl (.inr rfl)) ?_ h2
  · rintro z (hz | hz)
    · exact .inl (.inl hz.1)
    · exact .inr (mem_iUnion₂.2 ⟨z, c.U_finite.mem_toFinset.2 hz, .inl rfl⟩)
  · intro t q ht hq hz _
    have h0 := pr_ap hq
    have h2 := pr_zero hq (i := 2) (by decide)
    rcases hz with ⟨hz, -⟩ | hz
    · obtain ⟨d, hd, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨e1, e2⟩ := edge_point (mp J) hz
      rcases e2 with e2 | e2
      · exact .inl (.inl (mem_iUnion₂.2 ⟨d, hd, edge_mem e2 (h2.1 e1)⟩))
      · rw [e2.1] at h0
        exact absurd h0 (by change barycentric (triangleCorner 0) 0 ≠ 0; simp [b0, c0_val])
    · obtain ⟨u, hu⟩ := hUmid _ hz
      have e := P1742.share_bary (mp J) hu
      rw [e] at h2 hz
      exact .inr (mem_iUnion₂.2 ⟨_, c.U_finite.mem_toFinset.2 hz, .inr (mem_iUnion₂.2 ⟨t, ⟨ht, rfl⟩, q,
        h2.1 (by simp [b2, c1_val]), rfl⟩)⟩)

/-- **The red case.** -/
theorem red_case (c : Cut true J N F G U w) : Goal true J N F G U w := by
  obtain ⟨x, hx⟩ := c.hN.nonempty
  obtain ⟨y, hy⟩ := c.hF.nonempty
  have h := c.ex
  have hE : (web (mp J)).uf (w.image .inl) = P579.edges (mp J) w := by
    ext z; simp [Web.mem_uf, web, P579.edges]
  obtain ⟨E, hEw, hE1, hmin⟩ := Web.exists_minimal (hE ▸ c.red_web hx hy)
  have hEZ : (web (mp J)).uf E ∩ K true J ⊆ ZZ true J U w := by
    rintro z ⟨hz, hz'⟩
    obtain ⟨a, ha, hz⟩ := Web.mem_uf.1 hz
    exact .inl ⟨hE.subset (Web.mem_uf.2 ⟨a, hEw ha, hz⟩), hz'⟩
  have hxE : x ∉ (web (mp J)).uf E := fun e => (c.star_not (sub_star (hEZ ⟨e, c.hNK hx⟩))).1 hx
  have hyE : y ∉ (web (mp J)).uf E := fun e => (c.star_not (sub_star (hEZ ⟨e, c.hFK hy⟩))).2 hy
  have hwV : ∀ d ∈ w, V (mp J) d ≠ cap J := by
    intro d hd he
    exact cap_not h (he ▸ c.hw d hd ⟨triangleCorner 0, by simp [b2, c0_val], rfl⟩)
  have hEinl : ∀ a ∈ E, ∃ d ∈ w, a = .inl d := fun a ha => by
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (hEw ha); exact ⟨d, hd, rfl⟩
  by_cases hcase : ∀ d, .inl d ∈ E → V (mp J) (edgeFlip _ d) ≠ cap J
  · refine c.edges_circuit hx hy hxE hyE hE1 hmin fun a ha => ?_
    obtain ⟨d, hd, rfl⟩ := hEinl a ha
    exact ⟨d, hd, rfl, union_subset (half_cell h (hwV d hd)) (half_cell h (hcase d ha))⟩
  push Not at hcase
  obtain ⟨f, hfE, hfcap⟩ := hcase
  obtain ⟨f', hf'w, hf'⟩ := hEinl _ hfE
  obtain rfl := Sum.inl.inj hf'
  -- the dart from the cap point
  obtain ⟨l, hP, hsep⟩ := Web.cycle_of_minimal (e := .inl (edgeFlip _ f)) (sphereLike (mp J)) hxE hyE hE1 hmin
    (.inr (by change Sum.inl (edgeFlip _ (edgeFlip _ f)) ∈ E; rwa [flip_flip]))
  have hS : ∀ d, d ∈ E ∨ (web (mp J)).flip d ∈ E → ∃ b, d = .inl b ∧ (b ∈ w ∨ edgeFlip _ b ∈ w) := by
    rintro d (hd | hd)
    · obtain ⟨b, h1, rfl⟩ := hEinl d hd; exact ⟨b, rfl, .inl h1⟩
    · obtain ⟨b, h1, h3⟩ := hEinl _ hd
      refine ⟨edgeFlip _ b, ?_, .inr (by rwa [flip_flip])⟩
      rw [← (web (mp J)).flip_flip d, h3]; rfl
  obtain ⟨ds, rfl⟩ := to_ds fun d hd => (hS d (hP.all d hd).1).imp fun _ h => h.1
  have hP' : PathD J.sample (fun d => (d ∈ E ∨ (web (mp J)).flip d ∈ E) ∧ d ≠ .inl (edgeFlip _ f) ∧
      d ≠ (web (mp J)).flip (.inl (edgeFlip _ f))) (V (mp J) f) ds (cap J) := by
    have e1 : (web (mp J)).org ((web (mp J)).flip (.inl (edgeFlip _ f))) = V (mp J) f := by
      change V (mp J) (edgeFlip _ (edgeFlip _ f)) = _; rw [flip_flip]
    have e2 : (web (mp J)).org (.inl (edgeFlip _ f)) = cap J := hfcap
    rw [e1, e2] at hP; exact hP
  have hall : ∀ d ∈ ds, d ≠ f ∧ d ≠ edgeFlip _ f ∧ (d ∈ w ∨ edgeFlip _ d ∈ w) := by
    intro d hd
    obtain ⟨h1, h2, h3⟩ := Web.Path.all hP' _ (List.mem_map_of_mem hd)
    obtain ⟨b, hb, h4⟩ := hS _ h1
    obtain rfl := Sum.inl.inj hb
    refine ⟨fun e => h3 ?_, fun e => h2 (e ▸ rfl), h4⟩
    change _ = Sum.inl (edgeFlip _ (edgeFlip _ f)); rw [flip_flip, e]
  obtain ⟨n1, n2, n3⟩ := PathD.nodup' hP'
  have hds : ds ≠ [] := by
    rintro rfl
    rcases Web.Path.inv hP' with ⟨-, e⟩ | ⟨_, _, e, -⟩
    · exact hwV f hf'w e
    · simp at e
  obtain ⟨h1, h2⟩ := list_mid ds hds _ hP'
  have hinj : Injective fun d : Dart (ST4.size J.index) => cd d false := fun d e hde => by
    have := congrArg (siteDart J.index) hde
    simpa only [(cd_spec _ false).1] using this
  have hft : ∀ d e : Dart (ST4.size J.index), cd d true ≠ cd e false := fun d e hde => by
    have := congrArg siteMidpoint hde
    rw [(cd_spec _ _).2, (cd_spec _ _).2] at this; cases this
  have hmh : ∀ d, mid (mp J) d ∈ half (mp J) d := fun d => ⟨_, by simp [b2, c1_val], rfl⟩
  have hC : (web (mp J)).arc (.inl (edgeFlip _ f)) ∪ (web (mp J)).un (ds.map .inl) =
      edge (mp J) f ∪ ⋃ d ∈ ds, edge (mp J) d := by
    rw [← edge_flip (mp J) f]; congr 1; ext z; simp [Web.mem_un, web]
  have hCw : edge (mp J) f ∪ ⋃ d ∈ ds, edge (mp J) d ⊆ P579.edges (mp J) w := by
    refine union_subset (fun z hz => mem_iUnion₂.2 ⟨f, hf'w, hz⟩) (iUnion₂_subset fun d hd z hz => ?_)
    rcases (hall d hd).2.2 with hd | hd
    · exact mem_iUnion₂.2 ⟨d, hd, hz⟩
    · exact mem_iUnion₂.2 ⟨_, hd, by rw [← edge_flip] at hz; exact hz⟩
  set R := half (mp J) f ∪ {z | ∃ d ∈ ds, z ∈ half (mp J) d ∨ z ∈ half (mp J) (edgeFlip _ d) ∧
    V (mp J) (edgeFlip _ d) ≠ cap J} with hRdef
  have hRK : R ⊆ K true J := by
    rintro z (hz | ⟨d, hd, hz | ⟨hz, hz'⟩⟩)
    · exact half_cell h (hwV f hf'w) hz
    · exact half_cell h (n3 d hd) hz
    · exact half_cell h hz' hz
  have hRC : R ⊆ edge (mp J) f ∪ ⋃ d ∈ ds, edge (mp J) d := by
    rintro z (hz | ⟨d, hd, hz | ⟨hz, hz'⟩⟩)
    · exact .inl (.inl hz)
    · exact .inr (mem_iUnion₂.2 ⟨d, hd, .inl hz⟩)
    · exact .inr (mem_iUnion₂.2 ⟨d, hd, .inr hz⟩)
  have hcapmid : ∀ d, V (mp J) (edgeFlip _ d) = cap J → half (mp J) (edgeFlip _ d) ∩ K true J ⊆ half (mp J) d := by
    intro d hd z hz
    rw [half_cap h hd hz, mid_flip]; exact hmh d
  refine c.done hP (fun d hd => (hP.all d hd).2.2) hC hx hy (hC ▸ hsep)
    (cd f true :: (ds.map (cd · false) ++ [cd (ds.getLast hds) true])) false (by simp) ?_ ?_ (R := R) ?_ hRK hRC ?_
    (by simp) (fun z hz => sub_star (.inl ⟨hCw (hRC hz), hRK hz⟩)) (.inl ?_) ?_
  · cases ds with
    | nil => exact (hds rfl).elim
    | cons d ds => exact List.isChain_cons_cons.2 ⟨adj_mv hP'.inv.1.symm, h1⟩
  · simp only [Bool.false_eq_true, ite_false]
    rw [List.nodup_cons]
    constructor
    · intro hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨d, -, hd⟩ := List.mem_map.1 hm
        exact hft _ _ hd.symm
      · have := congrArg (siteDart J.index) (List.mem_singleton.1 hm)
        rw [(cd_spec _ _).1, (cd_spec _ _).1] at this
        exact (hall _ (List.getLast_mem hds)).1 this.symm
    · refine List.nodup_append.2 ⟨n1.map hinj, by simp, ?_⟩
      intro a ha b hb
      obtain ⟨d, -, rfl⟩ := List.mem_map.1 ha
      rw [List.mem_singleton.1 hb]
      exact (hft _ _).symm
  · rw [hRdef, image_union, ← h2]
    cases ds with
    | nil => exact (hds rfl).elim
    | cons d ds => rw [List.map_cons, List.cons_append, real_cons, tr_mv]
  · rintro z ⟨(hz | hz) | hz, hz'⟩
    · exact .inl hz
    · exact .inl (hcapmid f hfcap ⟨hz, hz'⟩)
    · obtain ⟨d, hd, hz | hz⟩ := mem_iUnion₂.1 hz
      · exact .inr ⟨d, hd, .inl hz⟩
      · by_cases hc : V (mp J) (edgeFlip _ d) = cap J
        · exact .inr ⟨d, hd, .inl (hcapmid d hc ⟨hz, hz'⟩)⟩
        · exact .inr ⟨d, hd, .inr ⟨hz, hc⟩⟩
  · refine c.no_ext (t := (edgeFlip _ f, false)) (q := triangleCorner 1) ((red_ring h _).2 hfcap)
      (by change barycentric (triangleCorner 1) 0 = 0; simp [b0, c1_val]) ?_
    have e : pt (mp J) (edgeFlip _ f, false) (triangleCorner 1) = mid (mp J) f := mid_flip (mp J) f
    rw [e]
    exact .inl ⟨mem_iUnion₂.2 ⟨f, hf'w, .inl (hmh f)⟩, half_cell h (hwV f hf'w) (hmh f)⟩
  · refine le_max_of_le_right ?_
    have : ds.length + 1 ≤ w.card := by
      refine length_le (L := f :: ds) (List.nodup_cons.2 ⟨fun h => (hall _ h).1 rfl, n1⟩) ?_ ?_
      · intro d hd hd'
        rcases List.mem_cons.1 hd with rfl | hd <;> rcases List.mem_cons.1 hd' with hd' | hd'
        · exact flip_ne _ hd'
        · exact (hall _ hd').2.1 rfl
        · exact (hall _ hd).2.1 (by rw [← hd', flip_flip])
        · exact n2 d hd hd'
      · intro d hd
        rcases List.mem_cons.1 hd with rfl | hd
        · exact .inl hf'w
        · exact (hall d hd).2.2
    simpa using this

end Cut
end CriticalFK.P1486
