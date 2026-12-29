import CriticalFK.P1486Poly
import CriticalFK.P1486Cone
import CriticalFK.I01DefsSegments

/-! P1486: vertex lists of primal paths, and a candidate of the enumeration for a separating cycle. -/
noncomputable section
open Set Function Topology MoT.Top.Moore
open scoped Classical
namespace CriticalFK.P1486
open ST1 S03 I01 P490 P1285 P1287

section Lists
variable {n : ℕ} (s : ST1.Sample (ST4.size n))

/-- Site codes: `false` a vertex, `true` the middle of its edge. -/
def cd (d : Dart (ST4.size n)) (b : Bool) : ℕ := flagNumber (d, b)

theorem cd_spec (d : Dart (ST4.size n)) (b : Bool) : siteDart n (cd d b) = d ∧ siteMidpoint (cd d b) = b := by
  have h : (siteDart n (cd d b), siteMidpoint (cd d b)) = (d, b) := numbered_flagNumber (d, b)
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem cd_lt (d : Dart (ST4.size n)) (b : Bool) : cd d b < 4*(n+1) := flagNumber_lt _

theorem V_iff {m : ℕ+} (M : Decorated m) (d e : Dart m) : V M d = V M e ↔
    (vertexGraph M.1.val).connectedComponentMk d = (vertexGraph M.1.val).connectedComponentMk e := by
  refine (P266.corner_eq_iff M.1.val ((d, false), 0) ((e, false), 0)).trans ?_
  simp [P266.label, -SimpleGraph.ConnectedComponent.eq]

variable {s}

theorem adj_vv {d e : Dart (ST4.size n)} (h : V (mp1 s) (edgeFlip _ d) = V (mp1 s) e) :
    siteAdjacent s (cd d false) (cd e false) := by
  refine ⟨cd_lt _ _, cd_lt _ _, ?_⟩
  simp only [(cd_spec d false).2, (cd_spec e false).2, siteOrigin, (cd_spec d false).1, (cd_spec e false).1,
    Bool.false_eq_true, ite_false]
  exact (V_iff _ _ _).1 h

theorem adj_vm (d : Dart (ST4.size n)) : siteAdjacent s (cd d false) (cd d true) := by
  refine ⟨cd_lt _ _, cd_lt _ _, ?_⟩
  simp only [(cd_spec d false).2, (cd_spec d true).2, (cd_spec d false).1, (cd_spec d true).1,
    Bool.false_eq_true, ite_false, ite_true]

theorem adj_mv {d e : Dart (ST4.size n)} (h : V (mp1 s) d = V (mp1 s) e) : siteAdjacent s (cd d true) (cd e false) := by
  refine ⟨cd_lt _ _, cd_lt _ _, ?_⟩
  simp only [(cd_spec d true).2, (cd_spec e false).2, siteOrigin, (cd_spec d true).1, (cd_spec e false).1, ite_true]
  exact ⟨rfl, (V_iff _ _ _).1 h⟩

theorem half_range (d : Dart (ST4.size n)) : range (S19.halfEdgePoint s d) = pl s '' half (mp1 s) d := by
  ext z; constructor
  · rintro ⟨t, rfl⟩; exact ⟨_, ⟨_, rfl, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hp : p.val.2 = 0 := hp
    refine ⟨⟨p.val.1, p.2.1, by have := p.2.2.2; linarith⟩, ?_⟩
    have : (⟨(p.val.1, 0), ⟨p.2.1, le_rfl, by simpa [hp] using p.2.2.2⟩⟩ : Triangle) = p :=
      Subtype.ext (Prod.ext rfl hp.symm)
    exact congrArg (fun q => pl s (pt (mp1 s) (d, false) q)) this

theorem tr_vv (d e : Dart (ST4.size n)) : siteEdgeTrace s (cd d false) (cd e false) = pl s '' edge (mp1 s) d := by
  unfold siteEdgeTrace
  simp only [(cd_spec d false).2, (cd_spec e false).2, (cd_spec d false).1, Bool.false_eq_true, ite_false]
  exact (congrArg₂ (· ∪ ·) (half_range d) (half_range (edgeFlip _ d))).trans (image_union _ _ _).symm

theorem tr_vm (d e : Dart (ST4.size n)) : siteEdgeTrace s (cd d false) (cd e true) = pl s '' half (mp1 s) d := by
  unfold siteEdgeTrace
  simp only [(cd_spec d false).2, (cd_spec e true).2, (cd_spec d false).1, Bool.false_eq_true, ite_false, ite_true]
  exact half_range d

theorem tr_mv (d : Dart (ST4.size n)) (v : ℕ) : siteEdgeTrace s (cd d true) v = pl s '' half (mp1 s) d := by
  unfold siteEdgeTrace
  simp only [(cd_spec d true).2, (cd_spec d true).1, ite_true]
  exact half_range d

theorem real_one (u : ℕ) : candidateRealTrace s [u] = ∅ := by
  unfold candidateRealTrace; ext z; simp

theorem real_cons (u v : ℕ) (r : List ℕ) :
    candidateRealTrace s (u :: v :: r) = siteEdgeTrace s u v ∪ candidateRealTrace s (v :: r) := by
  ext z
  simp only [candidateRealTrace, mem_iUnion, mem_union]
  constructor
  · rintro ⟨⟨i, hi⟩, a, ha, b, hb, hz⟩
    cases i with
    | zero => simp at ha hb; subst ha; subst hb; exact .inl hz
    | succ i => exact .inr ⟨⟨i, by simpa using hi⟩, a, by simpa using ha, b, by simpa using hb, hz⟩
  · rintro (hz | ⟨⟨i, hi⟩, a, ha, b, hb, hz⟩)
    · exact ⟨⟨0, by simp⟩, u, by simp, v, by simp, hz⟩
    · exact ⟨⟨i+1, by simpa using hi⟩, a, by simpa using ha, b, by simpa using hb, hz⟩

abbrev PathD (s : ST1.Sample (ST4.size n)) (S : Wire (ST4.size n) → Prop) (u) (ds : List (Dart (ST4.size n))) (v) :=
  (web (mp1 s)).Path S u (ds.map Sum.inl) v

theorem PathD.inv {S} {u v} {d : Dart (ST4.size n)} {ds} (h : PathD s S u (d :: ds) v) :
    V (mp1 s) d = u ∧ PathD s S (V (mp1 s) (edgeFlip _ d)) ds v ∧ u ≠ v := by
  rcases Web.Path.inv h with ⟨h, -⟩ | ⟨d', l', h1, h2, -, h3, h4, -⟩
  · simp at h
  · rw [List.map_cons, List.cons.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨h2, h3, h4⟩

/-- A path which ends at a vertex. -/
theorem list_vertex {S} {v} (z : Dart (ST4.size n)) (hz : V (mp1 s) z = v) :
    ∀ (ds : List (Dart (ST4.size n))) (u), PathD s S u ds v →
      (ds.map (cd · false) ++ [cd z false]).IsChain (siteAdjacent s) ∧
      candidateRealTrace s (ds.map (cd · false) ++ [cd z false]) = pl s '' ⋃ d ∈ ds, edge (mp1 s) d
  | [], _, _ => ⟨by simp, by simpa using real_one _⟩
  | d :: ds, u, h => by
    obtain ⟨h1, h2, h3⟩ := h.inv
    obtain ⟨i1, i2⟩ := list_vertex z hz ds _ h2
    cases ds with
    | nil =>
      have h4 : V (mp1 s) (edgeFlip _ d) = v := by
        rcases Web.Path.inv h2 with ⟨-, h⟩ | ⟨_, _, h, -⟩
        · exact h
        · simp at h
      refine ⟨by simpa using adj_vv (h4.trans hz.symm), ?_⟩
      simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, real_cons, real_one, tr_vv]
      simp
    | cons d' ds =>
      refine ⟨List.isChain_cons_cons.2 ⟨adj_vv h2.inv.1.symm, i1⟩, ?_⟩
      simp only [List.map_cons, List.cons_append] at i2 ⊢
      rw [real_cons, i2, tr_vv, ← image_union]
      simp

/-- A path to the cap point, cut in the middle of its last edge. -/
theorem list_mid {S} {v} : ∀ (ds : List (Dart (ST4.size n))) (hds : ds ≠ []) (u), PathD s S u ds v →
      (ds.map (cd · false) ++ [cd (ds.getLast hds) true]).IsChain (siteAdjacent s) ∧
      candidateRealTrace s (ds.map (cd · false) ++ [cd (ds.getLast hds) true]) =
        pl s '' {z | ∃ d ∈ ds, z ∈ half (mp1 s) d ∨ z ∈ half (mp1 s) (edgeFlip _ d) ∧ V (mp1 s) (edgeFlip _ d) ≠ v}
  | [d], hds, u, h => by
    have h4 : V (mp1 s) (edgeFlip _ d) = v := by
      rcases Web.Path.inv h.inv.2.1 with ⟨-, h⟩ | ⟨_, _, h, -⟩
      · exact h
      · simp at h
    refine ⟨by simpa using adj_vm (s := s) d, ?_⟩
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, real_cons, real_one, List.getLast_singleton, tr_vm]
    simp [h4]
  | d :: d' :: ds, hds, u, h => by
    obtain ⟨h1, h2, h3⟩ := h.inv
    obtain ⟨i1, i2⟩ := list_mid (d' :: ds) (by simp) _ h2
    have h5 : V (mp1 s) (edgeFlip _ d) ≠ v := h2.inv.2.2
    rw [List.getLast_cons (by simp)]
    refine ⟨List.isChain_cons_cons.2 ⟨adj_vv h2.inv.1.symm, i1⟩, ?_⟩
    simp only [List.map_cons, List.cons_append] at i2 ⊢
    rw [real_cons, i2, tr_vv, ← image_union]
    congr 1
    ext z
    simp only [mem_union, mem_ofPred_eq, List.mem_cons, exists_eq_or_imp]
    refine or_congr ⟨fun g => g.imp id fun g => ⟨g, h5⟩, fun g => g.imp id fun g => g.1⟩ Iff.rfl

/-- Different edges from `w` are at most `w.card`. -/
theorem length_le {L : List (Dart (ST4.size n))} {w : Finset (Dart (ST4.size n))} (h1 : L.Nodup)
    (h2 : ∀ d ∈ L, edgeFlip _ d ∉ L) (h3 : ∀ d ∈ L, d ∈ w ∨ edgeFlip _ d ∈ w) : L.length ≤ w.card := by
  rw [← List.toFinset_card_of_nodup h1]
  refine Finset.card_le_card_of_injOn (fun d => if d ∈ w then d else edgeFlip _ d) ?_ ?_
  · intro d hd
    have := h3 d (List.mem_toFinset.1 hd)
    by_cases h : d ∈ w <;> simp only [h, ite_true, ite_false]
    · exact h
    · exact this.resolve_left h
  · intro d hd e he hde
    have hd := List.mem_toFinset.1 hd
    have he := List.mem_toFinset.1 he
    by_cases h : d ∈ w <;> by_cases h' : e ∈ w <;> simp only [h, h', ite_true, ite_false] at hde
    · exact hde
    · exact (h2 e he (hde ▸ hd)).elim
    · exact (h2 d hd (hde ▸ he)).elim
    · exact (edgeFlip _).injective hde

end Lists

/-! ### The candidate -/

def plH {n : ℕ} (s : ST1.Sample (ST4.size n)) : FlagSphere (mp1 s).1.val ≃ₜ ST1.Sphere :=
  have := P266.flagSphere_sphere (mp1 s).1
  (P266.uniformization_eq (mp1 s).1).choose |> fun f => (P266.normed f s.2)

theorem plH_eq {n : ℕ} (s : ST1.Sample (ST4.size n)) (x) : plH s x = pl s x :=
  ((P266.uniformization_eq (mp1 s).1).choose_spec s.2 x).symm

theorem sphere_like : SphereLike ST1.Sphere := F06.sphereLike_of_homeomorph sphereEquiv F06.sphereLike_sphere

/-- Rational points of the triangle are dense. -/
theorem rat_dense {U : Set Triangle} (hU : IsOpen U) {p : Triangle} (hp : p ∈ U) :
    ∃ a b : ℚ, triangleFrom ((a:ℝ), (b:ℝ)) ∈ U := by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hU p hp
  have key : ∀ x : ℝ, 0 ≤ x → ∃ a : ℚ, (0:ℝ) ≤ a ∧ (a:ℝ) ≤ x ∧ x - ε < a := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact ⟨0, by simp, by simp, by simpa using hε⟩
    · obtain ⟨a, h1, h2⟩ := exists_rat_btwn (max_lt hx (by linarith : x - ε < x))
      exact ⟨a, (le_max_left _ _).trans h1.le, h2.le, (le_max_right _ _).trans_lt h1⟩
  obtain ⟨h1, h2, h3⟩ := p.2
  obtain ⟨a, a1, a2, a3⟩ := key _ h1
  obtain ⟨b, b1, b2, b3⟩ := key _ h2
  have hm : ((a:ℝ), (b:ℝ)) ∈ triangleSet := ⟨a1, b1, by simp only; linarith⟩
  refine ⟨a, b, hb ?_⟩
  unfold triangleFrom; rw [dite_eq_left hm, Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq]
  refine max_lt ?_ ?_ <;> rw [Real.dist_eq, abs_lt] <;> constructor <;> simp only <;> linarith

section Finish
variable {p : ℕ} {D : S03.Disk p} {red : Bool} (J : JoinedDisk p D)

/-- **A separating cycle with a vertex list is a candidate.** `C` is the cycle, `R` its part in the disk. -/
theorem finish {S : Wire (ST4.size J.index) → Prop} {e : Wire (ST4.size J.index)} {l : List (Wire (ST4.size J.index))}
    (hP : (web (mp1 J.sample)).Path S ((web (mp1 J.sample)).org ((web (mp1 J.sample)).flip e)) l
      ((web (mp1 J.sample)).org e)) (hfl : ∀ d ∈ l, d ≠ (web (mp1 J.sample)).flip e)
    {C R N F G : Set (FlagSphere (mp1 J.sample).1.val)} (hC : (web (mp1 J.sample)).arc e ∪ (web (mp1 J.sample)).un l = C)
    {x y} (hx : x ∈ N) (hy : y ∈ F) (hN : IsPreconnected N) (hFG : IsPreconnected (F ∪ G)) (hNC : Disjoint N C)
    (hFC : Disjoint (F ∪ G) C) (hsep : ¬ Off C x y) (vs : List ℕ) (circ : Bool) (h2 : 2 ≤ vs.length)
    (hch : vs.IsChain (siteAdjacent J.sample))
    (hnod : if circ then vs.dropLast.Nodup ∧ vs.head? = vs.getLast? else vs.Nodup)
    (hR : candidateRealTrace J.sample vs = pl J.sample '' R) (hRK : R ⊆ (Coloured.interiorAt red J).cell) (hRC : R ⊆ C)
    (hCK : C ∩ (Coloured.interiorAt red J).cell ⊆ R) (hcirc : circ = true → C ⊆ R) :
    ∃ j : ℕ, let g := Coloured.geometryOf J red 1 (fun _ => false)
      let q := g.candidates j
      S19.ValidSeparator g q ∧ S19.separatorCost q = ((vs.length - 1 : ℕ) : ℝ) ∧
      J.place '' N ⊆ q.side ∧ Disjoint (J.place '' (F ∪ G)) (closure q.side) ∧ J.place ⁻¹' q.realTrace = R := by
  obtain ⟨c1, c2, c3⟩ := poly_cycle hP hfl ST1.sphereZero
  set w := (e :: l).flatMap st with hw
  set γ := polygonalCurve J.sample ST1.sphereZero w with hγ
  rw [hC] at c3
  have hscc : IsSCC (pl J.sample '' C) := c3 ▸ scc_of_curve γ c1 c2
  have hxC : pl J.sample x ∉ pl J.sample '' C := by
    rintro ⟨z, hz, hz'⟩; exact disjoint_left.1 hNC hx (pl_inj hz' ▸ hz)
  obtain ⟨f1, f2, f3, f4⟩ := side_facts sphere_like hscc hxC
  set Sd := connectedComponentIn (pl J.sample '' C)ᶜ (pl J.sample x) with hSd
  have hcont : Continuous (pl J.sample) := (funext (plH_eq J.sample) : ⇑(plH J.sample) = _) ▸ (plH J.sample).continuous
  -- a rational point of the side
  obtain ⟨k, a, b, hab⟩ : ∃ (k : ℕ) (a b : ℚ), flagLinePoint J.sample (k, (a, b), (a, b)) 0 ∈ Sd := by
    obtain ⟨⟨t, q⟩, hq⟩ := Quotient.exists_rep x
    have hq : pt (mp1 J.sample) t q = x := hq
    have ho : IsOpen ((fun q => pl J.sample (pt (mp1 J.sample) t q)) ⁻¹' Sd) :=
      f1.preimage (hcont.comp (P84.inclusion_continuous _ t))
    obtain ⟨a, b, h⟩ := rat_dense ho (p := q) (by
      change pl J.sample _ ∈ Sd
      rw [hq]; exact mem_connectedComponentIn hxC)
    refine ⟨flagNumber t, a, b, ?_⟩
    unfold flagLinePoint
    simp only [numbered_flagNumber]
    simpa [lineTriangle] using h
  let q : SeparatorCode := (vs, w, (k, (a, b)), circ, (false, 0), (false, 0))
  refine ⟨Encodable.encode q, ?_⟩
  have hq : separatorCode (Encodable.encode q) = q := by simp [separatorCode]
  have hside : connectedComponentIn (range γ)ᶜ (flagLinePoint J.sample (k, (a, b), (a, b)) 0) = Sd := by
    rw [c3]; exact (connectedComponentIn_eq hab).symm
  have hcand : (Coloured.geometryOf J red 1 (fun _ => false)).candidates (Encodable.encode q) =
      { vertices := vs, boundary := γ, realTrace := candidateRealTrace J.sample vs,
        capTrace := if circ then ∅ else range γ \ candidateRealTrace J.sample vs, side := Sd,
        capEnds := (⟨.left, 0⟩, ⟨.left, 0⟩), circuit := circ } := by
    change separatorCandidate J.sample _ = _
    unfold separatorCandidate
    simp only [hq, q, ← hγ, hside]
    rfl
  simp only [hcand]
  have hRr : range γ ⊇ candidateRealTrace J.sample vs := by rw [c3, hR]; exact image_mono hRC
  refine ⟨⟨h2, hch, hnod, ?_, ?_, c1, c2, ?_, ?_, ?_, f1, f2, f3.trans c3.symm⟩, rfl, ?_, ?_, ?_⟩
  · rfl
  · change candidateRealTrace J.sample vs ⊆ J.place '' _
    rw [hR]; exact image_mono hRK
  · change range γ = _
    by_cases hc : circ = true
    · simp only [hc, ite_true, union_empty]
      refine hRr.antisymm' ?_
      rw [c3, hR]; exact image_mono (hcirc hc)
    · simp only [hc, ite_false, Bool.false_eq_true]
      rw [union_sdiff_self, union_eq_right.2 hRr]
  · by_cases hc : circ = true
    · simp only [hc, ite_true, empty_sdiff, empty_inter]
    · simp only [hc, ite_false, Bool.false_eq_true]
      rw [eq_empty_iff_forall_notMem]
      rintro z ⟨⟨⟨hz, hz'⟩, -⟩, ⟨u, hu, rfl⟩⟩
      rw [c3] at hz
      obtain ⟨u', hu', he⟩ := hz
      obtain rfl := pl_inj (s := J.sample) he
      exact hz' (hR ▸ mem_image_of_mem _ (hCK ⟨hu', hu⟩))
  · by_cases hc : circ = true
    · simp only [hc, ite_true]
    · simp only [hc, ite_false, Bool.false_eq_true]
  · have : IsPreconnected (pl J.sample '' N) := hN.image _ hcont.continuousOn
    exact this.subset_connectedComponentIn (mem_image_of_mem _ hx) (by
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
      exact disjoint_left.1 hNC hz (pl_inj he ▸ hz'))
  · have hav : pl J.sample '' (F ∪ G) ⊆ (pl J.sample '' C)ᶜ := by
      rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', he⟩
      exact disjoint_left.1 hFC hz (pl_inj he ▸ hz')
    rw [f4, disjoint_union_right]
    refine ⟨disjoint_left.2 fun z hz hz' => hsep ?_, disjoint_left.2 fun z hz => hav hz⟩
    have h3 : pl J.sample '' (F ∪ G) ⊆ Sd := by
      rw [hSd, connectedComponentIn_eq hz']
      exact (hFG.image _ hcont.continuousOn).subset_connectedComponentIn hz hav
    have h4 : Off (plH J.sample '' C) (plH J.sample x) (plH J.sample y) := by
      rw [funext (plH_eq J.sample)]
      exact h3 (mem_image_of_mem _ (.inl hy))
    have h5 := F06.off_homeomorph (plH J.sample).symm h4
    simpa only [image_image, Homeomorph.symm_apply_apply, image_id'] using h5
  · change pl J.sample ⁻¹' _ = R
    rw [hR]; exact preimage_image_eq _ pl_inj

end Finish
end CriticalFK.P1486
