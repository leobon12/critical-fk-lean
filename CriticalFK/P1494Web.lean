import CriticalFK.P1486Code

/-! P1494: the web of ALL sides of flags (vertices, middles of edges and face centres are the points), and the
candidate of the enumeration which draws a simple cycle of it. Uses the abstract webs and polygons of P1486. -/
noncomputable section
open Set Function Topology MoT.Top.Moore
open scoped Classical
namespace CriticalFK.P1494
open ST1 S03 I01 P490 P1285 P1287 P1486

/-- The two corners of the side opposite to `i`. -/
def lo (i : Fin 3) : Fin 3 := if i = 0 then 1 else 0
def hi (i : Fin 3) : Fin 3 := if i = 2 then 1 else 2
theorem lo_ne (i) : i ≠ lo i := by fin_cases i <;> decide
theorem hi_ne (i) : i ≠ hi i := by fin_cases i <;> decide
theorem lo_hi (i) : lo i ≠ hi i := by fin_cases i <;> decide
theorem lo_or {i k : Fin 3} (h : k ≠ i) : k = lo i ∨ k = hi i := by revert h; fin_cases i <;> fin_cases k <;> decide

theorem bary_c (i j : Fin 3) : barycentric (triangleCorner i) j = if i = j then 1 else 0 := bary_corner i j
theorem corner_of_two {p : Triangle} {i j : Fin 3} (hij : i ≠ j) (hi : barycentric p i = 0) (hj : barycentric p j = 0) :
    ∃ k, k ≠ i ∧ k ≠ j ∧ p = triangleCorner k := by
  have hs := bary_sum p
  fin_cases i <;> fin_cases j <;> simp at hij hi hj
  · exact ⟨2, by decide, by decide, eq_c2 hj (by have := b2 p; rw [← this]; linarith)⟩
  · exact ⟨1, by decide, by decide, eq_c1 (by have := b1 p; rw [← this]; linarith) hj⟩
  · exact ⟨2, by decide, by decide, eq_c2 hi (by have := b2 p; rw [← this]; linarith)⟩
  · exact ⟨0, by decide, by decide, eq_c0 hi hj⟩
  · exact ⟨1, by decide, by decide, eq_c1 (by have := b1 p; rw [← this]; linarith) hi⟩
  · exact ⟨0, by decide, by decide, eq_c0 hj hi⟩

/-- A side of the triangle as a line. -/
theorem side_line {i j k : Fin 3} (hij : i ≠ j) (hik : k ≠ i) (hjk : k ≠ j) :
    range (fun t : unitInterval => lineTriangle (rc i) (rc j) t) = {p : Triangle | barycentric p k = 0} := by
  ext p; constructor
  · rintro ⟨u, rfl⟩; exact line_side hik hjk u
  · intro hp
    have hp : barycentric p k = 0 := hp
    have hs := bary_sum p
    have hij' : barycentric p i + barycentric p j = 1 := by
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk hp ⊢ <;> linarith
    have hu : barycentric p j ∈ Icc (0:ℝ) 1 := ⟨bary_nonneg p j, by linarith [bary_nonneg p i]⟩
    refine ⟨⟨_, hu⟩, Subtype.ext ?_⟩
    simp only
    rw [line_exact i j hu]
    refine Prod.ext ?_ ?_ <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [rc, b0, b1, b2] at hij hik hjk hp hij' ⊢ <;> linarith

theorem line_inj {i j : Fin 3} (hij : i ≠ j) : Injective (fun t : unitInterval => lineTriangle (rc i) (rc j) t) := by
  intro u v h
  have h1 := congrArg Subtype.val h
  simp only at h1
  rw [line_exact i j u.2, line_exact i j v.2, Prod.mk.injEq] at h1
  refine Subtype.ext ?_
  fin_cases i <;> fin_cases j <;> simp [rc] at hij h1 <;> linarith

theorem line_cont (i j : Fin 3) : Continuous (fun t : unitInterval => lineTriangle (rc i) (rc j) t) := by
  refine Continuous.subtype_mk (f := fun t : unitInterval => ((1-(t:ℝ))*((rc i).1:ℝ)+t*((rc j).1:ℝ),
    (1-(t:ℝ))*((rc i).2:ℝ)+t*((rc j).2:ℝ))) (by fun_prop) (fun t => ?_) |>.congr fun t => ?_
  · rw [← line_exact i j t.2]; exact (lineTriangle _ _ _).2
  · exact Subtype.ext (line_exact i j t.2).symm

section Web
variable {n : ℕ+} (M : Decorated n)

/-- The side opposite to corner `i` in the flag `(d, false)`. -/
def sd (d : Dart n) (i : Fin 3) : Set (FlagSphere M.1.val) := pt M (d, false) '' {p | barycentric p i = 0}

/-- The flag with bit `false` on the same side. -/
def nf (i : Fin 3) (t : Flag n) : Dart n := if t.2 then (across M.1.val i t).1 else t.1

theorem nf_across (i : Fin 3) (t : Flag n) : nf M i (across M.1.val i t) = nf M i t := by
  have h1 := P70.across_bit M.1.val i t
  have h2 := P70.across_involutive M.1.val i t
  unfold nf
  rw [h1, h2]
  cases t.2 <;> simp

theorem nf_pt (i : Fin 3) (t : Flag n) {p : Triangle} (hp : barycentric p i = 0) :
    pt M (nf M i t, false) p = pt M t p := by
  unfold nf
  cases h : t.2
  · have : ((t.1, false) : Flag n) = t := by rw [← h]
    simp [this]
  · have h1 := P70.across_bit M.1.val i t
    have : ((across M.1.val i t).1, false) = across M.1.val i t := by rw [h] at h1; exact Prod.ext rfl h1.symm
    simp only [ite_true, this]
    exact glue_eq M t i hp

theorem side_nf (i : Fin 3) (t : Flag n) : pt M t '' {p | barycentric p i = 0} = sd M (nf M i t) i :=
  image_congr fun _ hp => (nf_pt M i t hp).symm

/-- A point inside a side knows it. -/
theorem nf_eq {t u : Flag n} {p q : Triangle} {i : Fin 3} (h : pt M t p = pt M u q)
    (h0 : ∀ j ≠ i, barycentric p j ≠ 0) : nf M i t = nf M i u := by
  refine chain_inv M (nf M i) h fun s j hj => ?_
  by_cases hji : j = i
  · subst hji; exact nf_across M j s
  · exact (h0 j hji hj).elim

theorem side_arc (t : Flag n) (i : Fin 3) :
    IsArc (pt M t '' {p | barycentric p i = 0}) (pt M t (triangleCorner (lo i))) (pt M t (triangleCorner (hi i))) := by
  refine ⟨fun s => pt M t (lineTriangle (rc (lo i)) (rc (hi i)) s),
    (P84.inclusion_continuous M.1.val t).comp (line_cont _ _), (pt_inj M t).comp (line_inj (lo_hi i)), ?_, ?_, ?_⟩
  · simp only [Icc.coe_zero, line_zero]
  · simp only [Icc.coe_one, line_one]
  · rw [← side_line (lo_hi i) (lo_ne i) (hi_ne i), ← range_comp]; rfl

theorem corner_side (t : Flag n) {i k : Fin 3} (h : k ≠ i) : pt M t (triangleCorner k) ∈ pt M t '' {p | barycentric p i = 0} :=
  ⟨_, by rw [mem_ofPred_eq, bary_c, ite_eq_right h], rfl⟩

abbrev Wr (n : ℕ+) := Dart n × Fin 3 × Bool
def cn (a : Wr n) : Fin 3 := if a.2.2 then hi a.2.1 else lo a.2.1
theorem cn_ne (a : Wr n) : cn a ≠ a.2.1 := by unfold cn; split_ifs; exacts [(hi_ne _).symm, (lo_ne _).symm]

/-- The web of all sides. -/
def net : Web (FlagSphere M.1.val) (Wr n) where
  flip a := (a.1, a.2.1, !a.2.2)
  org a := pt M (a.1, false) (triangleCorner (cn a))
  arc a := sd M a.1 a.2.1
  flip_flip a := by simp
  flip_ne a := by obtain ⟨a, i, b⟩ := a; simp
  arc_flip a := rfl
  closed a := segment_closed M _ _
  conn a := segment_conn M _ _
  org_mem a := corner_side M _ (cn_ne a)
  off a _ x y hx hy := MoT.Pf.S01_M4.SphereLike.arc_off (sphereLike M) (side_arc M _ _) hx hy
  meet := by
    rintro ⟨a, i, b⟩ ⟨a', i', b'⟩ h1 h2 z ⟨⟨p, hp, rfl⟩, ⟨q, hq, he⟩⟩
    obtain rfl := P1742.share_bary M he
    have key : ∀ k, k ≠ i → q = triangleCorner k → pt M (a, false) q ∈ ({pt M (a, false) (triangleCorner (cn (a, i, b))),
        pt M (a, false) (triangleCorner (cn (a, i, !b)))} : Set _) := by
      rintro k hk rfl
      rcases lo_or hk with rfl | rfl <;> cases b
      · exact .inl rfl
      · exact .inr rfl
      · exact .inr rfl
      · exact .inl rfl
    by_cases hii : i = i'
    · subst hii
      by_cases hc : ∀ j ≠ i, barycentric q j ≠ 0
      · have := nf_eq M he hc
        simp only [nf, Bool.false_eq_true, ite_false] at this
        subst this
        cases b <;> cases b' <;> simp at h1 h2
      · push Not at hc
        obtain ⟨j, hj, hj0⟩ := hc
        obtain ⟨k, hk, -, hk'⟩ := corner_of_two hj.symm hp hj0
        exact key k hk hk'
    · obtain ⟨k, hk, -, hk'⟩ := corner_of_two hii hp hq
      exact key k hk hk'

end Web

section Poly
variable {n : ℕ} {s : ST1.Sample (ST4.size n)}

def lnW (a : Wr (ST4.size n)) : FlagLine := ln (a.1, false) (cn a) (cn ((a.1, a.2.1, !a.2.2) : Wr (ST4.size n)))

theorem cn_flip (a : Wr (ST4.size n)) : cn a ≠ cn ((a.1, a.2.1, !a.2.2) : Wr (ST4.size n)) := by
  obtain ⟨a, i, b⟩ := a
  cases b
  · exact lo_hi i
  · exact (lo_hi i).symm

theorem lnW_tr (a : Wr (ST4.size n)) : flagLinePoint s (lnW a) 0 = pl s ((net (mp1 s)).org a) ∧
    flagLinePoint s (lnW a) 1 = pl s ((net (mp1 s)).org ((net (mp1 s)).flip a)) :=
  ⟨ln_zero s _ _ _, ln_one s _ _ _⟩

theorem path_tr {S : Wr (ST4.size n) → Prop} {u v} {l : List (Wr (ST4.size n))} (h : (net (mp1 s)).Path S u l v) :
    Tr s (pl s u) (l.map lnW) (pl s v) := by
  induction h with
  | nil => exact rfl
  | cons d l v _ _ _ _ ih => exact ⟨(lnW_tr d).1, by rw [(lnW_tr d).2]; exact ih⟩

theorem lnW_half (a : Wr (ST4.size n)) {t : ℝ} (ht : t ∈ Ico (0:ℝ) 1) : ∃ z ∈ (net (mp1 s)).arc a,
    flagLinePoint s (lnW a) t = pl s z ∧ (z ∈ ({(net (mp1 s)).org a, (net (mp1 s)).org ((net (mp1 s)).flip a)} : Set _) →
      z = (net (mp1 s)).org a) := by
  refine ⟨_, ⟨_, line_side (cn_ne a).symm (cn_ne ((net (mp1 s)).flip a)).symm t, rfl⟩, ln_point s _ _ _ _, ?_⟩
  rintro (h | h)
  · exact h
  · have h1 := P1742.share_bary (mp1 s) h
    rw [← line_one (cn a)] at h1
    have := @line_inj _ _ (cn_flip a) ⟨t, ht.1, ht.2.le⟩ 1 h1
    have := congrArg Subtype.val this
    simp only [Icc.coe_one] at this
    exact absurd this ht.2.ne

theorem lnW_image (a : Wr (ST4.size n)) : flagLinePoint s (lnW a) '' Icc 0 1 = pl s '' (net (mp1 s)).arc a :=
  ln_image _ (cn_flip a) (cn_ne a).symm (cn_ne ((net (mp1 s)).flip a)).symm

/-- **The polygon of a cycle** is closed, injective, and draws the cycle. -/
theorem poly_cycle {S : Wr (ST4.size n) → Prop} {e : Wr (ST4.size n)} {l : List (Wr (ST4.size n))}
    (h : (net (mp1 s)).Path S ((net (mp1 s)).org ((net (mp1 s)).flip e)) l ((net (mp1 s)).org e))
    (h1 : (net (mp1 s)).flip e ∉ l) (b : ST1.Sphere) :
    let γ := polygonalCurve s b ((e :: l).map lnW)
    γ 0 = γ 1 ∧ InjOn γ {t | (t:ℝ) < 1} ∧ range γ = pl s '' ((net (mp1 s)).arc e ∪ (net (mp1 s)).un l) := by
  have hw : (e :: l).map lnW ≠ ([] : PolygonalCode) := by simp
  have ht : Tr s (pl s ((net (mp1 s)).org e)) ((e :: l).map lnW) (pl s ((net (mp1 s)).org e)) :=
    ⟨(lnW_tr e).1, by rw [(lnW_tr e).2]; exact path_tr h⟩
  have hv : PolygonalCode.Valid ((e :: l).map lnW) s := by
    refine ⟨fun a ha => ?_, ht.link⟩
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 ha
    exact ⟨flagNumber_lt _, rc_mem _, rc_mem _⟩
  have hcont : Continuous fun t : unitInterval => polygonalPoint s b ((e :: l).map lnW) t :=
    (polygonalPoint_continuous s b hv).comp continuous_subtype_val
  have hγ : ∀ t, polygonalCurve s b ((e :: l).map lnW) t = polygonalPoint s b ((e :: l).map lnW) t := by
    intro t; unfold polygonalCurve; rw [dite_eq_left hcont]; rfl
  have hpair : (e :: l).Pairwise fun a d =>
      Disjoint (flagLinePoint s (lnW a) '' Ico 0 1) (flagLinePoint s (lnW d) '' Ico 0 1) := by
    have hnod : ((e :: l).map (net (mp1 s)).org).Nodup := by
      rw [List.map_cons, List.nodup_cons]; exact ⟨h.nodup.2, h.nodup.1⟩
    have hp : (e :: l).Pairwise fun a d => (net (mp1 s)).org a ≠ (net (mp1 s)).org d := List.pairwise_map.1 hnod
    refine hp.imp_of_mem ?_
    intro a d ha hd had
    have hne : d ≠ a := by rintro rfl; exact had rfl
    have hnf : d ≠ (net (mp1 s)).flip a := by
      rintro rfl
      rcases List.mem_cons.1 ha with rfl | ha <;> rcases List.mem_cons.1 hd with hd | hd
      · exact (net (mp1 s)).flip_ne _ hd
      · exact h1 hd
      · exact h1 (by rw [← hd, (net (mp1 s)).flip_flip]; exact ha)
      · exact h.no_flip a ha hd
    rw [disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, hut⟩
    obtain ⟨z, hz, h2, h3⟩ := lnW_half (s := s) a ht
    obtain ⟨z', hz', h4, h5⟩ := lnW_half (s := s) d hu
    obtain rfl : z' = z := pl_inj (h4.symm.trans (hut.trans h2))
    exact had ((h3 ((net (mp1 s)).meet a d hne hnf ⟨hz, hz'⟩)).symm.trans
      (h5 ((net (mp1 s)).meet' a d hne hnf ⟨hz, hz'⟩)))
  refine ⟨?_, ?_, ?_⟩
  · rw [hγ, hγ]
    change polygonalPoint s b _ 0 = polygonalPoint s b _ 1
    rw [poly_zero s hw, poly_one s hw, ht.first hw, ht.last hw]
  · refine InjOn.congr (poly_inj hw hv.2 ?_ (List.pairwise_map.2 hpair) b) fun t _ => (hγ t).symm
    intro a ha
    obtain ⟨d, -, rfl⟩ := List.mem_map.1 ha
    exact (ln_inj _ (cn_flip d)).mono Ico_subset_Icc_self
  · rw [show range (polygonalCurve s b ((e :: l).map lnW)) =
      range (fun t : unitInterval => polygonalPoint s b ((e :: l).map lnW) t) from congrArg range (funext hγ),
      poly_range hw hv.2]
    ext z
    simp only [mem_iUnion, List.mem_map, exists_prop, exists_exists_and_eq_and, lnW_image]
    constructor
    · rintro ⟨d, hd, y, hy, rfl⟩
      refine ⟨y, ?_, rfl⟩
      rcases List.mem_cons.1 hd with rfl | hd
      · exact .inl hy
      · exact .inr ((net (mp1 s)).mem_un.2 ⟨d, hd, hy⟩)
    · rintro ⟨y, hy | hy, rfl⟩
      · exact ⟨e, by simp, y, hy, rfl⟩
      · obtain ⟨d, hd, hy⟩ := (net (mp1 s)).mem_un.1 hy
        exact ⟨d, by simp [hd], y, hy, rfl⟩

end Poly

section Finish
variable {p : ℕ} {D : S03.Disk p} (red : Bool) (J : JoinedDisk p D)

/-- **A cycle with a vertex list is a candidate.** `C` is the cycle, `R` its part in the disk. -/
theorem finish (coins : ℕ → Bool) {S : Wr (ST4.size J.index) → Prop} {e : Wr (ST4.size J.index)}
    {l : List (Wr (ST4.size J.index))} (hP : (net (mp1 J.sample)).Path S
      ((net (mp1 J.sample)).org ((net (mp1 J.sample)).flip e)) l ((net (mp1 J.sample)).org e))
    (hfl : (net (mp1 J.sample)).flip e ∉ l)
    {C R : Set (FlagSphere (mp1 J.sample).1.val)} (hC : (net (mp1 J.sample)).arc e ∪ (net (mp1 J.sample)).un l = C)
    {x} (hx : x ∉ C) (vs : List ℕ) (circ : Bool) (h2 : 2 ≤ vs.length)
    (hch : vs.IsChain (siteAdjacent J.sample))
    (hnod : if circ then vs.dropLast.Nodup ∧ vs.head? = vs.getLast? else vs.Nodup)
    (hR : candidateRealTrace J.sample vs = J.place '' R) (hRK : R ⊆ (Coloured.interiorAt red J).cell) (hRC : R ⊆ C)
    (hCK : C ∩ (Coloured.interiorAt red J).cell ⊆ R) (hcirc : circ = true → C ⊆ R) :
    ∃ j : ℕ, let g := Coloured.geometryOf J red 1 coins
      let q := g.candidates j
      S19.ValidSeparator g q ∧ q.vertices = vs ∧ range q.boundary = J.place '' C ∧ IsSCC (J.place '' C) ∧
      q.side = connectedComponentIn (J.place '' C)ᶜ (J.place x) := by
  obtain ⟨c1, c2, c3⟩ := poly_cycle hP hfl ST1.sphereZero
  set w := (e :: l).map lnW with hw
  set γ := polygonalCurve J.sample ST1.sphereZero w with hγ
  rw [hC] at c3
  have hscc : IsSCC (pl J.sample '' C) := c3 ▸ scc_of_curve γ c1 c2
  have hxC : pl J.sample x ∉ pl J.sample '' C := by
    rintro ⟨z, hz, hz'⟩; exact hx (pl_inj hz' ▸ hz)
  obtain ⟨f1, f2, f3, f4⟩ := side_facts sphere_like hscc hxC
  set Sd := connectedComponentIn (pl J.sample '' C)ᶜ (pl J.sample x) with hSd
  have hcont : Continuous (pl J.sample) := (funext (plH_eq J.sample) : ⇑(plH J.sample) = _) ▸ (plH J.sample).continuous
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
  have hcand : (Coloured.geometryOf J red 1 coins).candidates (Encodable.encode q) =
      { vertices := vs, boundary := γ, realTrace := candidateRealTrace J.sample vs,
        capTrace := if circ then ∅ else range γ \ candidateRealTrace J.sample vs, side := Sd,
        capEnds := (⟨.left, 0⟩, ⟨.left, 0⟩), circuit := circ } := by
    change separatorCandidate J.sample _ = _
    unfold separatorCandidate
    simp only [hq, q, ← hγ, hside]
    rfl
  simp only [hcand]
  have hRr : range γ ⊇ candidateRealTrace J.sample vs := by rw [c3, hR]; exact image_mono hRC
  refine ⟨⟨h2, hch, hnod, ?_, ?_, c1, c2, ?_, ?_, ?_, f1, f2, f3.trans c3.symm⟩, trivial, c3, hscc, rfl⟩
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

end Finish
end CriticalFK.P1494
