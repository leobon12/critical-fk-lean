import CriticalFK.P1742Near
import CriticalFK.P1257RedSphere

/-! P1742: distances in the joined sphere of a disk against distances in an original sphere which
contains the same disk. Blue rim: primal distances do not grow; red rim: `P1257.sphere_le_red`. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1742
open ST1 S03 I01 P490 P1257

section Whole
variable {n : ℕ+} (M : Decorated n)

theorem blue_flag (t : ST1.Flag n) : pt M t (triangleCorner 0) = bluePoint M t.1 := P368.V_eq _ t

/-- The base of a triangle with an open edge joins its two primal vertices. -/
theorem open_base {q : TutteTriangle M} {d : Dart n} (hq : triangleFlag M q = (d, false)) :
    sideOrigin M (tutteFlip M (.inr q)) = bluePoint M d ∧
      sideOrigin M (.inr q) = bluePoint M (edgeFlip n d) := by
  have hf := P70.triangleFlag_first M q
  rw [hq, first_iff] at hf
  have ho : d.1 ∈ M.2 := hf.1 rfl
  constructor
  · rw [← origin_end]
    change pt M (triangleFlag M q) (triangleCorner (cr (triangleFlag M q).2)) = _
    rw [hq]; exact blue_flag M _
  · rw [origin_inr, hq]
    have : seam M (d, false) = (edgeFlip n d, true) := by simp [seam, ho, across]
    rw [this]; exact blue_flag M _

theorem red_corner {x : TutteSide M} (h : P70.sideColor M x = false) :
    ∃ t, sideOrigin M x = pt M t (triangleCorner 2) := by
  rcases x with t | q
  · have h : t.2 = true := by simpa [P70.sideColor] using h
    exact ⟨t, by rw [origin_inl, h]; rfl⟩
  · have h : (triangleFlag M q).2 = true := by simpa [P70.sideColor] using h
    exact ⟨_, by rw [origin_inr, h]; rfl⟩

theorem blue_corner {x : TutteSide M} (h : P70.sideColor M x = true) :
    ∃ d, sideOrigin M x = bluePoint M d := by
  rcases x with t | q
  · have h : t.2 = false := by simpa [P70.sideColor] using h
    exact ⟨t.1, by rw [origin_inl, h]; exact blue_flag M t⟩
  · have h : (triangleFlag M q).2 = false := by simpa [P70.sideColor] using h
    exact ⟨_, by rw [origin_inr, h]; exact blue_flag M _⟩

theorem blue_ne_red (d : Dart n) (t : ST1.Flag n) : bluePoint M d ≠ pt M t (triangleCorner 2) := by
  intro h
  have := (P266.corner_eq_iff M.1.val ((d, false), 0) (t, 2)).1 h
  simp [P266.label] at this
end Whole

section Disk
variable {p : ℕ} {D : S03.Disk p} {red : Bool} {J : JoinedDisk p D} {n : ℕ+} {N : Decorated n}
  {v : DiskDart D → TutteSide N} {s : ST1.Flag n}

/-- One primal vertex, in the joined sphere and in the original one. -/
def Twin (J : JoinedDisk p D) (v : DiskDart D → TutteSide N) (d : Dart (ST4.size J.index)) (e : Dart n) : Prop :=
  ∃ a, sideOrigin (mp J) (inn J a) = bluePoint (mp J) d ∧ sideOrigin N (v a) = bluePoint N e

theorem crossed_iff (h : Coloured.ExactAt red J)
    (g : P506.DiskGeometry (⟨⟨p, D⟩, v, s, !red⟩ : EmbeddedDisk N)) (a : DiskDart D) :
    (∃ t, inn J a = .inl t) ↔ ∃ t, v a = .inl t := ((geo h).crossed a).symm.trans (g.crossed a)

/-- The base of a triangle in both spheres; its first flags have the same colour. -/
theorem base_twin (h : Coloured.ExactAt red J)
    (g : P506.DiskGeometry (⟨⟨p, D⟩, v, s, !red⟩ : EmbeddedDisk N)) {c : DiskDart D}
    {q : TutteTriangle (mp J)} (hc : inn J c = .inr q) :
    ∃ q', v c = .inr q' ∧ (triangleFlag N q').2 = (triangleFlag (mp J) q).2 := by
  have h1 := color_eq h g c
  rcases hv : v c with t | q'
  · obtain ⟨u, hu⟩ := (crossed_iff h g c).2 ⟨t, hv⟩
    rw [hc] at hu; cases hu
  · rw [hc, hv] at h1
    exact ⟨q', rfl, (by simpa [P70.sideColor] using h1.symm)⟩

/-- The apex of a triangle with a closed edge. -/
theorem apex_twin (h : Coloured.ExactAt red J)
    (g : P506.DiskGeometry (⟨⟨p, D⟩, v, s, !red⟩ : EmbeddedDisk N)) {c : DiskDart D}
    {q : TutteTriangle (mp J)} {q' : TutteTriangle N} (hc : inn J c = .inr q) (hv : v c = .inr q')
    {d : Dart (ST4.size J.index)} {e : Dart n} (hd : triangleFlag (mp J) q = (d, true))
    (he : triangleFlag N q' = (e, true)) (hcap : bluePoint (mp J) d ≠ cap J) : Twin J v d e := by
  have hn : ∀ i < p, boundaryDart D i ≠ some c := by
    intro i _ hi
    have h1 : P70.sideColor (mp J) (inn J c) = !red := P1284.geometry_rim (geo h) (a := c) ⟨i, hi⟩
    rw [hc] at h1
    have h2 : red = true := by simpa [P70.sideColor, hd] using h1.symm
    subst h2
    rcases P1257.Initial.darts_next (D := ⟨p, D⟩) h (darts_inn (J := J) c) with ⟨j, -, h3⟩ | ⟨h3, -⟩
    · rw [hc] at h3
      change J.darts (.inl (triangleFlag (mp J) q)) = _ at h3
      have h4 := ring_cap h (t := triangleFlag (mp J) q) ⟨_, h3⟩
      rw [hd] at h4
      exact hcap ((blue_flag (mp J) _).symm.trans h4)
    · exact h3 ⟨i, hi⟩
  have e1 : inn J (diskNext D c) = .inl (d, true) := by
    refine ((geo h).next c hn).trans ?_
    change tutteNext (mp J) (inn J c) = _
    rw [hc, ← hd]; rfl
  have e2 : v (diskNext D c) = .inl (e, true) := by
    refine (g.next c hn).trans ?_
    change tutteNext N (v c) = _
    rw [hv, ← he]; rfl
  refine ⟨diskFlip D (diskNext D c), ?_, ?_⟩
  · rw [← inn_flip h, e1, flip_origin]; exact blue_flag (mp J) _
  · have : v (diskFlip D (diskNext D c)) = tutteFlip N (v (diskNext D c)) := g.flip _
    rw [this, e2, flip_origin]; exact blue_flag N _

/-- **A primal edge of the joined sphere away from the cap point is a primal edge of the original one.** -/
theorem primal (h : Coloured.ExactAt red J)
    (g : P506.DiskGeometry (⟨⟨p, D⟩, v, s, !red⟩ : EmbeddedDisk N)) {d : Dart (ST4.size J.index)}
    (h1 : bluePoint (mp J) d ≠ cap J) (h2 : bluePoint (mp J) (edgeFlip _ d) ≠ cap J) :
    ∃ e, Twin J v d e ∧ Twin J v (edgeFlip _ d) (edgeFlip n e) := by
  by_cases ho : d.1 ∈ (mp J).2
  · have hf := P70.triangleFlag_of_first (mp J) (d, false) ((first_iff _ _).2 (iff_of_true rfl ho))
    obtain ⟨c, hc⟩ := base_in h (triangleOf (mp J) (d, false))
    obtain ⟨q', hv, hb⟩ := base_twin h g hc
    rw [hf] at hb
    have hq : triangleFlag N q' = ((triangleFlag N q').1, false) := Prod.ext rfl hb
    have a1 := open_base (mp J) hf
    have a2 := open_base N hq
    refine ⟨(triangleFlag N q').1, ⟨diskFlip D c, ?_, ?_⟩, ⟨c, ?_, ?_⟩⟩
    · rw [← inn_flip h, hc]; exact a1.1
    · have : v (diskFlip D c) = tutteFlip N (v c) := g.flip _
      rw [this, hv]; exact a2.1
    · rw [hc]; exact a1.2
    · rw [hv]; exact a2.2
  · have hf := P70.triangleFlag_of_first (mp J) (d, true)
      ((first_iff _ _).2 (iff_of_false (by simp) ho))
    obtain ⟨c, hc⟩ := base_in h (triangleOf (mp J) (d, true))
    obtain ⟨q', hv, hb⟩ := base_twin h g hc
    rw [hf] at hb
    have hq : triangleFlag N q' = ((triangleFlag N q').1, true) := Prod.ext rfl hb
    have flip : ∀ {m : ℕ+} (M : Decorated m) {q : TutteTriangle M} {d}, triangleFlag M q = (d, true) →
        ∃ r, tutteFlip M (.inr q) = .inr r ∧ triangleFlag M r = (edgeFlip m d, true) := by
      intro m M q d hq
      refine ⟨_, rfl, ?_⟩
      have := P70.triangleFlag_otherSeam M q
      rw [hq] at this
      rw [hq]; rw [← this]; rfl
    obtain ⟨r, r1, r2⟩ := flip (mp J) hf
    obtain ⟨r', r1', r2'⟩ := flip N hq
    refine ⟨_, apex_twin h g hc hv hf hq h1, apex_twin h g (c := diskFlip D c) (q := r) (q' := r') ?_ ?_ r2 r2' h2⟩
    · rw [← inn_flip h, hc]; exact r1
    · have : v (diskFlip D c) = tutteFlip N (v c) := g.flip _
      rw [this, hv]; exact r1'

theorem Twin.unique (h : Coloured.ExactAt red J)
    (g : P506.DiskGeometry (⟨⟨p, D⟩, v, s, !red⟩ : EmbeddedDisk N)) {d d' e e'} (t : Twin J v d e)
    (t' : Twin J v d' e') (hd : bluePoint (mp J) d = bluePoint (mp J) d') :
    bluePoint N e = bluePoint N e' := by
  obtain ⟨a, h1, h2⟩ := t
  obtain ⟨b, h3, h4⟩ := t'
  rw [← h2, ← h4]
  exact corner_move h g (h1.trans (hd.trans h3.symm))

/-- **Blue rim: distances do not grow.** -/
theorem blue_le (h : Coloured.ExactAt false J)
    (g : P506.DiskGeometry (⟨⟨p, D⟩, v, s, !false⟩ : EmbeddedDisk N)) {d d' e e'} (t : Twin J v d e)
    (t' : Twin J v d' e') : dartDist N e e' ≤ dartDist (mp J) d d' := by
  have hcap : ∀ f, bluePoint (mp J) f ≠ cap J := by
    intro f; unfold cap; rw [flip_origin, h.1]; exact blue_ne_red _ _ _
  have zero : ∀ {e e'}, bluePoint N e = bluePoint N e' → dartDist N e e' = 0 := by
    intro e e' he
    have := dartDist_self N e'
    unfold dartDist at this ⊢
    rw [blue_vertex N he]; exact this
  have main : ∀ {x y} (w : (primalGraph (mp J).1.val).Walk x y), ∀ {d d' e e'}, Twin J v d e →
      Twin J v d' e' → (vertexGraph (mp J).1.val).connectedComponentMk d = x →
      (vertexGraph (mp J).1.val).connectedComponentMk d' = y → dartDist N e e' ≤ w.length := by
    intro x y w
    induction w with
    | nil =>
      intro d d' e e' t t' h1 h2
      rw [zero (t.unique h g t' (blue_eq _ (h1.trans h2.symm)))]; simp
    | @cons x₀ y₀ _ ha w ih =>
      intro d d' e e' t t' h1 h2
      have key : ∃ f, (vertexGraph (mp J).1.val).connectedComponentMk f = x₀ ∧
          (vertexGraph (mp J).1.val).connectedComponentMk (edgeFlip _ f) = y₀ := by
        rcases ha.2 with ⟨f, f1, f2⟩ | ⟨f, f1, f2⟩
        · exact ⟨f, f1, f2⟩
        · exact ⟨edgeFlip _ f, f2, by rw [P368.flip_flip]; exact f1⟩
      obtain ⟨f, f1, f2⟩ := key
      obtain ⟨x, t1, t2⟩ := primal h g (hcap f) (hcap _)
      have b1 := zero (t.unique h g t1 (blue_eq _ (h1.trans f1.symm)))
      have b2 := dartDist_edge N (d := x) (e := edgeFlip n x) rfl
      have b3 := ih t2 t' f2 h2
      have b4 := dartDist_tri N e x e'
      have b5 := dartDist_tri N x (edgeFlip n x) e'
      rw [SimpleGraph.Walk.length_cons]; push_cast; linarith
  obtain ⟨w, hw⟩ := (P266.primal_connected (mp J).1).exists_walk_length_eq_dist
    ((vertexGraph (mp J).1.val).connectedComponentMk d) ((vertexGraph (mp J).1.val).connectedComponentMk d')
  refine (main w t t' rfl rfl).trans (le_of_eq ?_)
  unfold dartDist graphDistance; exact_mod_cast hw

/-! ### Red rim -/

/-- A dart at a point. -/
def dartAt (N : Decorated n) (z : FlagSphere N.1.val) : Dart n := (P1260.at_exists N z).choose
theorem dartAt_spec (z : FlagSphere N.1.val) : P1260.At N (dartAt N z) z := (P1260.at_exists N z).choose_spec

/-- The corners of the disk are joined by few sides. -/
theorem jump (h : Coloured.ExactAt red J)
    (g : P506.DiskGeometry (⟨⟨p, D⟩, v, s, !red⟩ : EmbeddedDisk N)) {K : ℕ}
    (hK : ∀ a, S19.incidenceDegree (faceRotation N.1.val) a ≤ K) (hp : 0 < p) (a b : DiskDart D) :
    dartDist N (dartAt N (sideOrigin N (v a))) (dartAt N (sideOrigin N (v b))) ≤
      (J.index + 2) * (4 * K + 10) := by
  let V := Vertex (mp J).1.val ⊕ Face (mp J).1.val
  let sv : DiskDart D → V := fun a => P70.sideVertex (mp J) (inn J a)
  have sv_iff : ∀ a b, sv a = sv b → sideOrigin N (v a) = sideOrigin N (v b) := fun a b e =>
    corner_move h g ((origin_iff _ _ _).2 e)
  let H : SimpleGraph V := relationGraph fun x y => ∃ a, x = sv a ∧ y = sv (diskFlip D a)
  obtain ⟨r, hr⟩ := P487.bd_exists D hp 0
  have hreach : ∀ b, H.Reachable (sv r) (sv b) := by
    have fl : ∀ b, H.Reachable (sv r) (sv b) → H.Reachable (sv r) (sv (diskFlip D b)) := by
      intro b hb
      by_cases he : sv b = sv (diskFlip D b)
      · rw [← he]; exact hb
      · exact hb.trans (SimpleGraph.Adj.reachable ⟨he, .inl ⟨b, rfl, rfl⟩⟩)
    refine P487.connected D (S := fun b => H.Reachable (sv r) (sv b)) ?_ ?_ fl
    · intro a ha
      rw [hr] at ha; cases ha; exact .refl _
    · intro b hb
      have := (origin_iff (mp J) _ _).1 ((geo h).turn (diskFlip D b))
      have e : sv (diskNext D (diskFlip D (diskFlip D b))) = sv (diskFlip D b) := this
      rw [P490.flip_flip] at e
      change H.Reachable _ (sv _)
      rw [e]; exact fl b hb
  have main : ∀ {x y} (w : H.Walk x y), ∀ {a b}, sv a = x → sv b = y →
      dartDist N (dartAt N (sideOrigin N (v a))) (dartAt N (sideOrigin N (v b))) ≤
        w.length * (4 * K + 10) := by
    intro x y w
    induction w with
    | nil =>
      intro a b h1 h2
      rw [sv_iff a b (h1.trans h2.symm), dartDist_self]; simp
    | cons ha w ih =>
      intro a b h1 h2
      obtain ⟨c, c1, c2⟩ : ∃ c, _ = sv c ∧ _ = sv (diskFlip D c) := by
        rcases ha.2 with ⟨f, f1, f2⟩ | ⟨f, f1, f2⟩
        · exact ⟨f, f1, f2⟩
        · exact ⟨diskFlip D f, f2, by rw [P490.flip_flip]; exact f1⟩
      have b1 := ih c2.symm h2
      have hf : v (diskFlip D c) = tutteFlip N (v c) := g.flip c
      have b2 : dartDist N (dartAt N (sideOrigin N (v c))) (dartAt N (sideOrigin N (v (diskFlip D c)))) ≤
          4 * K + 10 := by
        rw [hf]; exact side_edge_cost N hK (v c) _ _ (dartAt_spec _) (dartAt_spec _)
      rw [sv_iff a c (h1.trans c1)]
      have b3 := dartDist_tri N (dartAt N (sideOrigin N (v c))) (dartAt N (sideOrigin N (v (diskFlip D c))))
        (dartAt N (sideOrigin N (v b)))
      rw [SimpleGraph.Walk.length_cons]; push_cast; linarith
  obtain ⟨w, hw⟩ := ((hreach a).symm.trans (hreach b)).exists_isPath
  have hl := hw.length_lt
  have hcard : Fintype.card V = J.index + 3 := by
    have := (mp J).1.property.2
    rw [Fintype.card_sum]; exact this
  rw [hcard] at hl
  refine (main w rfl rfl).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  have : w.length ≤ J.index + 2 := by omega
  exact_mod_cast this

/-- **Red rim: the distance of the drawing is at least the distance in the original sphere.** -/
theorem red_le (h : Coloured.ExactAt true J)
    (g : P506.DiskGeometry (⟨⟨p, D⟩, v, s, !true⟩ : EmbeddedDisk N)) {K : ℕ}
    (hK : ∀ a, S19.incidenceDegree (faceRotation N.1.val) a ≤ K) (hp : 0 < p) {ell : ℝ}
    (hell : 4 * K + 10 ≤ ell) (a b : DiskDart D) {t t' : ST1.Flag (ST4.size J.index)}
    (ha : sideOrigin (mp J) (inn J a) = redOf J t) (hb : sideOrigin (mp J) (inn J b) = redOf J t') :
    dartDist N (dartAt N (sideOrigin N (v a))) (dartAt N (sideOrigin N (v b))) ≤
      cdist ell J (redOf J t) (redOf J t') := by
  let φ : Coloured.Corner J → FlagSphere N.1.val := fun x =>
    if h : ∃ a, x = sideOrigin (mp J) (inn J a) then sideOrigin N (v h.choose) else sideOrigin N (v a)
  have hφ : ∀ c, φ (sideOrigin (mp J) (inn J c)) = sideOrigin N (v c) := by
    intro c
    have hx : ∃ a, sideOrigin (mp J) (inn J c) = sideOrigin (mp J) (inn J a) := ⟨c, rfl⟩
    change dite _ _ _ = _
    rw [dite_eq_left hx]
    exact corner_move h g hx.choose_spec.symm
  have hin : ∀ x, ∃ c, φ x = sideOrigin N (v c) := by
    intro x
    change ∃ c, dite _ _ _ = _
    split_ifs
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
  obtain ⟨i, -, hi⟩ := P1740.numberedFlag_surj J.index t
  obtain ⟨j, -, hj⟩ := P1740.numberedFlag_surj J.index t'
  have site : ∀ i, Coloured.cornerOf J.sample (4 * (J.index+1) + i) = redOf J (numberedFlag J.index i) := by
    intro i; unfold Coloured.cornerOf
    rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
  have hmax : ell ≤ max 1 ell := le_max_right _ _
  have := sphere_le_red (M := N) J ell φ (fun x => dartAt N (φ x)) (fun x => dartAt_spec _) hK hell ?_ ?_ ?_
    (4 * (J.index+1) + i) (4 * (J.index+1) + j)
  · unfold Coloured.redDistance at this
    simp only [site, hi, hj] at this
    rw [← hφ a, ← hφ b, ha, hb]
    exact this
  · rintro x y ⟨d, rfl, rfl, h1, h2⟩
    rw [← cap_red h] at h1 h2
    obtain ⟨e, ⟨a1, e1, e2⟩, ⟨a2, e3, e4⟩⟩ := primal h g h1 h2
    refine ⟨e, ?_, ?_⟩
    · change φ (bluePoint (mp J) d) = _
      rw [← e1, hφ, e2]
    · change φ (bluePoint (mp J) (edgeFlip _ d)) = _
      rw [← e3, hφ, e4]
  · rintro x y ⟨c, rfl, rfl⟩
    refine ⟨v c, hφ c, ?_⟩
    have hf : v (diskFlip D c) = tutteFlip N (v c) := g.flip c
    rw [← hf, ← hφ, ← inn_flip h]
  · intro x y
    obtain ⟨c, hc⟩ := hin x
    obtain ⟨c', hc'⟩ := hin y
    simp only [hc, hc']
    refine (jump h g hK hp c c').trans ?_
    unfold Coloured.jumpCost
    have i0 : (0:ℝ) ≤ J.index := Nat.cast_nonneg _
    have k0 : (0:ℝ) ≤ K := Nat.cast_nonneg _
    have := hell.trans hmax
    nlinarith
end Disk
end CriticalFK.P1742
#print axioms CriticalFK.P1742.blue_le
#print axioms CriticalFK.P1742.red_le
