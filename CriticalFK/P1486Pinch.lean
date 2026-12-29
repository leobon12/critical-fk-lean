import CriticalFK.P1486Code

/-! P1486: closed flags do not separate; two spokes at one vertex which separate can be replaced by a rim edge at
this vertex (and one other spoke, if the edge is no loop). -/
noncomputable section
open Set Function Topology MoT.Top.Moore
open scoped Classical
namespace CriticalFK.P1486
open ST1 S03 I01 P490 P1285 P1287

section Flag
variable {n : ℕ} (s : ST1.Sample (ST4.size n))

theorem pl_cont : Continuous (pl s) := (funext (plH_eq s) : ⇑(plH s) = _) ▸ (plH s).continuous

/-- The boundary of a flag. -/
def rimOf (t : Flag (ST4.size n)) : Set (FlagSphere (mp1 s).1.val) :=
  pt (mp1 s) t '' {q | barycentric q 0 = 0 ∨ barycentric q 1 = 0 ∨ barycentric q 2 = 0}

theorem rim_scc (t : Flag (ST4.size n)) : IsSCC (pl s '' rimOf s t) := by
  let w : PolygonalCode := [ln t 0 1, ln t 1 2, ln t 2 0]
  have hw : w ≠ [] := by simp [w]
  have ht : Tr s (pl s (pt (mp1 s) t (triangleCorner 0))) w (pl s (pt (mp1 s) t (triangleCorner 0))) := by
    refine ⟨ln_zero s _ _ _, ?_, ?_, ln_one s _ _ _⟩
    · rw [ln_zero, ln_one]
    · rw [ln_zero, ln_one]
  have hv : w.Valid s := by
    refine ⟨fun a ha => ?_, ht.link⟩
    simp only [w, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl <;> exact ⟨flagNumber_lt _, rc_mem _, rc_mem _⟩
  let γ : C(unitInterval, ST1.Sphere) := ⟨fun t => polygonalPoint s ST1.sphereZero w t,
    (polygonalPoint_continuous s _ hv).comp continuous_subtype_val⟩
  have hr : range γ = pl s '' rimOf s t := by
    change range (fun t : unitInterval => polygonalPoint s ST1.sphereZero w t) = _
    rw [poly_range hw hv.2]
    simp only [w, List.mem_cons, List.not_mem_nil, or_false, iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left]
    rw [ln_image (k := 2) _ (by decide) (by decide) (by decide), ln_image (k := 0) _ (by decide) (by decide) (by decide),
      ln_image (k := 1) _ (by decide) (by decide) (by decide), ← image_union, ← image_union, ← image_union, ← image_union]
    unfold rimOf
    congr 2
    ext q; simp only [mem_union, mem_ofPred_eq]; tauto
  rw [← hr]
  refine scc_of_curve γ ?_ ?_
  · change polygonalPoint s ST1.sphereZero w 0 = polygonalPoint s ST1.sphereZero w 1
    exact (poly_zero s hw _).trans ((ht.first hw).trans ((ht.last hw).symm.trans (poly_one s hw _).symm))
  · refine poly_inj hw hv.2 ?_ ?_ ST1.sphereZero
    · intro a ha
      simp only [w, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl <;> exact (ln_inj _ (by decide)).mono Ico_subset_Icc_self
    · have key : ∀ i j k l : Fin 3, (∀ u ∈ Ico (0:ℝ) 1, ∀ v ∈ Ico (0:ℝ) 1,
          ((1-u)*((rc i).1:ℝ)+u*((rc j).1:ℝ), (1-u)*((rc i).2:ℝ)+u*((rc j).2:ℝ)) ≠
          ((1-v)*((rc k).1:ℝ)+v*((rc l).1:ℝ), (1-v)*((rc k).2:ℝ)+v*((rc l).2:ℝ))) →
          Disjoint (flagLinePoint s (ln t i j) '' Ico 0 1) (flagLinePoint s (ln t k l) '' Ico 0 1) := by
        intro i j k l h
        rw [disjoint_left]
        rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
        rw [ln_point, ln_point] at he
        have h1 := congrArg Subtype.val (pt_inj (mp1 s) t (pl_inj he))
        rw [line_exact _ _ (Ico_subset_Icc_self hu), line_exact _ _ (Ico_subset_Icc_self hv)] at h1
        exact h u hu v hv h1.symm
      simp only [w, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        List.Pairwise.nil, and_true, false_imp_iff, implies_true]
      refine ⟨⟨key _ _ _ _ ?_, key _ _ _ _ ?_⟩, key _ _ _ _ ?_⟩ <;>
        · intro u hu v hv he
          have h1 := congrArg Prod.fst he
          have h2 := congrArg Prod.snd he
          simp [rc] at h1 h2
          linarith [hu.1, hu.2, hv.1, hv.2]

theorem triangle_segment_convex : IsPreconnected {q : Triangle | barycentric q 0 ≠ 0 ∧ barycentric q 1 ≠ 0 ∧ barycentric q 2 ≠ 0} := by
  refine Topology.IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have : Subtype.val '' {q : Triangle | barycentric q 0 ≠ 0 ∧ barycentric q 1 ≠ 0 ∧ barycentric q 2 ≠ 0} =
      {x : ℝ × ℝ | 0 < x.1} ∩ ({x | 0 < x.2} ∩ {x | x.1 + x.2 < 1}) := by
    ext x; constructor
    · rintro ⟨q, ⟨h0, h1, h2⟩, rfl⟩
      have h0 := lt_of_le_of_ne (bary_nonneg q 0) h0.symm
      have h1 := lt_of_le_of_ne (bary_nonneg q 1) h1.symm
      have h2 := lt_of_le_of_ne (bary_nonneg q 2) h2.symm
      have h0 : 0 < 1 - q.val.1 - q.val.2 := h0
      exact ⟨h1, h2, by change q.val.1 + q.val.2 < 1; linarith⟩
    · rintro ⟨h1, h2, h3⟩
      have h1 : 0 < x.1 := h1
      have h2 : 0 < x.2 := h2
      have h3 : x.1 + x.2 < 1 := h3
      exact ⟨⟨x, h1.le, h2.le, h3.le⟩, ⟨by change 1 - x.1 - x.2 ≠ 0; linarith, h1.ne', h2.ne'⟩, rfl⟩
  rw [this]
  exact ((convex_halfSpace_gt (f := Prod.fst) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0).inter
    ((convex_halfSpace_gt (f := Prod.snd) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ 0).inter
      (convex_halfSpace_lt (f := fun x : ℝ × ℝ => x.1 + x.2) ⟨fun a b => by simp only [Prod.fst_add, Prod.snd_add]; ring,
        fun a b => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring⟩ 1))).isPreconnected

variable {s}

/-- **A closed flag does not separate.** -/
theorem flag_off (t : Flag (ST4.size n)) {x y : FlagSphere (mp1 s).1.val} (hx : x ∉ range (pt (mp1 s) t))
    (hy : y ∉ range (pt (mp1 s) t)) : Off (range (pt (mp1 s) t)) x y := by
  let I0 : Set Triangle := {q | barycentric q 0 ≠ 0 ∧ barycentric q 1 ≠ 0 ∧ barycentric q 2 ≠ 0}
  have hun : pt (mp1 s) t '' I0 ∪ rimOf s t = range (pt (mp1 s) t) := by
    unfold rimOf
    rw [← image_union, ← image_univ]
    congr 1
    ext q; simp only [I0, mem_union, mem_ofPred_eq, mem_univ, iff_true]; tauto
  obtain ⟨R, hR, hR'⟩ := P84.region_exists (mp1 s) (fun z => z.1 = t ∧ z.2 ∈ I0) (fun u q i hi hq => by
      obtain ⟨-, h0, h1, h2⟩ := hq
      fin_cases i
      · exact (h0 hi).elim
      · exact (h1 hi).elim
      · exact (h2 hi).elim)
    (fun u => by
      have h : IsOpen I0 := (isOpen_ne_fun (bary_cont 0) continuous_const).inter
        ((isOpen_ne_fun (bary_cont 1) continuous_const).inter (isOpen_ne_fun (bary_cont 2) continuous_const))
      by_cases hu : u = t
      · simpa only [hu, true_and, ofPred_mem_eq] using h
      · simp only [hu, false_and]; exact isOpen_empty)
  have hRI : R = pt (mp1 s) t '' I0 := by
    ext z
    induction z using Quotient.inductionOn with | _ z =>
    constructor
    · intro hz
      obtain ⟨h1, h2⟩ := (hR' z.1 z.2).1 hz
      exact ⟨z.2, h2, by rw [← h1]; rfl⟩
    · rintro ⟨q, hq, he⟩
      rw [← he]; exact (hR' t q).2 ⟨rfl, hq⟩
  have hIo : IsOpen (pl s '' (pt (mp1 s) t '' I0)) := by
    rw [← hRI, ← funext (plH_eq s)]; exact (plH s).isOpenMap _ hR
  have hcl : IsClosed (pl s '' (pt (mp1 s) t '' I0) ∪ pl s '' rimOf s t) := by
    rw [← image_union, hun, ← funext (plH_eq s), ← image_univ]
    exact (plH s).isClosedMap _ (image_closed (mp1 s) t isClosed_univ)
  have hne : (pl s '' (pt (mp1 s) t '' I0)).Nonempty := by
    refine ⟨_, _, ⟨⟨(1/3, 1/3), by norm_num [triangleSet]⟩, ?_, rfl⟩, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · change (1:ℝ) - 1/3 - 1/3 ≠ 0; norm_num
    · change (1/3:ℝ) ≠ 0; norm_num
    · change (1/3:ℝ) ≠ 0; norm_num
  have hdis : Disjoint (pl s '' (pt (mp1 s) t '' I0)) (pl s '' rimOf s t) := by
    refine (disjoint_image_iff pl_inj).2 ((disjoint_image_iff (pt_inj (mp1 s) t)).2 ?_)
    rw [disjoint_left]; rintro q ⟨h0, h1, h2⟩ (h | h | h)
    exacts [h0 h, h1 h, h2 h]
  have hpre : IsPreconnected (pl s '' (pt (mp1 s) t '' I0)) :=
    (triangle_segment_convex.image _ (P84.inclusion_continuous _ t).continuousOn).image _ (pl_cont s).continuousOn
  have key : ∀ z, z ∉ range (pt (mp1 s) t) → pl s z ∉ pl s '' (pt (mp1 s) t '' I0) ∪ pl s '' rimOf s t := by
    intro z hz
    rw [← image_union, hun]
    rintro ⟨z', hz', he⟩; exact hz (pl_inj he ▸ hz')
  have h1 := off_disc sphere_like (rim_scc s t) hIo hne hdis hpre hcl (key x hx) (key y hy)
  rw [← image_union, hun, ← funext (plH_eq s)] at h1
  have h2 := F06.off_homeomorph (plH s).symm h1
  simpa only [image_image, Homeomorph.symm_apply_apply, image_id'] using h2

/-! ### Rotation about a face centre -/

abbrev fr (s : ST1.Sample (ST4.size n)) (d : Dart (ST4.size n)) : Dart (ST4.size n) := faceRotation (mp1 s).1.val d

theorem fr_across (d : Dart (ST4.size n)) : across (mp1 s).1.val 1 (edgeFlip _ d, true) = (fr s d, false) := by
  simp only [across]; rfl

theorem V_fr (d : Dart (ST4.size n)) : V (mp1 s) (fr s d) = V (mp1 s) (edgeFlip _ d) := by
  have h := glue_eq (mp1 s) (edgeFlip _ d, true) (p := triangleCorner 0) 1 (by simp [b1, c0_val])
  rw [fr_across] at h
  exact h.trans (V_eq (mp1 s) _)

theorem Z_fr (d : Dart (ST4.size n)) : Z (mp1 s) (fr s d) = Z (mp1 s) d := P368.centre_rotation _ d

theorem link_fr {d : Dart (ST4.size n)} {q : Triangle} (hq : barycentric q 1 = 0) :
    pt (mp1 s) (edgeFlip _ d, true) q ∈ link (mp1 s) (fr s d) := by
  have h := glue_eq (mp1 s) (edgeFlip _ d, true) 1 hq
  rw [fr_across] at h
  exact ⟨q, hq, h⟩

theorem linkDart_flip (d : Dart (ST4.size n)) : linkDart (mp1 s) (edgeFlip _ d, true) = fr s d := by
  rfl

theorem two_sides (t : Flag (ST4.size n)) {i j : Fin 3} (hij : i ≠ j) :
    IsPreconnected (pt (mp1 s) t '' {q | barycentric q i = 0 ∨ barycentric q j = 0}) := by
  have e : {q : Triangle | barycentric q i = 0 ∨ barycentric q j = 0} =
    {q | barycentric q i = 0} ∪ {q | barycentric q j = 0} := rfl
  rw [e, image_union]
  obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide
  exact (segment_conn (mp1 s) t i).union (pt (mp1 s) t (triangleCorner k))
    ⟨_, by rw [mem_ofPred_eq, bary_corner, ite_eq_right hk1], rfl⟩ ⟨_, by rw [mem_ofPred_eq, bary_corner, ite_eq_right hk2], rfl⟩
    (segment_conn (mp1 s) t j)

/-- **The two flags between two neighbouring spokes** can be added. -/
theorem absorb {d : Dart (ST4.size n)} {L : List (Wire (ST4.size n))} {x y : FlagSphere (mp1 s).1.val}
    (hx1 : x ∉ range (pt (mp1 s) (d, false))) (hx2 : x ∉ range (pt (mp1 s) (edgeFlip _ d, true)))
    (hy1 : y ∉ range (pt (mp1 s) (d, false))) (hy2 : y ∉ range (pt (mp1 s) (edgeFlip _ d, true)))
    (h1 : edge (mp1 s) d ⊆ (web (mp1 s)).un L) (h2 : link (mp1 s) (fr s d) ⊆ (web (mp1 s)).un L)
    (h : Off ((web (mp1 s)).un L) x y) : Off ((web (mp1 s)).un L ∪ link (mp1 s) d) x y := by
  set A := (web (mp1 s)).un L with hA
  by_cases hl : link (mp1 s) d ⊆ A
  · rwa [union_eq_left.2 hl]
  have hpt : ∀ t q, pt (mp1 s) t q ∈ A → barycentric q 2 = 0 ∨ barycentric q 1 = 0 ∧
      (link (mp1 s) (linkDart (mp1 s) t) ⊆ A ∨ q = triangleCorner 0 ∨ q = triangleCorner 2) := by
    intro t q hz
    obtain ⟨a, ha, hz⟩ := (web (mp1 s)).mem_un.1 hz
    rcases a with a | ⟨a, b⟩
    · exact .inl (edge_point (mp1 s) hz).1
    · obtain ⟨g1, g2⟩ := link_point (mp1 s) hz
      refine .inr ⟨g1, ?_⟩
      rcases g2 with g2 | g2 | g2
      · exact .inl fun z hz => (web (mp1 s)).mem_un.2 ⟨_, ha, (congrArg (link (mp1 s)) g2).subset hz⟩
      · exact .inr (.inl g2.1)
      · exact .inr (.inr g2.1)
  have hAc : IsClosed A := Web.un_closed L
  have hF : ∀ t, IsClosed (range (pt (mp1 s) t)) := fun t => by
    rw [← image_univ]; exact image_closed (mp1 s) t isClosed_univ
  have i1 : A ∩ range (pt (mp1 s) (edgeFlip _ d, true)) =
      pt (mp1 s) (edgeFlip _ d, true) '' {q | barycentric q 1 = 0 ∨ barycentric q 2 = 0} := by
    ext z; constructor
    · rintro ⟨hz, q, rfl⟩
      exact ⟨q, (hpt _ q hz).elim .inr fun g => .inl g.1, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, q, rfl⟩
      rcases hq with hq | hq
      · exact h2 (link_fr hq)
      · rw [half_true (mp1 s) _ hq]; exact h1 (.inr ⟨q, hq, rfl⟩)
  have s1 := (sphereLike (mp1 s)).jan _ _ hAc (hF _) (by rw [i1]; exact two_sides _ (by decide)) _ _ h (flag_off _ hx2 hy2)
  have hac : across (mp1 s).1.val 0 (d, false) = (edgeFlip _ d, true) := by simp [across]
  have i2 : (A ∪ range (pt (mp1 s) (edgeFlip _ d, true))) ∩ range (pt (mp1 s) (d, false)) =
      pt (mp1 s) (d, false) '' {q | barycentric q 0 = 0 ∨ barycentric q 2 = 0} := by
    ext z; constructor
    · rintro ⟨hz, q, rfl⟩
      refine ⟨q, ?_, rfl⟩
      rcases hz with hz | ⟨q', hz⟩
      · rcases hpt _ q hz with g | ⟨-, g | rfl | rfl⟩
        · exact .inr g
        · exact (hl g).elim
        · exact .inr (by simp [b2, c0_val])
        · exact .inl (by simp [b0, c2_val])
      · obtain rfl := P1742.share_bary (mp1 s) hz
        by_contra hc
        rw [mem_ofPred_eq, not_or] at hc
        by_cases g : barycentric q' 1 = 0
        · have := link_dart (mp1 s) hz hc.2 hc.1
          rw [linkDart_flip] at this
          have this : fr s d = d := this
          exact hl (by rw [this] at h2; exact h2)
        · exact flip_ne d (half_dart (mp1 s) hz g hc.1)
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, q, rfl⟩
      rcases hq with hq | hq
      · exact .inr ⟨q, by rw [← hac]; exact glue_eq (mp1 s) _ 0 hq⟩
      · exact .inl (h1 (.inl ⟨q, hq, rfl⟩))
  have s2 := (sphereLike (mp1 s)).jan _ _ (hAc.union (hF _)) (hF _) (by rw [i2]; exact two_sides _ (by decide)) _ _ s1
    (flag_off _ hx1 hy1)
  refine off_mono s2 (union_subset (subset_union_left.trans subset_union_left) ?_)
  rintro _ ⟨q, -, rfl⟩; exact .inr ⟨q, rfl⟩

/-- **The pinch.** -/
theorem pinch {Q : Dart (ST4.size n) → Prop} (hQ : ∀ d, Q d → Q (fr s d)) {v x y : FlagSphere (mp1 s).1.val}
    (hx : ∀ d, Q d → V (mp1 s) d = v → x ∉ range (pt (mp1 s) (d, false)) ∧ x ∉ range (pt (mp1 s) (edgeFlip _ d, true)))
    (hy : ∀ d, Q d → V (mp1 s) d = v → y ∉ range (pt (mp1 s) (d, false)) ∧ y ∉ range (pt (mp1 s) (edgeFlip _ d, true)))
    {d' : Dart (ST4.size n)} (hd' : V (mp1 s) d' = v) (k : ℕ) : ∀ d, Q d → V (mp1 s) d = v → (fr s)^[k] d = d' →
      ¬ Off (link (mp1 s) d ∪ link (mp1 s) d') x y → ∃ d₀, Q d₀ ∧ V (mp1 s) d₀ = v ∧
        (V (mp1 s) (fr s d₀) = v ∧ ¬ Off (edge (mp1 s) d₀) x y ∨ V (mp1 s) (fr s d₀) ≠ v ∧
          ¬ Off (link (mp1 s) (fr s d₀) ∪ (edge (mp1 s) d₀ ∪ link (mp1 s) d')) x y) := by
  have hlk : ∀ d, link (mp1 s) d ⊆ range (pt (mp1 s) (d, false)) := by rintro d _ ⟨q, -, rfl⟩; exact ⟨q, rfl⟩
  have hvl : ∀ d, V (mp1 s) d ∈ link (mp1 s) d := fun d => ⟨_, by simp [b1, c0_val], rfl⟩
  have hzl : ∀ d, Z (mp1 s) d ∈ link (mp1 s) d := fun d => ⟨_, by simp [b1, c2_val], rfl⟩
  have hoffl : ∀ d, Q d → V (mp1 s) d = v → Off (link (mp1 s) d) x y := fun d hd hv =>
    segment_off (mp1 s) _ (by decide) (fun g => (hx d hd hv).1 (hlk d g)) (fun g => (hy d hd hv).1 (hlk d g))
  induction k with
  | zero =>
    intro d hd hv he hoff
    obtain rfl : d = d' := he
    rw [union_self] at hoff
    exact (hoff (hoffl d hd hv)).elim
  | succ k ih =>
    intro d hd hv he hoff
    have hfd := hQ d hd
    by_cases hf : V (mp1 s) (fr s d) = v
    · by_cases hed : Off (edge (mp1 s) d) x y
      · refine ih (fr s d) hfd hf he fun hoff' => hoff ?_
        have e1 : (web (mp1 s)).un [.inl d, .inr (fr s d, false)] = edge (mp1 s) d ∪ link (mp1 s) (fr s d) := by
          ext z; simp [Web.mem_un, web]
        have s1 : Off (edge (mp1 s) d ∪ link (mp1 s) (fr s d)) x y := by
          refine (sphereLike (mp1 s)).jan _ _ ((web (mp1 s)).closed (.inl d)) (segment_closed (mp1 s) _ 1) ?_ _ _ hed
            (hoffl _ hfd hf)
          refine ((subsingleton_singleton (a := v)).anti ?_).isPreconnected
          rintro z ⟨hz, ⟨q, hq, rfl⟩⟩
          obtain rfl := eq_c0 hq (edge_point (mp1 s) hz).1
          exact hf
        have s2 := absorb (s := s) (L := [.inl d, .inr (fr s d, false)]) (hx d hd hv).1 (hx d hd hv).2 (hy d hd hv).1
          (hy d hd hv).2 (by rw [e1]; exact subset_union_left) (by rw [e1]; exact subset_union_right) (by rw [e1]; exact s1)
        rw [e1] at s2
        have s3 : Off (link (mp1 s) d ∪ link (mp1 s) (fr s d)) x y := off_mono s2
          (union_subset subset_union_right (subset_union_right.trans subset_union_left))
        have hcon := segment_conn (mp1 s) (fr s d, false) 1
        refine off_mono ((sphereLike (mp1 s)).jan _ _ ((segment_closed (mp1 s) _ 1).union (segment_closed (mp1 s) _ 1))
          ((segment_closed (mp1 s) _ 1).union (segment_closed (mp1 s) _ 1)) ?_ _ _ s3 hoff')
          (union_subset (subset_union_left.trans subset_union_left) (subset_union_right.trans subset_union_right))
        by_cases hdd : d = d'
        · subst hdd
          change IsPreconnected ((link (mp1 s) d ∪ link (mp1 s) (fr s d)) ∩ (link (mp1 s) (fr s d) ∪ link (mp1 s) d))
          rw [union_comm (link (mp1 s) (fr s d)), inter_self]
          exact (segment_conn (mp1 s) (d, false) 1).union v (hv ▸ hvl d) (hf ▸ hvl (fr s d)) hcon
        · have : (link (mp1 s) d ∪ link (mp1 s) (fr s d)) ∩ (link (mp1 s) (fr s d) ∪ link (mp1 s) d') =
              link (mp1 s) (fr s d) := by
            refine Subset.antisymm ?_ fun z hz => ⟨.inr hz, .inl hz⟩
            rintro z ⟨hz | hz, hz' | hz'⟩
            · exact hz'
            · have := (web (mp1 s)).meet (.inr (d, false)) (.inr (d', false)) (by simpa using Ne.symm hdd)
                (by simp [web]) ⟨hz, hz'⟩
              rcases this with rfl | rfl
              · change V (mp1 s) d ∈ _; rw [hv, ← hf]; exact hvl _
              · change Z (mp1 s) d ∈ _; rw [← Z_fr]; exact hzl _
            · exact hz
            · exact hz
          change IsPreconnected ((link (mp1 s) d ∪ link (mp1 s) (fr s d)) ∩ (link (mp1 s) (fr s d) ∪ link (mp1 s) d'))
          rw [this]; exact hcon
      · exact ⟨d, hd, hv, .inl ⟨hf, hed⟩⟩
    · refine ⟨d, hd, hv, .inr ⟨hf, fun hoff' => hoff ?_⟩⟩
      have e1 : (web (mp1 s)).un [.inr (fr s d, false), .inl d, .inr (d', false)] =
          link (mp1 s) (fr s d) ∪ (edge (mp1 s) d ∪ link (mp1 s) d') := by
        ext z; simp [Web.mem_un, web]
      have s2 := absorb (s := s) (L := [.inr (fr s d, false), .inl d, .inr (d', false)]) (hx d hd hv).1 (hx d hd hv).2
        (hy d hd hv).1 (hy d hd hv).2 (by rw [e1]; exact subset_union_left.trans subset_union_right)
        (by rw [e1]; exact subset_union_left) (by rw [e1]; exact hoff')
      rw [e1] at s2
      exact off_mono s2 (union_subset subset_union_right
        ((subset_union_right.trans subset_union_right).trans subset_union_left))

/-- Darts with the same face centre are turned into each other. -/
theorem same_centre {d d' : Dart (ST4.size n)} (h : Z (mp1 s) d = Z (mp1 s) d') : ∃ k, (fr s)^[k] d = d' := by
  have h1 := (P266.corner_eq_iff (mp1 s).1.val ((d, false), 2) ((d', false), 2)).1 h
  have h2 : (vertexGraph (faceRotation (mp1 s).1.val)).connectedComponentMk d =
      (vertexGraph (faceRotation (mp1 s).1.val)).connectedComponentMk d' := by
    simpa [P266.label, -SimpleGraph.ConnectedComponent.eq] using h1
  have h3 : (faceRotation (mp1 s).1.val).SameCycle d d' := by
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact h2
    clear h h1 h2
    induction w with
    | nil => exact .refl _ _
    | cons g _ ih =>
      rcases g.2 with g | g
      · exact Equiv.Perm.SameCycle.trans ⟨1, by simpa using g⟩ ih
      · exact Equiv.Perm.SameCycle.trans (Equiv.Perm.SameCycle.symm ⟨1, by simpa using g⟩) ih
  obtain ⟨k, -, hk⟩ := h3.exists_pow_eq'
  exact ⟨k, by rw [← hk, Equiv.Perm.iterate_eq_pow]⟩

end Flag
end CriticalFK.P1486
