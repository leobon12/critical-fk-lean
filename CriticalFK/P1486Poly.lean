import CriticalFK.P1486Flag
import CriticalFK.P1285Lines
import CriticalFK.P1287Gluing

/-! P1486: the polygonal code of a cycle of the web. -/
noncomputable section
open Set Function Topology
open scoped Classical
namespace CriticalFK.P1486
open ST1 S03 I01 P490 P1285 P1287

variable {n : ℕ} (s : ST1.Sample (ST4.size n))

theorem line_exact (i j : Fin 3) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : (lineTriangle (rc i) (rc j) t).val =
    ((1-t)*((rc i).1:ℝ)+t*((rc j).1:ℝ), (1-t)*((rc i).2:ℝ)+t*((rc j).2:ℝ)) := by
  have h : max 0 (min 1 t) = t := by rw [min_eq_right ht.2, max_eq_right ht.1]
  obtain ⟨h0, h1⟩ := ht
  have hm : ((1-t)*((rc i).1:ℝ)+t*((rc j).1:ℝ), (1-t)*((rc i).2:ℝ)+t*((rc j).2:ℝ)) ∈ triangleSet := by
    fin_cases i <;> fin_cases j <;> simp [rc, triangleSet] <;> (constructor <;> linarith)
  simp only [lineTriangle, triangleFrom, h, dite_eq_left hm]

/-- A code which leads from `u` to `v`. -/
def Tr : ST1.Sphere → PolygonalCode → ST1.Sphere → Prop
  | u, [], v => u = v
  | u, a :: w, v => flagLinePoint s a 0 = u ∧ Tr (flagLinePoint s a 1) w v

variable {s}

theorem Tr.append {u m v : ST1.Sphere} {w w' : PolygonalCode} (h : Tr s u w m) (h' : Tr s m w' v) :
    Tr s u (w ++ w') v := by
  induction w generalizing u with
  | nil => cases h; exact h'
  | cons a w ih => exact ⟨h.1, ih h.2⟩

theorem Tr.first {u v : ST1.Sphere} {w : PolygonalCode} (h : Tr s u w v) (hw : w ≠ []) :
    flagLinePoint s (w[0]?.getD (0,(0,0),(0,0))) 0 = u := by
  cases w with
  | nil => exact (hw rfl).elim
  | cons a w => exact h.1

theorem Tr.last {u v : ST1.Sphere} {w : PolygonalCode} (h : Tr s u w v) (hw : w ≠ []) :
    flagLinePoint s (w[w.length-1]?.getD (0,(0,0),(0,0))) 1 = v := by
  induction w generalizing u with
  | nil => exact (hw rfl).elim
  | cons a w ih =>
    cases w with
    | nil => exact h.2
    | cons b w => simpa using ih h.2 (by simp)

theorem Tr.link {u v : ST1.Sphere} {w : PolygonalCode} (h : Tr s u w v) : ∀ i, i+1 < w.length →
    flagLinePoint s (w[i]?.getD (0,(0,0),(0,0))) 1 = flagLinePoint s (w[i+1]?.getD (0,(0,0),(0,0))) 0 := by
  induction w generalizing u with
  | nil => intro i hi; simp at hi
  | cons a w ih =>
    intro i hi
    cases i with
    | zero =>
      have hw : w ≠ [] := by rintro rfl; simp at hi
      simpa using (h.2.first hw).symm
    | succ i => simpa using ih h.2 i (by simpa using hi)

/-- Lines which are injective without their ends and disjoint there give an injective polygon. -/
theorem poly_inj {w : PolygonalCode} (hw : w ≠ []) (hc : ∀ i, i+1 < w.length →
      flagLinePoint s (w[i]?.getD (0,(0,0),(0,0))) 1 = flagLinePoint s (w[i+1]?.getD (0,(0,0),(0,0))) 0)
    (h1 : ∀ a ∈ w, InjOn (flagLinePoint s a) (Ico 0 1))
    (h2 : w.Pairwise fun a b => Disjoint (flagLinePoint s a '' Ico 0 1) (flagLinePoint s b '' Ico 0 1))
    (b : ST1.Sphere) : InjOn (fun t : unitInterval => polygonalPoint s b w t) {t | (t:ℝ) < 1} := by
  have hL : (0:ℝ) < w.length := by exact_mod_cast List.length_pos_iff.2 hw
  have key : ∀ t : unitInterval, (t:ℝ) < 1 → ∃ i, ∃ hi : i < w.length, (t:ℝ) * w.length - i ∈ Ico (0:ℝ) 1 ∧
      polygonalPoint s b w t = flagLinePoint s w[i] ((t:ℝ) * w.length - i) := by
    intro t ht
    have h0 : 0 ≤ (t:ℝ) * w.length := mul_nonneg t.2.1 hL.le
    have h3 : (t:ℝ) * w.length < w.length := by nlinarith
    have hi : ⌊(t:ℝ) * w.length⌋₊ < w.length := (Nat.floor_lt h0).2 h3
    have hm : (t:ℝ) * w.length ∈ Icc ((⌊(t:ℝ) * w.length⌋₊ : ℕ) : ℝ) (⌊(t:ℝ) * w.length⌋₊ + 1) :=
      ⟨Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩
    refine ⟨_, hi, ⟨by linarith [hm.1], by linarith [Nat.lt_floor_add_one ((t:ℝ) * w.length)]⟩, ?_⟩
    rw [polygonalPoint_eq s b hw, min_eq_right t.2.2, max_eq_right t.2.1, rawChain_on hc hi hm,
      List.getElem?_eq_getElem hi, Option.getD_some]
  intro t ht t' ht' he
  obtain ⟨i, hi, h3, h4⟩ := key t ht
  obtain ⟨j, hj, h5, h6⟩ := key t' ht'
  simp only at he
  rw [h4, h6] at he
  have hpw := List.pairwise_iff_getElem.1 h2
  have hij : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · exact (disjoint_left.1 (hpw i j hi hj h) ⟨_, h3, rfl⟩ ⟨_, h5, he.symm⟩).elim
    · exact h
    · exact (disjoint_left.1 (hpw j i hj hi h) ⟨_, h5, rfl⟩ ⟨_, h3, he⟩).elim
  subst hij
  have := h1 _ (List.getElem_mem hi) h3 h5 he
  exact Subtype.ext (mul_right_cancel₀ hL.ne' (by linarith))

theorem poly_range {w : PolygonalCode} (hw : w ≠ []) (hc : ∀ i, i+1 < w.length →
      flagLinePoint s (w[i]?.getD (0,(0,0),(0,0))) 1 = flagLinePoint s (w[i+1]?.getD (0,(0,0),(0,0))) 0)
    (b : ST1.Sphere) : range (fun t : unitInterval => polygonalPoint s b w t) =
      ⋃ a ∈ w, flagLinePoint s a '' Icc 0 1 := by
  have hL : (0:ℝ) < w.length := by exact_mod_cast List.length_pos_iff.2 hw
  ext z; constructor
  · rintro ⟨t, rfl⟩
    have h0 : (t:ℝ) * w.length ∈ Icc (0:ℝ) w.length :=
      ⟨mul_nonneg t.2.1 hL.le, mul_le_of_le_one_left hL.le t.2.2⟩
    obtain ⟨i, hi, hu⟩ := exists_piece (List.length_pos_iff.2 hw) h0
    simp only
    rw [polygonalPoint_eq s b hw, min_eq_right t.2.2, max_eq_right t.2.1, rawChain_on hc hi hu,
      List.getElem?_eq_getElem hi, Option.getD_some]
    exact mem_iUnion₂.2 ⟨_, List.getElem_mem hi, _, ⟨by linarith [hu.1], by linarith [hu.2]⟩, rfl⟩
  · intro hz
    obtain ⟨a, ha, u, hu, rfl⟩ := mem_iUnion₂.1 hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have hiL : ((i:ℝ) + 1) ≤ w.length := by exact_mod_cast hi
    have ht : ((i:ℝ) + u) / w.length ∈ Icc (0:ℝ) 1 :=
      ⟨div_nonneg (by linarith [hu.1, (Nat.cast_nonneg i : (0:ℝ) ≤ i)]) hL.le, (div_le_one hL).2 (by linarith [hu.2])⟩
    refine ⟨⟨_, ht⟩, ?_⟩
    simp only
    rw [polygonalPoint_eq s b hw, min_eq_right ht.2, max_eq_right ht.1, div_mul_cancel₀ _ hL.ne',
      rawChain_on hc hi ⟨by linarith [hu.1], by linarith [hu.2]⟩, List.getElem?_eq_getElem hi, Option.getD_some,
      add_sub_cancel_left]

/-! ### The lines of a dart of the web -/

abbrev mp1 (s : ST1.Sample (ST4.size n)) : Decorated (ST4.size n) := representative s.1

/-- The lines which draw a dart. -/
def st : Wire (ST4.size n) → PolygonalCode
  | .inl d => [ln (d, false) 0 1, ln (edgeFlip _ d, false) 1 0]
  | .inr (d, false) => [ln (d, false) 0 2]
  | .inr (d, true) => [ln (d, false) 2 0]

theorem st_ne (a : Wire (ST4.size n)) : st a ≠ [] := by rcases a with a | ⟨a, _ | _⟩ <;> simp [st]

theorem st_tr (a : Wire (ST4.size n)) :
    Tr s (pl s ((web (mp1 s)).org a)) (st a) (pl s ((web (mp1 s)).org ((web (mp1 s)).flip a))) := by
  rcases a with a | ⟨a, _ | _⟩
  · refine ⟨ln_zero s _ _ _, ?_, ln_one s _ _ _⟩
    rw [ln_zero, ln_one]
    exact congrArg (pl s) (mid_flip (mp1 s) a)
  · exact ⟨ln_zero s _ _ _, ln_one s _ _ _⟩
  · exact ⟨ln_zero s _ _ _, ln_one s _ _ _⟩

theorem st_ok (a : Wire (ST4.size n)) : ∀ x ∈ st a, x.1 < 4*(n+1) ∧
    (0 ≤ x.2.1.1 ∧ 0 ≤ x.2.1.2 ∧ x.2.1.1+x.2.1.2 ≤ 1) ∧ (0 ≤ x.2.2.1 ∧ 0 ≤ x.2.2.2 ∧ x.2.2.1+x.2.2.2 ≤ 1) := by
  intro x hx
  rcases a with a | ⟨a, _ | _⟩ <;> simp only [st, List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | rfl <;> exact ⟨flagNumber_lt _, rc_mem _, rc_mem _⟩
  · subst hx; exact ⟨flagNumber_lt _, rc_mem _, rc_mem _⟩
  · subst hx; exact ⟨flagNumber_lt _, rc_mem _, rc_mem _⟩

theorem pl_inj : Injective (pl s) := P266.uniformization_injective (representative s.1).1 s.2

theorem ln_inj (t : Flag (ST4.size n)) {i j : Fin 3} (hij : i ≠ j) : InjOn (flagLinePoint s (ln t i j)) (Icc 0 1) := by
  intro u hu v hv h
  rw [ln_point, ln_point] at h
  have h1 := congrArg Subtype.val (pt_inj (mp1 s) t (pl_inj h))
  rw [line_exact i j hu, line_exact i j hv, Prod.mk.injEq] at h1
  fin_cases i <;> fin_cases j <;> simp [rc] at hij h1 <;> linarith

theorem st_inj (a : Wire (ST4.size n)) : ∀ x ∈ st a, InjOn (flagLinePoint s x) (Ico 0 1) := by
  intro x hx
  rcases a with a | ⟨a, _ | _⟩ <;> simp only [st, List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | rfl <;> exact (ln_inj _ (by decide)).mono Ico_subset_Icc_self
  · subst hx; exact (ln_inj _ (by decide)).mono Ico_subset_Icc_self
  · subst hx; exact (ln_inj _ (by decide)).mono Ico_subset_Icc_self

/-- The only end on the half open lines is the beginning. -/
theorem st_half (a : Wire (ST4.size n)) : ∀ x ∈ st a, ∀ t ∈ Ico (0:ℝ) 1, ∃ z ∈ (web (mp1 s)).arc a,
    flagLinePoint s x t = pl s z ∧ (z ∈ ({(web (mp1 s)).org a, (web (mp1 s)).org ((web (mp1 s)).flip a)} : Set _) →
      z = (web (mp1 s)).org a) := by
  intro x hx t ht
  have ht' : t ∈ Icc (0:ℝ) 1 := Ico_subset_Icc_self ht
  have c0 : ∀ i j, lineTriangle (rc i) (rc j) t = triangleCorner 0 →
      (1-t)*((rc i).1:ℝ)+t*((rc j).1:ℝ) = 0 ∧ (1-t)*((rc i).2:ℝ)+t*((rc j).2:ℝ) = 0 := fun i j h => by
    have := congrArg Subtype.val h
    rwa [line_exact i j ht', c0_val, Prod.mk.injEq] at this
  have c2 : ∀ i j, lineTriangle (rc i) (rc j) t = triangleCorner 2 →
      (1-t)*((rc i).1:ℝ)+t*((rc j).1:ℝ) = 0 ∧ (1-t)*((rc i).2:ℝ)+t*((rc j).2:ℝ) = 1 := fun i j h => by
    have := congrArg Subtype.val h
    rwa [line_exact i j ht', c2_val, Prod.mk.injEq] at this
  rcases a with a | ⟨a, _ | _⟩ <;> simp only [st, List.mem_cons, List.not_mem_nil, or_false] at hx
  · rcases hx with rfl | rfl
    · refine ⟨_, .inl ⟨_, line_side (by decide) (by decide) t, rfl⟩, ln_point s _ _ _ _, ?_⟩
      rintro (h | h)
      · exact h
      · have h1 := P1742.share_bary (mp1 s) h
        change pt (mp1 s) _ _ = V (mp1 s) a
        rw [h1]; rfl
    · refine ⟨_, .inr ⟨_, line_side (by decide) (by decide) t, rfl⟩, ln_point s _ _ _ _, ?_⟩
      intro h
      have h1 : lineTriangle (rc 1) (rc 0) t = triangleCorner 0 := by
        rcases h with h | h <;> exact P1742.share_bary (mp1 s) h
      have := (c0 _ _ h1).1
      simp [rc] at this
      linarith [ht.2]
  · subst hx
    refine ⟨_, ⟨_, line_side (by decide) (by decide) t, rfl⟩, ln_point s _ _ _ _, ?_⟩
    rintro (h | h)
    · exact h
    · have := (c2 _ _ (P1742.share_bary (mp1 s) h)).2
      simp [rc] at this
      linarith [ht.2]
  · subst hx
    refine ⟨_, ⟨_, line_side (by decide) (by decide) t, rfl⟩, ln_point s _ _ _ _, ?_⟩
    rintro (h | h)
    · exact h
    · have := (c0 _ _ (P1742.share_bary (mp1 s) h)).2
      simp [rc] at this
      linarith [ht.2]

theorem st_pair (a : Wire (ST4.size n)) : (st a).Pairwise fun x y =>
    Disjoint (flagLinePoint s x '' Ico 0 1) (flagLinePoint s y '' Ico 0 1) := by
  rcases a with a | ⟨a, _ | _⟩ <;> simp only [st, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, List.Pairwise.nil, and_true, false_imp_iff, implies_true]
  rw [disjoint_left]
  rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, h⟩
  rw [ln_point, ln_point] at h
  have h1 := pl_inj h
  have e1 := line_exact 0 1 (Ico_subset_Icc_self ht)
  have e2 := line_exact 1 0 (Ico_subset_Icc_self hu)
  have h2 := P1742.share_bary (mp1 s) h1
  refine flip_ne a (half_dart (mp1 s) h1 ?_ ?_)
  · rw [b1, e2]; simp [rc]; linarith [hu.2]
  · rw [h2, b0, e1]; simp [rc]; linarith [ht.2]

theorem ln_image (t : Flag (ST4.size n)) {i j k : Fin 3} (hij : i ≠ j) (hik : k ≠ i) (hjk : k ≠ j) :
    flagLinePoint s (ln t i j) '' Icc 0 1 = pl s '' (pt (mp1 s) t '' {p | barycentric p k = 0}) := by
  ext z; constructor
  · rintro ⟨u, hu, rfl⟩
    rw [ln_point]; exact ⟨_, ⟨_, line_side hik hjk u, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    have hb : ∀ m, 0 ≤ barycentric p m := by
      intro m
      have := p.2
      obtain ⟨h1, h2, h3⟩ := this
      fin_cases m
      · change 0 ≤ 1 - p.val.1 - p.val.2; linarith
      · exact h1
      · exact h2
    have hs : barycentric p 0 + barycentric p 1 + barycentric p 2 = 1 := by rw [b0, b1, b2]; ring
    have hij' : barycentric p i + barycentric p j = 1 := by
      have hp : barycentric p k = 0 := hp
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp at hij hik hjk hp ⊢ <;> linarith
    have hu : barycentric p j ∈ Icc (0:ℝ) 1 := ⟨hb j, by linarith [hb i]⟩
    refine ⟨_, hu, ?_⟩
    rw [ln_point]
    congr 2
    refine Subtype.ext ?_
    rw [line_exact i j hu]
    have hp : barycentric p k = 0 := hp
    refine Prod.ext ?_ ?_ <;> fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [rc, b0, b1, b2] at hij hik hjk hp hij' ⊢ <;> linarith

theorem st_range (a : Wire (ST4.size n)) :
    ⋃ x ∈ st a, flagLinePoint s x '' Icc 0 1 = pl s '' (web (mp1 s)).arc a := by
  rcases a with a | ⟨a, _ | _⟩ <;> simp only [st, List.mem_cons, List.not_mem_nil, or_false,
    iUnion_iUnion_eq_or_left, iUnion_iUnion_eq_left]
  · rw [ln_image (k := 2) _ (by decide) (by decide) (by decide), ln_image (k := 2) _ (by decide) (by decide) (by decide),
      ← image_union]; rfl
  · rw [ln_image (k := 1) _ (by decide) (by decide) (by decide)]; rfl
  · rw [ln_image (k := 1) _ (by decide) (by decide) (by decide)]; rfl

/-! ### The code of a cycle -/

theorem path_tr {S : Wire (ST4.size n) → Prop} {u v} {l : List (Wire (ST4.size n))} (h : (web (mp1 s)).Path S u l v) :
    Tr s (pl s u) (l.flatMap st) (pl s v) := by
  induction h with
  | nil => exact rfl
  | cons d l v _ _ _ _ ih => rw [List.flatMap_cons]; exact (st_tr d).append ih

/-- **The polygon of a cycle** is valid, closed, injective, and draws the cycle. -/
theorem poly_cycle {S : Wire (ST4.size n) → Prop} {e : Wire (ST4.size n)} {l : List (Wire (ST4.size n))}
    (h : (web (mp1 s)).Path S ((web (mp1 s)).org ((web (mp1 s)).flip e)) l ((web (mp1 s)).org e))
    (h1 : ∀ d ∈ l, d ≠ (web (mp1 s)).flip e) (b : ST1.Sphere) :
    let γ := polygonalCurve s b ((e :: l).flatMap st)
    γ 0 = γ 1 ∧ InjOn γ {t | (t:ℝ) < 1} ∧ range γ = pl s '' ((web (mp1 s)).arc e ∪ (web (mp1 s)).un l) := by
  have hw : (e :: l).flatMap st ≠ ([] : PolygonalCode) := by
    rw [List.flatMap_cons]; exact List.append_ne_nil_of_left_ne_nil (st_ne e) _
  have ht : Tr s (pl s ((web (mp1 s)).org e)) ((e :: l).flatMap st) (pl s ((web (mp1 s)).org e)) := by
    rw [List.flatMap_cons]; exact (st_tr e).append (path_tr h)
  have hv : PolygonalCode.Valid ((e :: l).flatMap st) s := by
    refine ⟨fun a ha => ?_, ht.link⟩
    obtain ⟨d, -, hd⟩ := List.mem_flatMap.1 ha
    exact st_ok d a hd
  have hcont : Continuous fun t : unitInterval => polygonalPoint s b ((e :: l).flatMap st) t :=
    (polygonalPoint_continuous s b hv).comp continuous_subtype_val
  have hγ : ∀ t, polygonalCurve s b ((e :: l).flatMap st) t = polygonalPoint s b ((e :: l).flatMap st) t := by
    intro t; unfold polygonalCurve; rw [dite_eq_left hcont]; rfl
  have hpair : (e :: l).Pairwise fun a d => ∀ x ∈ st a, ∀ y ∈ st d,
      Disjoint (flagLinePoint s x '' Ico 0 1) (flagLinePoint s y '' Ico 0 1) := by
    have hnod : ((e :: l).map (web (mp1 s)).org).Nodup := by
      rw [List.map_cons, List.nodup_cons]; exact ⟨h.nodup.2, h.nodup.1⟩
    have hp : (e :: l).Pairwise fun a d => (web (mp1 s)).org a ≠ (web (mp1 s)).org d := List.pairwise_map.1 hnod
    refine hp.imp_of_mem ?_
    intro a d ha hd had x hx y hy
    have hne : d ≠ a := by rintro rfl; exact had rfl
    have hnf : d ≠ (web (mp1 s)).flip a := by
      rintro rfl
      rcases List.mem_cons.1 ha with rfl | ha <;> rcases List.mem_cons.1 hd with hd | hd
      · exact (web (mp1 s)).flip_ne _ hd
      · exact h1 _ hd rfl
      · exact h1 a ha (by rw [← hd, (web (mp1 s)).flip_flip])
      · exact h.no_flip a ha hd
    rw [disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨u, hu, hut⟩
    obtain ⟨z, hz, h2, h3⟩ := st_half (s := s) a x hx t ht
    obtain ⟨z', hz', h4, h5⟩ := st_half (s := s) d y hy u hu
    obtain rfl : z' = z := pl_inj (h4.symm.trans (hut.trans h2))
    exact had ((h3 ((web (mp1 s)).meet a d hne hnf ⟨hz, hz'⟩)).symm.trans
      (h5 ((web (mp1 s)).meet' a d hne hnf ⟨hz, hz'⟩)))
  refine ⟨?_, ?_, ?_⟩
  · rw [hγ, hγ]
    change polygonalPoint s b _ 0 = polygonalPoint s b _ 1
    rw [poly_zero s hw, poly_one s hw, ht.first hw, ht.last hw]
  · refine InjOn.congr (poly_inj hw hv.2 ?_ ?_ b) fun t _ => (hγ t).symm
    · intro a ha
      obtain ⟨d, -, hd⟩ := List.mem_flatMap.1 ha
      exact st_inj d a hd
    · exact List.pairwise_flatMap.2 ⟨fun a _ => st_pair a, hpair⟩
  · rw [show range (polygonalCurve s b ((e :: l).flatMap st)) =
      range (fun t : unitInterval => polygonalPoint s b ((e :: l).flatMap st) t) from congrArg range (funext hγ),
      poly_range hw hv.2]
    have hun : ∀ l : List (Wire (ST4.size n)), ⋃ a ∈ l.flatMap st, flagLinePoint s a '' Icc 0 1 =
        pl s '' (web (mp1 s)).un l := by
      intro l
      ext z
      simp only [mem_iUnion, List.mem_flatMap, exists_prop]
      constructor
      · rintro ⟨x, ⟨d, hd, hx⟩, hz⟩
        have : z ∈ pl s '' (web (mp1 s)).arc d := st_range (s := s) d ▸ mem_iUnion₂.2 ⟨x, hx, hz⟩
        obtain ⟨y, hy, rfl⟩ := this
        exact ⟨y, (web (mp1 s)).mem_un.2 ⟨d, hd, hy⟩, rfl⟩
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨d, hd, hy⟩ := (web (mp1 s)).mem_un.1 hy
        have : pl s y ∈ ⋃ x ∈ st d, flagLinePoint s x '' Icc 0 1 := st_range (s := s) d ▸ mem_image_of_mem _ hy
        obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 this
        exact ⟨x, ⟨d, hd, hx⟩, hz⟩
    rw [hun]
    congr 1
    ext z; simp [Web.mem_un]

end CriticalFK.P1486
