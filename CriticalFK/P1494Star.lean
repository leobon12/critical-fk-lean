import CriticalFK.P1494List
import CriticalFK.P1492Quiet
import CriticalFK.P1587Connected

/-! P1494: the separator of the sample itself. Three stars around the near set stay on its side, three stars
around the far set stay off it, the drawn edges are quiet, and the rim shows the side on one interval only. -/
noncomputable section
open Set Function Topology Filter MoT.Top.Moore
open scoped Classical
namespace CriticalFK.P1494
open ST1 S03 I01 P490 P1742 P1486 P579

section Stars
variable {n : ℕ+} {M : Decorated n} {D : EmbeddedDisk M}

theorem star_one {A B : Set (FlagSphere M.1.val)} : Disjoint (starHull D A) B ↔ Disjoint A (starHull D B) := by
  have key : ∀ {A B : Set (FlagSphere M.1.val)}, Disjoint (starHull D A) B → Disjoint A (starHull D B) := by
    intro A B h
    rw [disjoint_left]; intro x hx hx'
    obtain ⟨z, hz, hz'⟩ := P1492.star_swap hx hx'
    exact disjoint_left.1 h hz' hz
  exact ⟨key, fun h => (key h.symm).symm⟩

theorem star_iter (k : ℕ) : ∀ {A B : Set (FlagSphere M.1.val)}, Disjoint ((starHull D)^[k] A) B ↔ Disjoint ((starHull D)^[k] B) A := by
  induction k with
  | zero => exact disjoint_comm
  | succ k ih =>
    intro A B
    rw [iterate_succ_apply', star_one, ih, iterate_succ_apply, disjoint_comm]

theorem range_conn (t : Flag n) : IsPreconnected (range (flagInclusion M.1.val t)) := by
  rw [← image_univ]
  exact (pre_conv fun _ _ _ _ _ _ _ _ _ _ _ => mem_univ _).image _ (P84.inclusion_continuous _ t).continuousOn

/-- A star does not cross a curve which it does not meet. -/
theorem star_in {A U U' Γ : Set (FlagSphere M.1.val)} (hU : IsOpen U) (hU' : IsOpen U') (hd : Disjoint U U')
    (hc : Γᶜ ⊆ U ∪ U') (hA : A ⊆ U) (hΓ : Disjoint (starHull D A) (Γ ∩ D.cell)) : starHull D A ⊆ U := by
  have key : ∀ T : Set (FlagSphere M.1.val), IsPreconnected T → T ⊆ D.cell → (T ∩ A).Nonempty → T ⊆ starHull D A → T ⊆ U := by
    rintro T h1 h2 ⟨z, hz, hz'⟩ h3
    exact h1.subset_left_of_subset_union hU hU' hd
      (fun x hx => hc fun hx' => disjoint_left.1 hΓ (h3 hx) ⟨hx', h2 hx⟩) ⟨z, hz, hA hz'⟩
  rintro x ((hx | hx) | hx)
  · exact hA hx
  · obtain ⟨t, ⟨ht, hz⟩, hx⟩ := mem_iUnion₂.1 hx
    exact key _ (range_conn t) (P1487.flag_cell ht) hz (P1492.star_flag ht hz) hx
  · obtain ⟨a, hz, hx⟩ := mem_iUnion₂.1 hx
    exact key _ (P1587.trace_connected _) (P1487.trace_cell D a) hz (P1492.star_side hz) hx

end Stars

section Sep
variable {p : ℕ} {D : S03.Disk p}

/-- The separator, read on the flag sphere: curve `Γ`, its part `R` in the disk, its side `S`. -/
structure Sep (red : Bool) (J : JoinedDisk p D) (near far Γ R S : Set (FlagSphere (mp J).1.val)) : Prop where
  op : IsOpen S
  scc : IsSCC Γ
  cl : closure S = S ∪ Γ
  dis : Disjoint S Γ
  RK : R ⊆ K red J
  GK : Γ ∩ K red J ⊆ R
  RG : R ⊆ Γ
  star : Disjoint ((starHull (Coloured.interiorAt red J))^[3] R) (near ∪ far)
  near : near ⊆ S
  far : Disjoint far (S ∪ Γ)

variable {red : Bool} {J : JoinedDisk p D} {near far Γ R S : Set (FlagSphere (mp J).1.val)}

abbrev Ex (Γ S : Set (FlagSphere (mp J).1.val)) : Set (FlagSphere (mp J).1.val) := (S ∪ Γ)ᶜ

namespace Sep
variable (q : Sep red J near far Γ R S)
include q

theorem ex_open : IsOpen (Ex Γ S) := by unfold Ex; rw [← q.cl]; exact isClosed_closure.isOpen_compl
omit q in
theorem ex_dis : Disjoint S (Ex Γ S) := disjoint_left.2 fun _ h h' => h' (.inl h)
omit q in
theorem ex_cov : Γᶜ ⊆ S ∪ Ex Γ S := fun z hz => by
  by_cases h : z ∈ S
  · exact .inl h
  · exact .inr fun h' => h'.elim h hz

theorem hull_near : ∀ k ≤ 3, (starHull (Coloured.interiorAt red J))^[k] near ⊆ S := by
  intro k
  induction k with
  | zero => intro _; exact q.near
  | succ k ih =>
    intro hk
    rw [iterate_succ_apply']
    refine star_in q.op q.ex_open Sep.ex_dis ex_cov (ih (by omega)) ?_
    rw [← iterate_succ_apply' (starHull (Coloured.interiorAt red J))]
    refine Disjoint.mono_right q.GK ((star_iter _).1 ?_)
    exact (q.star.mono_right subset_union_left).mono_left (starHull_iterate_mono _ _ hk)

theorem hull_far : ∀ k ≤ 3, (starHull (Coloured.interiorAt red J))^[k] far ⊆ Ex Γ S := by
  intro k
  induction k with
  | zero => intro _; exact fun z hz h => disjoint_left.1 q.far hz h
  | succ k ih =>
    intro hk
    rw [iterate_succ_apply']
    refine star_in q.ex_open q.op Sep.ex_dis.symm (by rw [union_comm]; exact ex_cov) (ih (by omega)) ?_
    rw [← iterate_succ_apply' (starHull (Coloured.interiorAt red J))]
    refine Disjoint.mono_right q.GK ((star_iter _).1 ?_)
    exact (q.star.mono_right subset_union_right).mono_left (starHull_iterate_mono _ _ hk)

/-- The first claim of the lemma. -/
theorem apart : Disjoint ((starHull (Coloured.interiorAt red J))^[3] near) far :=
  disjoint_left.2 fun _ h h' => q.hull_far 0 (by norm_num) h' (.inl (q.hull_near 3 le_rfl h))

theorem hull_one : Disjoint (starHull (Coloured.interiorAt red J) R) (near ∪ far) :=
  q.star.mono_left (starHull_iterate_mono _ _ (k := 1) (m := 3) (by norm_num))

theorem R_ex : Disjoint R (Ex Γ S) := disjoint_left.2 fun _ h h' => h' (.inr (q.RG h))
theorem R_S : Disjoint R S := q.dis.symm.mono_left q.RG

theorem quiet_R (h : Coloured.ExactAt red J) (hp : 0 < p) : R ⊆ quiet red (Coloured.interiorAt red J) (near ∪ far) := by
  intro z hz
  exact P1492.quiet_of_star (geo h) rfl hp (q.RK hz) fun h' => disjoint_left.1 (star_one.1 q.hull_one) hz h'

/-- The darts of the drawn half edges are quiet. -/
theorem quiet_dart (h : Coloured.ExactAt red J) {d} (hd : half (mp J) d ⊆ R) :
    d ∈ quietDarts red (Coloured.interiorAt red J) (near ∪ far) := by
  have h1 : Disjoint (half (mp J) d) (near ∪ far) := q.hull_one.mono_left (hd.trans (subset_starHull _ _))
  cases red with
  | true => exact ⟨hd.trans q.RK, h1⟩
  | false =>
    have key : half (mp J) (edgeFlip _ d) ⊆ K false J ∧ half (mp J) (edgeFlip _ d) ⊆ starHull (Coloured.interiorAt false J) R := by
      by_cases hr : RingFlag J (d, false)
      · have hr' : RingFlag J (edgeFlip _ d, true) := by
          have := (ring_across h (t := (d, false)) (i := 0) (by decide)).2 hr
          simpa [across] using this
        obtain ⟨a, ha⟩ := ring_base h hr'
        have h2 : seam (mp J) (edgeFlip _ d, true) = (d, false) := by
          have h3 := ring_seam_eq h hr' (i := 0) (by decide) (by decide)
          rw [h3]; simp [across]
        have h4 : (tutteSideTrace (mp J) ((Coloured.interiorAt false J).dart a) ∩ R).Nonempty := by
          refine ⟨V (mp J) d, ?_, hd (V_half _ d)⟩
          have := (ha (triangleCorner 0) (by rw [bary_c, ite_eq_right (by decide)])).2
          rwa [h2] at this
        have h5 : half (mp J) (edgeFlip _ d) ⊆ tutteSideTrace (mp J) ((Coloured.interiorAt false J).dart a) := by
          rintro _ ⟨r, hr, rfl⟩
          have := (ha r hr).1
          rwa [half_true (mp J) _ hr] at this
        exact ⟨h5.trans (side_cell a), h5.trans (P1492.star_side h4)⟩
      · have hr' : ¬ RingFlag J (edgeFlip _ d, true) := by
          have := (ring_across h (t := (d, false)) (i := 0) (by decide)).not.2 hr
          simpa [across] using this
        have ht := flag_mem h hr'
        have h4 : (range (flagInclusion (mp J).1.val (edgeFlip _ d, true)) ∩ R).Nonempty := by
          refine ⟨mid (mp J) d, ⟨triangleCorner 1, ?_⟩, hd (mid_half _ d)⟩
          exact (half_true (mp J) _ (by rw [bary_c, ite_eq_right (by decide)])).trans (mid_flip (mp J) d)
        have h5 : half (mp J) (edgeFlip _ d) ⊆ range (flagInclusion (mp J).1.val (edgeFlip _ d, true)) := by
          rintro _ ⟨r, hr, rfl⟩; exact ⟨r, half_true (mp J) _ hr⟩
        exact ⟨h5.trans (P1487.flag_cell ht), h5.trans (P1492.star_flag ht h4)⟩
    exact ⟨union_subset (hd.trans q.RK) key.1, disjoint_union_left.2 ⟨h1, q.hull_one.mono_left key.2⟩⟩

/-- A point of the disk: near side, far side, or quiet. -/
theorem quiet_off_star {x} (hx : x ∈ quiet red (Coloured.interiorAt red J) (near ∪ far)) : x ∈ S ∨ x ∈ Ex Γ S ∨ x ∈ R := by
  by_cases h1 : x ∈ Γ
  · exact .inr (.inr (q.GK ⟨h1, P1492.quiet_cell hx⟩))
  · exact (ex_cov h1).imp id .inl

end Sep

theorem isArc_of {X : Type*} [TopologicalSpace X] {f : ℝ → X} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (hi : InjOn f (Icc a b)) : IsArc (f '' Icc a b) (f a) (f b) := by
  have h0 : 0 < b - a := sub_pos.2 hab
  have hm : ∀ t : unitInterval, a + t * (b - a) ∈ Icc a b := fun t =>
    ⟨by nlinarith [t.2.1], by nlinarith [t.2.2]⟩
  refine ⟨fun t => f (a + t * (b - a)), hf.comp (by fun_prop), ?_, by simp, by simp, ?_⟩
  · intro s t h
    have := hi (hm s) (hm t) h
    exact Subtype.ext (mul_right_cancel₀ h0.ne' (add_left_cancel this))
  · ext z; constructor
    · rintro ⟨t, rfl⟩; exact ⟨_, hm t, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      refine ⟨⟨(s-a)/(b-a), div_nonneg (by linarith [hs.1]) h0.le, (div_le_one h0).2 (by linarith [hs.2])⟩, ?_⟩
      simp only; congr 1; field_simp; ring

/-- **The rim of the sample.** -/
theorem Sep.rim_pattern (q : Sep red J near far Γ R S) (h : Coloured.ExactAt red J) (hRc : IsClosed R)
    (hRp : IsPreconnected R) (hH : ∀ z ∈ R, ∃ d, half (mp J) d ⊆ R ∧ z ∈ half (mp J) d) (hne : R.Nonempty)
    (h0 : base h 0 ⊆ Ex Γ S) (h1 : base h (2*p-1) ⊆ Ex Γ S) :
    ((∀ m < 2*p, Disjoint (base h m) S) ∧ (IsSCC R ∨ ∃ u v, IsArc R u v)) ∨
    ∃ m1 m2, 1 ≤ m1 ∧ m1 < m2 ∧ m2 < 2*p ∧ (∀ m < 2*p, m1 ≤ m ∧ m < m2 → Disjoint (base h m) (Ex Γ S)) ∧
      (∀ m < 2*p, ¬ (m1 ≤ m ∧ m < m2) → Disjoint (base h m) S) ∧ IsArc R (rc' h m1) (rc' h m2) ∧ ¬ Γ ⊆ R := by
  have := P70.flagSphere_t2 (mp J).1.val
  have ctr_base : ∀ m, pt (mp J) (rf h m) (ctr red) ∈ base h m := fun m => ⟨_, ctr_mem.1, rfl⟩
  have off : ∀ m, base h m ⊆ Ex Γ S → ¬ Lab red J S (rf h m) := by
    intro m hm hl
    refine Lq_not (S' := Ex Γ S) Sep.ex_dis hl ?_
    have : pt (mp J) (rf h m) ⁻¹' Ex Γ S ∈ 𝓝 (ctr red) :=
      (q.ex_open.preimage (P84.inclusion_continuous (mp J).1.val _)).mem_nhds (hm (ctr_base m))
    filter_upwards [this] with _ h _ using h
  by_cases hΓ : Γ ⊆ R
  · have hΓ' : Γ = R := hΓ.antisymm q.RG
    left
    have good : ∀ {t}, RingFlag J t → ∀ r, Good red J Γ t r := fun ht r =>
      Eventually.of_forall fun r' h2 h3 => not_cell h ht h2 (q.RK (hΓ h3))
    refine ⟨?_, .inl (hΓ' ▸ q.scc)⟩
    have key : ∀ m < 2*p, ¬ Lab red J S (rf h m) := by
      intro m
      induction m with
      | zero => intro _; exact off 0 h0
      | succ m ih =>
        intro hm hl
        have hrs := rf_succ h hm
        have h2 : rf h m = across (mp J).1.val (th red (crn red (m+1))) (rf h (m+1)) := by rw [hrs, P70.across_involutive]
        refine ih (by omega) ?_
        rw [h2]
        exact lab_across q.op q.ex_open Sep.ex_dis Sep.ex_cov _ (crn_ap _) (fun _ _ => good (rf_ring h hm) _)
          (fun _ _ => h2 ▸ good (rf_ring h (by omega)) _) (good (rf_ring h hm) _) (h2 ▸ good (rf_ring h (by omega)) _) hl
    intro m hm
    rw [disjoint_left]; rintro _ ⟨r, hr, rfl⟩ hz
    exact key m hm (lab_of_mem q.op q.ex_open Sep.ex_dis Sep.ex_cov (fun _ _ => good (rf_ring h hm) _) hr hz)
  obtain ⟨c, hc, hc'⟩ := not_subset.1 hΓ
  obtain ⟨f, a, b, hf, h0a, hab, hb1, hΓ1, hR1, hi, h01⟩ := arc_param q.scc hRc hRp q.RG hne hc hc'
  have hi' : InjOn f (Icc a b) := hi.mono fun s (hs : s ∈ Icc a b) => (⟨h0a.le.trans hs.1, hs.2.trans_lt hb1⟩ : s ∈ Ico (0:ℝ) 1)
  have hab : a < b := by
    refine lt_of_le_of_ne hab ?_
    rintro rfl
    obtain ⟨z, hz⟩ := hne
    obtain ⟨d, hd, -⟩ := hH z hz
    rw [← hR1, Icc_self, image_singleton] at hd
    have h2 : V (mp J) d = mid (mp J) d := (hd (V_half _ d)).trans (hd (mid_half _ d)).symm
    have := congrArg (fun r => barycentric r 0) (pt_inj (mp J) _ h2)
    simp [bary_c] at this
  have ca : ∃ t k, f a = pt (mp J) t (triangleCorner k) := by
    obtain ⟨d, hd, hz⟩ := hH (f a) (hR1 ▸ ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩)
    rcases end_corner (mp J) hf hab.le hi' (hR1 ▸ hd) hz with e | e
    · exact ⟨_, _, e⟩
    · exact ⟨_, _, e⟩
  have cb : ∃ t k, f b = pt (mp J) t (triangleCorner k) := by
    obtain ⟨d, hd, hz⟩ := hH (f b) (hR1 ▸ ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩)
    have e1 : (fun s => f (-s)) '' Icc (-b) (-a) = R := by
      rw [← hR1, ← image_neg_Icc, image_image]; simp
    have hi2 : InjOn (fun s => f (-s)) (Icc (-b) (-a)) := by
      intro s hs t ht hst
      exact neg_injective (hi' ⟨by linarith [hs.2], by linarith [hs.1]⟩ ⟨by linarith [ht.2], by linarith [ht.1]⟩ hst)
    rcases end_corner (mp J) (f := fun s => f (-s)) (by fun_prop) (by linarith) hi2 (e1 ▸ hd) (by simpa using hz) with e | e
    · exact ⟨_, _, ((congrArg f (neg_neg b)).symm.trans e :)⟩
    · exact ⟨_, _, ((congrArg f (neg_neg b)).symm.trans e :)⟩
  have harc : IsArc R (f a) (f b) := hR1 ▸ isArc_of hf hab hi'
  obtain ⟨l1, l2, l3⟩ := labels h q.op q.ex_open Sep.ex_dis Sep.ex_cov q.RK (fun z hz hz' hk => hz' (q.GK ⟨hz, hk⟩)) hf h0a hab hb1
    hΓ1 hR1 hi h01 ca cb (off _ h0) (off _ h1)
  have l1' : ∀ m < 2*p, ¬ Lab red J S (rf h m) → Disjoint (base h m) S := by
    intro m hm hl
    rw [disjoint_left]; rintro _ ⟨r, hr, rfl⟩ hz
    exact hl (l1 m hm r hr hz)
  rcases l3 with l3 | ⟨m1, m2, a1, a2, a3, a4, a5⟩
  · exact .inl ⟨fun m hm => l1' m hm (l3 m hm), .inr ⟨_, _, harc⟩⟩
  · right
    refine ⟨m1, m2, a1, a2, a3, fun m hm hl => ?_, fun m hm hl => l1' m hm ((a4 m hm).not.2 hl), ?_, hΓ⟩
    · rw [disjoint_left]; rintro _ ⟨r, hr, rfl⟩ hz
      exact l2 m hm r hr hz ((a4 m hm).2 hl)
    · rcases a5 with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · rw [e1, e2]; exact harc
      · rw [e1, e2]; exact MoT.Pf.S01_M4.isArc_symm harc

end Sep
end CriticalFK.P1494
