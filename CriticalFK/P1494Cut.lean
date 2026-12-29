import CriticalFK.P1494Cycle

/-! P1494: the separator in the second disk. The drawn edges are carried by `φ`; the two sides, enlarged by the
omitted data `N` and `F`, and the labels of the rim decide how the curve is closed through the cap point. -/
noncomputable section
open Set Function Topology Filter MoT.Top.Moore
open scoped Classical
namespace CriticalFK.P1494
open ST1 S03 I01 P490 P1742 P1486 P579

variable {p p' : ℕ} {D : S03.Disk p} {D' : S03.Disk p'} {red : Bool} {J : JoinedDisk p D} {J' : JoinedDisk p' D'}

/-- What is used of `H19.Carried` apart from the times and the rim. -/
structure Moved (red : Bool) (J : JoinedDisk p D) (J' : JoinedDisk p' D') (near far : Set (FlagSphere (mp J).1.val))
    (φ : FlagSphere (mp J).1.val → FlagSphere (mp J').1.val) (N F : Set (FlagSphere (mp J').1.val)) : Prop where
  cont : ContinuousOn φ (quiet red (Coloured.interiorAt red J) (near ∪ far))
  inj : InjOn φ (quiet red (Coloured.interiorAt red J) (near ∪ far))
  Nc : IsClosed N
  Fc : IsClosed F
  NF : Disjoint N F
  cover : N ∪ φ '' quiet red (Coloured.interiorAt red J) (near ∪ far) ∪ F = K red J'
  toN : ∀ x ∈ quiet red (Coloured.interiorAt red J) (near ∪ far), φ x ∈ N → x ∈ (starHull (Coloured.interiorAt red J))^[2] near
  toF : ∀ x ∈ quiet red (Coloured.interiorAt red J) (near ∪ far), φ x ∈ F → x ∈ (starHull (Coloured.interiorAt red J))^[2] far

/-- `H19.SamePlace` for any two sets. -/
def Place (red : Bool) (J : JoinedDisk p D) (near far : Set (FlagSphere (mp J).1.val))
    (φ : FlagSphere (mp J).1.val → FlagSphere (mp J').1.val) (N F : Set (FlagSphere (mp J').1.val))
    (T : Set (FlagSphere (mp J).1.val)) (T' : Set (FlagSphere (mp J').1.val)) : Prop :=
  (T ⊆ quiet red (Coloured.interiorAt red J) (near ∪ far) ∧ T' = φ '' T) ∨
  (T ⊆ (starHull (Coloured.interiorAt red J))^[2] near ∧ T' ⊆ N) ∨
  (T ⊆ (starHull (Coloured.interiorAt red J))^[2] far ∧ T' ⊆ F)

variable {near far Γ R S : Set (FlagSphere (mp J).1.val)} {φ : FlagSphere (mp J).1.val → FlagSphere (mp J').1.val}
  {N F : Set (FlagSphere (mp J').1.val)}

/-- The two sides in the second disk. -/
def As (red : Bool) (J : JoinedDisk p D) (near far S : Set (FlagSphere (mp J).1.val))
    (φ : FlagSphere (mp J).1.val → FlagSphere (mp J').1.val) (N : Set (FlagSphere (mp J').1.val)) : Set (FlagSphere (mp J').1.val) :=
  N ∪ φ '' (quiet red (Coloured.interiorAt red J) (near ∪ far) ∩ S)

section Sides
variable (q : Sep red J near far Γ R S) (h : Coloured.ExactAt red J) (hp : 0 < p) (v : Moved red J J' near far φ N F)
include q v

theorem As_B : Disjoint (As red J near far S φ N) (As red J near far (Ex Γ S) φ F) := by
  have n2 := q.hull_near 2 (by norm_num)
  have f2 := q.hull_far 2 (by norm_num)
  have e := disjoint_left.1 (Sep.ex_dis (Γ := Γ) (S := S))
  rw [disjoint_left]
  rintro z (hz | ⟨x, ⟨hx, hx'⟩, rfl⟩) (hz' | ⟨y, ⟨hy, hy'⟩, he⟩)
  · exact disjoint_left.1 v.NF hz hz'
  · subst he; exact e (n2 (v.toN y hy hz)) hy'
  · exact e hx' (f2 (v.toF x hx hz'))
  · exact e hx' (v.inj hy hx he ▸ hy')

include h hp in
theorem As_R : Disjoint (As red J near far S φ N) (φ '' R) := by
  have n2 := q.hull_near 2 (by norm_num)
  rw [disjoint_left]
  rintro z (hz | ⟨x, ⟨hx, hx'⟩, rfl⟩) ⟨y, hy, he⟩
  · subst he; exact disjoint_left.1 q.R_S hy (n2 (v.toN y (q.quiet_R h hp hy) hz))
  · exact disjoint_left.1 q.R_S hy (v.inj (q.quiet_R h hp hy) hx he ▸ hx')

include h hp in
theorem Bs_R : Disjoint (As red J near far (Ex Γ S) φ F) (φ '' R) := by
  have f2 := q.hull_far 2 (by norm_num)
  rw [disjoint_left]
  rintro z (hz | ⟨x, ⟨hx, hx'⟩, rfl⟩) ⟨y, hy, he⟩
  · subst he; exact disjoint_left.1 q.R_ex hy (f2 (v.toF y (q.quiet_R h hp hy) hz))
  · exact disjoint_left.1 q.R_ex hy (v.inj (q.quiet_R h hp hy) hx he ▸ hx')

include h hp in
theorem As_cover : As red J near far S φ N ∪ As red J near far (Ex Γ S) φ F ∪ φ '' R = K red J' := by
  rw [← v.cover]
  ext z; constructor
  · rintro (((hz | ⟨x, hx, rfl⟩) | (hz | ⟨x, hx, rfl⟩)) | ⟨x, hx, rfl⟩)
    · exact .inl (.inl hz)
    · exact .inl (.inr ⟨x, hx.1, rfl⟩)
    · exact .inr hz
    · exact .inl (.inr ⟨x, hx.1, rfl⟩)
    · exact .inl (.inr ⟨x, q.quiet_R h hp hx, rfl⟩)
  · rintro ((hz | ⟨x, hx, rfl⟩) | hz)
    · exact .inl (.inl (.inl hz))
    · rcases q.quiet_off_star hx with h1 | h1 | h1
      · exact .inl (.inl (.inr ⟨x, ⟨hx, h1⟩, rfl⟩))
      · exact .inl (.inr (.inr ⟨x, ⟨hx, h1⟩, rfl⟩))
      · exact .inr ⟨x, h1, rfl⟩
    · exact .inl (.inr (.inl hz))

omit q in
theorem image_closed' {T : Set (FlagSphere (mp J).1.val)} (hT : IsClosed T) :
    IsClosed (φ '' (quiet red (Coloured.interiorAt red J) (near ∪ far) ∩ T)) := by
  have := P70.flagSphere_t2 (mp J').1.val
  have := P70.flagSphere_t2 (mp J).1.val
  have hc : CompactSpace (FlagSphere (mp J).1.val) := (plH J.sample).symm.compactSpace
  exact ((P1492.quiet_closed.inter hT).isCompact.image_of_continuousOn (v.cont.mono inter_subset_left)).isClosed

include h hp in
theorem As_closed : IsClosed (As red J near far S φ N ∪ φ '' R) := by
  have h1 : As red J near far S φ N ∪ φ '' R = N ∪ φ '' (quiet red (Coloured.interiorAt red J) (near ∪ far) ∩ (S ∪ Γ)) := by
    unfold As
    rw [union_assoc, ← image_union]
    congr 2
    ext x; constructor
    · rintro (hx | hx)
      · exact ⟨hx.1, .inl hx.2⟩
      · exact ⟨q.quiet_R h hp hx, .inr (q.RG hx)⟩
    · rintro ⟨hx, hx' | hx'⟩
      · exact .inl ⟨hx, hx'⟩
      · exact .inr (q.GK ⟨hx', P1492.quiet_cell hx⟩)
  rw [h1]
  exact v.Nc.union (image_closed' v (q.cl ▸ isClosed_closure))

include h hp in
theorem Bs_closed : IsClosed (As red J near far (Ex Γ S) φ F ∪ φ '' R) := by
  have h1 : As red J near far (Ex Γ S) φ F ∪ φ '' R = F ∪ φ '' (quiet red (Coloured.interiorAt red J) (near ∪ far) ∩ Sᶜ) := by
    unfold As
    rw [union_assoc, ← image_union]
    congr 2
    ext x; constructor
    · rintro (hx | hx)
      · exact ⟨hx.1, fun h => hx.2 (.inl h)⟩
      · exact ⟨q.quiet_R h hp hx, disjoint_left.1 q.R_S hx⟩
    · rintro ⟨hx, hx'⟩
      rcases q.quiet_off_star hx with h1 | h1 | h1
      · exact (hx' h1).elim
      · exact .inl ⟨hx, h1⟩
      · exact .inr h1
  rw [h1]
  exact v.Fc.union (image_closed' v q.op.isClosed_compl)

theorem place_A {T : Set (FlagSphere (mp J).1.val)} {T'} (hT : Place red J near far φ N F T T') (hne : T.Nonempty)
    (hd : Disjoint T S) : Disjoint T' (As red J near far S φ N) := by
  have n2 := q.hull_near 2 (by norm_num)
  obtain ⟨x, hx⟩ := hne
  rcases hT with ⟨h1, rfl⟩ | ⟨h1, -⟩ | ⟨-, h2⟩
  · rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ (hz | ⟨w, ⟨hw, hw'⟩, he⟩)
    · exact disjoint_left.1 hd hy (n2 (v.toN y (h1 hy) hz))
    · exact disjoint_left.1 hd hy (v.inj hw (h1 hy) he ▸ hw')
  · exact (disjoint_left.1 hd hx (n2 (h1 hx))).elim
  · exact ((As_B q v).mono_right (h2.trans subset_union_left)).symm

theorem place_B {T : Set (FlagSphere (mp J).1.val)} {T'} (hT : Place red J near far φ N F T T') (hne : T.Nonempty)
    (hd : Disjoint T (Ex Γ S)) : Disjoint T' (As red J near far (Ex Γ S) φ F) := by
  have f2 := q.hull_far 2 (by norm_num)
  obtain ⟨x, hx⟩ := hne
  rcases hT with ⟨h1, rfl⟩ | ⟨-, h2⟩ | ⟨h1, -⟩
  · rw [disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ (hz | ⟨w, ⟨hw, hw'⟩, he⟩)
    · exact disjoint_left.1 hd hy (f2 (v.toF y (h1 hy) hz))
    · exact disjoint_left.1 hd hy (v.inj hw (h1 hy) he ▸ hw')
  · exact (As_B q v).mono_left (h2.trans subset_union_left)
  · exact (disjoint_left.1 hd hx (f2 (h1 hx))).elim

/-- A point and its copy lie on the same side. -/
theorem place_iff {x : FlagSphere (mp J).1.val} {x' : FlagSphere (mp J').1.val} (hT : Place red J near far φ N F {x} {x'}) :
    x' ∈ As red J near far S φ N ↔ x ∈ S := by
  constructor
  · intro hx
    by_contra hn
    exact disjoint_left.1 (place_A q v hT (singleton_nonempty x) (disjoint_singleton_left.2 hn)) rfl hx
  · intro hx
    rcases hT with ⟨h1, h2⟩ | ⟨-, h2⟩ | ⟨h1, -⟩
    · rw [image_singleton, singleton_eq_singleton_iff] at h2
      exact h2 ▸ .inr ⟨x, ⟨h1 rfl, hx⟩, rfl⟩
    · exact .inl (h2 rfl)
    · exact (disjoint_left.1 Sep.ex_dis hx (q.hull_far 2 (by norm_num) (h1 rfl))).elim

end Sides

section Curve
variable {σ : Dart (ST4.size J.index) → Dart (ST4.size J'.index)}

theorem half_image (c : Carry (mp J) (mp J') φ σ R) (hH : ∀ z ∈ R, ∃ d, half (mp J) d ⊆ R ∧ z ∈ half (mp J) d) :
    ∀ z ∈ φ '' R, ∃ d, half (mp J') d ⊆ φ '' R ∧ z ∈ half (mp J') d := by
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨d, hd, hz⟩ := hH z hz
  exact ⟨σ d, c.half hd ▸ image_mono hd, c.half hd ▸ mem_image_of_mem φ hz⟩

theorem corner_image (c : Carry (mp J) (mp J') φ σ R) (hH : ∀ z ∈ R, ∃ d, half (mp J) d ⊆ R ∧ z ∈ half (mp J) d)
    (q : Sep red J near far Γ R S) (h : Coloured.ExactAt red J) (h' : Coloured.ExactAt red J') {m m'} (hm : rc' h m ∈ R)
    (hmm : m % 2 = m' % 2) (hT : Place red J near far φ N F (base h m) (base h' m')) : φ (rc' h m) = rc' h' m' := by
  have hb := rc_mem_base h m
  have e : crn red m = crn red m' := by unfold crn; rw [hmm]
  rcases hT with ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · obtain ⟨d, hd, r, hr, he⟩ := hH _ hm
    obtain rfl := share_bary (mp J) he
    have h3 : φ (rc' h m) = pt (mp J') (σ d, false) (triangleCorner (crn red m')) := by
      rw [← he, ← e]; exact c.pts d hd _ hr
    rw [h3]
    refine base_corner_eq h' ?_
    rw [← h3, h2]; exact mem_image_of_mem φ hb
  · exact (disjoint_left.1 q.R_S hm (q.hull_near 2 (by norm_num) (h1 hb))).elim
  · exact (disjoint_left.1 q.R_ex hm (q.hull_far 2 (by norm_num) (h1 hb))).elim

/-- The labels `m1 ≤ m < m2` change at the two spokes only. -/
theorem spoke_change (h' : Coloured.ExactAt red J') {m1 m2 : ℕ} (h1 : 1 ≤ m1) (h2 : m2 < 2*p') {W : Set (FlagSphere (mp J').1.val)}
    (hW : spoke h' m1 ∪ spoke h' m2 ⊆ W) {t i} (ht : RingFlag J' t) (hi : i ≠ ap red)
    (hl : ¬ ((∃ m, m1 ≤ m ∧ m < m2 ∧ t = rf h' m) ↔ ∃ m, m1 ≤ m ∧ m < m2 ∧ across (mp J').1.val i t = rf h' m)) :
    ∀ q, barycentric q i = 0 → pt (mp J') t q ∈ W := by
  obtain ⟨m, hm, rfl⟩ := rf_surj h' ht
  have lab : ∀ k < 2*p', (∃ m, m1 ≤ m ∧ m < m2 ∧ rf h' k = rf h' m) ↔ m1 ≤ k ∧ k < m2 := by
    intro k hk; constructor
    · rintro ⟨m, a, b, e⟩; rw [rf_inj h' hk (by omega) e]; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨k, a, b, rfl⟩
  have t1 : th red 1 = ot red := rfl
  have t2 : th red (ot red) = 1 := by unfold th; rw [ite_eq_right (ot_one red)]
  have co : ∀ k, k % 2 = 1 → crn red k = 1 := fun k hk => by unfold crn; rw [ite_eq_left hk]
  have ce : ∀ k, k % 2 = 0 → crn red k = ot red := fun k hk => by unfold crn; rw [ite_eq_right (by omega)]
  have back : i = th red (crn red m) → ∀ q, barycentric q i = 0 → pt (mp J') (rf h' m) q ∈ W := by
    rintro rfl q hq
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · exfalso; apply hl
      have e : across (mp J').1.val (th red (crn red 0)) (rf h' 0) = rf h' (2*p'-1) := by
        rw [ce 0 rfl, t2, rf_wrap h' (by omega), P70.across_involutive]
      rw [e, lab _ hm, lab _ (by omega)]; omega
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m-1, by omega⟩
      have e : across (mp J').1.val (th red (crn red (k+1))) (rf h' (k+1)) = rf h' k := by
        rw [rf_succ h' hm, P70.across_involutive]
      rw [e, lab _ hm, lab _ (by omega)] at hl
      have : k + 1 = m1 ∨ k + 1 = m2 := by omega
      rcases this with rfl | rfl
      · exact hW (.inl ⟨q, hq, rfl⟩)
      · exact hW (.inr ⟨q, hq, rfl⟩)
  have fwd : i = th red (crn red (m+1)) → ∀ q, barycentric q i = 0 → pt (mp J') (rf h' m) q ∈ W := by
    rintro rfl q hq
    by_cases hm1 : m + 1 < 2*p'
    · have e := (rf_succ h' hm1).symm
      rw [e, lab _ hm, lab _ hm1] at hl
      have : m + 1 = m1 ∨ m + 1 = m2 := by omega
      have hg : pt (mp J') (rf h' m) q = pt (mp J') (rf h' (m+1)) q := by rw [← e]; exact (glue_eq (mp J') _ _ hq).symm
      rw [hg]
      rcases this with rfl | rfl
      · exact hW (.inl ⟨q, hq, rfl⟩)
      · exact hW (.inr ⟨q, hq, rfl⟩)
    · exfalso; apply hl
      obtain rfl : m = 2*p'-1 := by omega
      have e : across (mp J').1.val (th red (crn red (2*p'-1+1))) (rf h' (2*p'-1)) = rf h' 0 := by
        rw [ce _ (by omega), t2, rf_wrap h' (by omega)]
      rw [e, lab _ hm, lab _ (by omega)]; omega
  rcases Nat.mod_two_eq_zero_or_one m with h3 | h3 <;> rcases idx red i hi with rfl | rfl
  · exact back (by rw [ce _ h3, t2])
  · exact fwd (by rw [co _ (by omega), t1])
  · exact fwd (by rw [ce _ (by omega), t2])
  · exact back (by rw [co _ h3, t1])

/-- **The curve in the second disk.** The rims agree on the window `a, …, a+n-1` of half slots. -/
theorem cut (q : Sep red J near far Γ R S) (h : Coloured.ExactAt red J) (h' : Coloured.ExactAt red J') (hp : 0 < p)
    (v : Moved red J J' near far φ N F) (c : Carry (mp J) (mp J') φ σ R) (hRc : IsClosed R)
    (hRp : IsPreconnected R) (hH : ∀ z ∈ R, ∃ d, half (mp J) d ⊆ R ∧ z ∈ half (mp J) d) (hne : R.Nonempty)
    {a a' n : ℕ} (ha : 1 ≤ a) (ha' : 1 ≤ a') (hn : a + n ≤ 2*p) (hn' : a' + n ≤ 2*p') (hpar : a % 2 = a' % 2)
    (hy : ∀ m < 2*p, m < a ∨ a + n ≤ m + 1 → base h m ⊆ Ex Γ S)
    (hz : ∀ m < 2*p', m < a' ∨ a' + n ≤ m + 1 → base h' m ⊆ F)
    (hw : ∀ k < n, Place red J near far φ N F (base h (a+k)) (base h' (a'+k)))
    {x0 y0} (hx0 : x0 ∈ As red J near far S φ N) (hy0 : y0 ∈ As red J near far (Ex Γ S) φ F) :
    ∃ (C : Set (FlagSphere (mp J').1.val)) (T : Wr (ST4.size J'.index) → Prop) (e : Wr (ST4.size J'.index)) (l : List (Wr (ST4.size J'.index))),
      (net (mp J')).Path T ((net (mp J')).org ((net (mp J')).flip e)) l ((net (mp J')).org e) ∧ (net (mp J')).flip e ∉ l ∧
      (net (mp J')).arc e ∪ (net (mp J')).un l = C ∧ φ '' R ⊆ C ∧ C ∩ K red J' ⊆ φ '' R ∧ (Γ ⊆ R → C ⊆ φ '' R) ∧
      ∀ x ∈ As red J near far S φ N, ∀ y ∈ As red J near far (Ex Γ S) φ F, ¬ Off C x y := by
  have := P70.flagSphere_t2 (mp J').1.val
  have hRQ := q.quiet_R h hp
  have cov := As_cover q h hp v
  have dAR := As_R q h hp v
  have dBR := Bs_R q h hp v
  have hRK : φ '' R ⊆ K red J' := by rw [← cov]; exact subset_union_right
  have hAK : As red J near far S φ N ⊆ K red J' := by rw [← cov]; exact subset_union_left.trans subset_union_left
  have hBK : As red J near far (Ex Γ S) φ F ⊆ K red J' := by rw [← cov]; exact subset_union_right.trans subset_union_left
  have hRc' : IsClosed (φ '' R) := by
    have := image_closed' v hRc
    rwa [inter_eq_right.2 hRQ] at this
  have bne : ∀ m, (base h m).Nonempty := fun m => ⟨_, rc_mem_base h m⟩
  -- the labels in the second disk
  have offA : ∀ m < 2*p', (∀ k < n, m = a' + k → Disjoint (base h (a+k)) S) → Disjoint (base h' m) (As red J near far S φ N) := by
    intro m hm hk
    by_cases h1 : m < a' ∨ a' + n ≤ m + 1
    · exact ((As_B q v).mono_right ((hz m hm h1).trans subset_union_left)).symm
    · obtain ⟨k, rfl⟩ : ∃ k, m = a' + k := ⟨m - a', by omega⟩
      exact place_A q v (hw k (by omega)) (bne _) (hk k (by omega) rfl)
  obtain ⟨EF, hEF⟩ := uf_half (half_image c hH)
  rcases q.rim_pattern h hRc hRp hH hne (hy 0 (by omega) (by omega)) (hy _ (by omega) (by omega)) with
    ⟨l1, l2⟩ | ⟨m1, m2, m1a, m12, m2p, l1, l2, l3, l4⟩
  · -- the drawn part itself separates
    have sep : ∀ x ∈ As red J near far S φ N, ∀ y ∈ As red J near far (Ex Γ S) φ F, ¬ Off (φ '' R) x y := by
      intro x hx y hy'
      refine fan_sep h' (fun _ => False) cov (As_B q v) dAR (As_closed q h hp v) (Bs_closed q h hp v) hRc' subset_rfl
        ?_ (fun _ _ _ _ _ hf => hf) (fun t i _ _ hf => (hf Iff.rfl).elim) hx hy'
      intro t r ht hr hA
      obtain ⟨m, hm, rfl⟩ := rf_surj h' ht
      exact disjoint_left.1 (offA m hm fun k hk _ => l1 _ (by omega)) ⟨r, hr, rfl⟩ hA
    have hx0' := disjoint_left.1 dAR hx0
    have hy0' := disjoint_left.1 dBR hy0
    rcases l2 with l2 | ⟨u, w, l2⟩
    · obtain ⟨T, e, l, hP, hfl, hC⟩ := cycle_of_scc (sphereLike _) (net (mp J')) EF
        (isSCC_image v.cont v.inj hRQ l2) hEF hx0' hy0' (sep _ hx0 _ hy0)
      exact ⟨φ '' R, T, e, l, hP, hfl, hC, subset_rfl, inter_subset_left, fun _ => subset_rfl, sep⟩
    · exact (sep _ hx0 _ hy0 (MoT.Pf.S01_M4.SphereLike.arc_off (sphereLike _) (isArc_image v.cont v.inj hRQ l2) hx0' hy0')).elim
  · -- the curve is closed through the cap point
    have lt : ∀ m < 2*p, m1 ≤ m → m < m2 → a ≤ m ∧ m + 1 < a + n := by
      intro m hm h1 h2
      by_contra hcon
      obtain ⟨z, hz⟩ := bne m
      exact disjoint_left.1 (l1 m hm ⟨h1, h2⟩) hz (hy m hm (by omega) hz)
    have b1 := lt m1 (by omega) le_rfl m12
    have b2 := lt (m2-1) (by omega) (by omega) (by omega)
    have hends := MoT.Pf.S01_M4.ends_mem_of_isArc l3
    obtain ⟨k1, rfl⟩ : ∃ k, m1 = a + k := ⟨m1 - a, by omega⟩
    obtain ⟨k2, rfl⟩ : ∃ k, m2 = a + k := ⟨m2 - a, by omega⟩
    have e1 := corner_image c hH q h h' hends.1 (by omega) (hw k1 (by omega))
    have e2 := corner_image c hH q h h' hends.2 (by omega) (hw k2 (by omega))
    have harc := isArc_image v.cont v.inj hRQ l3
    rw [e1, e2] at harc
    have hne' : rc' h' (a'+k1) ≠ rc' h' (a'+k2) := by
      obtain ⟨γ, -, hi, h0, h1, -⟩ := harc
      rw [← h0, ← h1]; exact fun e => zero_ne_one (hi e)
    have hm1 : a' + k1 < 2*p' := by omega
    have hm2 : a' + k2 < 2*p' := by omega
    have hWK : (φ '' R ∪ (spoke h' (a'+k1) ∪ spoke h' (a'+k2))) ∩ K red J' ⊆ φ '' R := by
      have hends' := MoT.Pf.S01_M4.ends_mem_of_isArc harc
      rintro z ⟨h1 | h1 | h1, hK⟩
      · exact h1
      · rw [spoke_cell h' hm1 h1 hK]; exact hends'.1
      · rw [spoke_cell h' hm2 h1 hK]; exact hends'.2
    have hscc := closed_arc h' hm1 hm2 harc hne' hRK
    have sep : ∀ x ∈ As red J near far S φ N, ∀ y ∈ As red J near far (Ex Γ S) φ F,
        ¬ Off (φ '' R ∪ (spoke h' (a'+k1) ∪ spoke h' (a'+k2))) x y := by
      intro x hx y hy'
      refine fan_sep h' (fun t => ∃ m, a'+k1 ≤ m ∧ m < a'+k2 ∧ t = rf h' m) cov (As_B q v) dAR (As_closed q h hp v)
        (Bs_closed q h hp v) (isSCC_closed hscc) subset_union_left ?_ ?_
        (fun t i ht hi hl => spoke_change h' (by omega) hm2 subset_union_right ht hi hl) hx hy'
      · intro t r ht hr hA
        obtain ⟨m, hm, rfl⟩ := rf_surj h' ht
        by_contra hcon
        refine disjoint_left.1 (offA m hm ?_) ⟨r, hr, rfl⟩ hA
        rintro k hk rfl
        exact l2 _ (by omega) fun hl => hcon ⟨_, by omega, by omega, rfl⟩
      · rintro _ r ht hr hB ⟨m, h1, h2, rfl⟩
        obtain ⟨k, rfl⟩ : ∃ k, m = a' + k := ⟨m - a', by omega⟩
        exact disjoint_left.1 (place_B q v (hw k (by omega)) (bne _) (l1 _ (by omega) (by omega))) ⟨r, hr, rfl⟩ hB
    obtain ⟨E1, hE1⟩ := uf_spoke h' (a'+k1)
    obtain ⟨E2, hE2⟩ := uf_spoke h' (a'+k2)
    obtain ⟨T, e, l, hP, hfl, hC⟩ := cycle_of_scc (sphereLike _) (net (mp J')) (EF ∪ (E1 ∪ E2)) hscc
      (by rw [uf_union, uf_union, hEF, hE1, hE2]) (fun h1 => disjoint_left.1 dAR hx0 (hWK ⟨h1, hAK hx0⟩))
      (fun h1 => disjoint_left.1 dBR hy0 (hWK ⟨h1, hBK hy0⟩)) (sep _ hx0 _ hy0)
    exact ⟨_, T, e, l, hP, hfl, hC, subset_union_left, hWK, fun h1 => (l4 h1).elim, sep⟩

end Curve
end CriticalFK.P1494
