import CriticalFK.P1494Ring

/-! P1494: the part of a simple closed curve outside of the disk is one open arc. It ends in two sectors of the
rim, so the label of the ring flags changes at most at two corners. -/
noncomputable section
open Set Function Topology Filter MoT.Top.Moore
open scoped Classical Real
namespace CriticalFK.P1494
open ST1 S03 I01 P490 P1742 P1486

section Curve
variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem pre_conn {f : ℝ → X} (hf : Continuous f) {a b : ℝ} (hi : InjOn f (Icc a b)) {P : Set X} (hP : IsPreconnected P)
    (hs : P ⊆ f '' Icc a b) : IsPreconnected (f ⁻¹' P ∩ Icc a b) := by
  let g : Icc a b → X := fun s => f s
  have hg : IsClosedEmbedding g := (hf.comp continuous_subtype_val).isClosedEmbedding
    fun s t h => Subtype.ext (hi s.2 t.2 h)
  have h1 : g '' (g ⁻¹' P) = P := by
    rw [image_preimage_eq_inter_range, inter_eq_left]
    intro z hz; obtain ⟨s, hs, rfl⟩ := hs hz; exact ⟨⟨s, hs⟩, rfl⟩
  have h2 : IsPreconnected (g ⁻¹' P) := hg.isInducing.isPreconnected_image.1 (by rwa [h1])
  convert h2.image Subtype.val continuous_subtype_val.continuousOn using 1
  ext s; constructor
  · rintro ⟨h3, h4⟩; exact ⟨⟨s, h4⟩, h3, rfl⟩
  · rintro ⟨s, h3, rfl⟩; exact ⟨h3, s.2⟩

/-- A connected part of an arc which contains both ends is the arc. -/
theorem pre_full {f : ℝ → X} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) (hi : InjOn f (Icc a b)) {P : Set X}
    (hP : IsPreconnected P) (hs : P ⊆ f '' Icc a b) (ha : f a ∈ P) (hb : f b ∈ P) : f '' Icc a b ⊆ P := by
  rintro _ ⟨s, hs', rfl⟩
  exact ((pre_conn hf hi hP hs).ordConnected.out ⟨ha, le_rfl, hab⟩ ⟨hb, hab, le_rfl⟩ hs').1

/-- A simple closed curve, cut at a point off a connected part. -/
theorem arc_param {Γ R : Set X} (hΓ : IsSCC Γ) (hR : IsClosed R) (hRc : IsPreconnected R) (hRΓ : R ⊆ Γ)
    (hne : R.Nonempty) {c : X} (hc : c ∈ Γ) (hc' : c ∉ R) : ∃ (f : ℝ → X) (a b : ℝ), Continuous f ∧ 0 < a ∧ a ≤ b ∧ b < 1 ∧
      f '' Icc 0 1 = Γ ∧ f '' Icc a b = R ∧ InjOn f (Ico 0 1) ∧ f 0 = f 1 := by
  obtain ⟨e, he, hei, rfl⟩ := hΓ
  obtain ⟨z, rfl⟩ := hc
  have hπ := Real.pi_pos
  let f : ℝ → X := fun t => e (z * Circle.exp (2 * π * t))
  have hf : Continuous f := he.comp (continuous_const.mul (Circle.exp.continuous.comp (by fun_prop)))
  have hinj : InjOn f (Ico 0 1) := by
    intro s hs t ht hst
    have h1 := mul_left_cancel (hei hst)
    have h2 := MoT.Pf.S01_M4.angle_eq h1 (by nlinarith [hs.1, hs.2, ht.1, ht.2]) (by nlinarith [hs.1, hs.2, ht.1, ht.2])
    exact mul_left_cancel₀ (by positivity) h2
  have h01 : f 0 = f 1 := by simp [f]
  have hf0 : f 0 = e z := by simp [f]
  have hran : f '' Icc 0 1 = range e := by
    refine Subset.antisymm (by rintro _ ⟨s, -, rfl⟩; exact mem_range_self _) ?_
    rintro _ ⟨w, rfl⟩
    let x := Complex.arg (z⁻¹ * w : Circle) / (2 * π)
    refine ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, ?_⟩
    have h1 : Circle.exp (2 * π * Int.fract x) = Circle.exp (2 * π * x) := by
      rw [Circle.exp_eq_exp]; exact ⟨-⌊x⌋, by rw [Int.fract]; push_cast; ring⟩
    have h2 : 2 * π * x = Complex.arg (z⁻¹ * w : Circle) := by simp only [x]; field_simp
    simp only [f]
    rw [h1, h2, Circle.exp_arg, mul_inv_cancel_left]
  have hcomp : IsCompact (f ⁻¹' R ∩ Icc 0 1) := isCompact_Icc.inter_left (hR.preimage hf)
  have hne' : (f ⁻¹' R ∩ Icc 0 1).Nonempty := by
    obtain ⟨r, hr⟩ := hne
    obtain ⟨s, hs, rfl⟩ := hran ▸ hRΓ hr
    exact ⟨s, hr, hs⟩
  obtain ⟨a, ⟨ha, ha'⟩, ha2⟩ := hcomp.exists_isLeast hne'
  obtain ⟨b, ⟨hb, hb'⟩, hb2⟩ := hcomp.exists_isGreatest hne'
  have h0a : 0 < a := lt_of_le_of_ne ha'.1 (by rintro rfl; exact hc' (hf0 ▸ ha))
  have hb1 : b < 1 := lt_of_le_of_ne hb'.2 (by rintro rfl; exact hc' (hf0 ▸ h01 ▸ hb))
  have hab : a ≤ b := ha2 ⟨hb, hb'⟩
  refine ⟨f, a, b, hf, h0a, hab, hb1, hran, Subset.antisymm ?_ ?_, hinj, h01⟩
  · refine pre_full hf hab (hinj.mono fun s (hs : s ∈ Icc a b) => (⟨h0a.le.trans hs.1, hs.2.trans_lt hb1⟩ : s ∈ Ico (0:ℝ) 1)) hRc ?_ ha hb
    intro r hr
    obtain ⟨s, hs, rfl⟩ := hran ▸ hRΓ hr
    exact ⟨s, ⟨ha2 ⟨hr, hs⟩, hb2 ⟨hr, hs⟩⟩, rfl⟩
  · intro r hr
    obtain ⟨s, hs, rfl⟩ := hran ▸ hRΓ hr
    exact ⟨s, ⟨ha2 ⟨hr, hs⟩, hb2 ⟨hr, hs⟩⟩, rfl⟩

end Curve

section Ends
variable {n : ℕ+} (M : Decorated n)

/-- The beginning of an arc which consists of half edges is an end of a half edge. -/
theorem end_corner {f : ℝ → FlagSphere M.1.val} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) (hi : InjOn f (Icc a b))
    {d : Dart n} (hd : half M d ⊆ f '' Icc a b) (ha : f a ∈ half M d) : f a = V M d ∨ f a = mid M d := by
  obtain ⟨q, hq, he⟩ := ha
  have hq : barycentric q 2 = 0 := hq
  by_contra hn
  push Not at hn
  have h1 : barycentric q 1 ≠ 0 := fun h => hn.1 (by rw [← he, eq_c0 h hq]; rfl)
  have h0 : barycentric q 0 ≠ 0 := fun h => hn.2 (by
    rw [← he, eq_c1 (by have := bary_sum q; have := b1 q; rw [← this]; linarith) hq]; rfl)
  have hhalf : IsPreconnected (half M d) := segment_conn M (d, false) 2
  have hA := pre_conn hf hi hhalf hd
  have hA' : IsPreconnected ((f ⁻¹' half M d ∩ Icc a b) ∩ Ioi a) :=
    (hA.ordConnected.inter ordConnected_Ioi).isPreconnected
  have h2 := hA'.image f hf.continuousOn
  have h3 : f '' ((f ⁻¹' half M d ∩ Icc a b) ∩ Ioi a) = pt M (d, false) '' {q' | barycentric q' 2 = 0 ∧ q' ≠ q} := by
    ext z; constructor
    · rintro ⟨s, ⟨⟨⟨q', h4, h5⟩, h6⟩, h7⟩, rfl⟩
      refine ⟨q', ⟨h4, ?_⟩, h5⟩
      rintro rfl
      exact (ne_of_gt h7) (hi h6 ⟨le_rfl, hab⟩ (h5.symm.trans he))
    · rintro ⟨q', ⟨h4, h5⟩, rfl⟩
      obtain ⟨s, hs, h6⟩ := hd ⟨q', h4, rfl⟩
      refine ⟨s, ⟨⟨by rw [mem_preimage, h6]; exact ⟨q', h4, rfl⟩, hs⟩, lt_of_le_of_ne hs.1 ?_⟩, h6⟩
      rintro rfl
      exact h5 (pt_inj M _ (h6.symm.trans he.symm))
  rw [h3] at h2
  have := triangle_compact
  have hemb : IsClosedEmbedding (pt M (d, false)) := (P84.inclusion_continuous M.1.val _).isClosedEmbedding (pt_inj M _)
  have h4 := (hemb.isInducing.isPreconnected_image.1 h2).image (fun q' => barycentric q' 1) (bary_cont 1).continuousOn
  have hs := bary_sum q
  have n0 := bary_nonneg q 0
  have n1 := bary_nonneg q 1
  obtain ⟨q', ⟨h5, h6⟩, h7⟩ := h4.ordConnected.out ⟨triangleCorner 0, ⟨by simp [bary_c], fun e => h1 (by rw [← e]; simp [bary_c])⟩, rfl⟩
    ⟨triangleCorner 1, ⟨by simp [bary_c], fun e => h0 (by rw [← e]; simp [bary_c])⟩, rfl⟩
    (show barycentric q 1 ∈ Icc _ _ by simp only [bary_c]; constructor <;> simp <;> linarith)
  exact h6 (Subtype.ext (Prod.ext h7 (h5.trans hq.symm)))

end Ends

section Label
variable {p : ℕ} {D : S03.Disk p} {red : Bool} {J : JoinedDisk p D} (h : Coloured.ExactAt red J)
include h

/-- A curve which leaves the disk at a corner starts in one sector. -/
theorem end_sector {g : ℝ → FlagSphere (mp J).1.val} (hg : Continuous g) {δ : ℝ} (hδ : 0 < δ)
    (hout : ∀ s ∈ Ioo 0 δ, g s ∉ K red J) (hK : g 0 ∈ K red J) {t k} (hc : g 0 = pt (mp J) t (triangleCorner k)) :
    ∃ k0 t0, k0 ≠ ap red ∧ pt (mp J) t0 (triangleCorner k0) = g 0 ∧ ∃ ε > 0, ∀ s ∈ Ioo 0 ε, g s ∈ Sect red J k0 t0 := by
  let Far : Set (FlagSphere (mp J).1.val) := ⋃ t, pt (mp J) t '' {q | ∀ k, pt (mp J) t (triangleCorner k) = g 0 → barycentric q k ≤ 1/2}
  have hF : IsClosed Far := isClosed_iUnion_of_finite fun t => image_closed (mp J) t (by
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_le (bary_cont k) continuous_const)
  have h0 : g 0 ∉ Far := by
    intro hm
    obtain ⟨u, q, hq, he⟩ := mem_iUnion.1 hm
    obtain rfl := share_bary (mp J) (he.trans hc)
    have := hq k he
    rw [bary_c, ite_eq_left rfl] at this; norm_num at this
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hF.isOpen_compl.preimage hg) 0 h0
  have key : ∀ s ∈ Ioo 0 (min ε δ), ∃ k t, k ≠ ap red ∧ pt (mp J) t (triangleCorner k) = g 0 ∧ g s ∈ Sect red J k t := by
    intro s hs
    have h1 : g s ∉ Far := hb (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2.trans_le (min_le_left _ _))
    have h2 := hout s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
    revert h1 h2
    generalize g s = z
    induction z using Quotient.inductionOn with | _ z =>
    obtain ⟨u, q⟩ := z
    change pt (mp J) u q ∉ Far → pt (mp J) u q ∉ K red J → _
    intro h1 h2
    have hr : RingFlag J u := by by_contra hr; exact h2 (flag_cell h hr q)
    have hq : barycentric q (ap red) ≠ 0 := fun hq => h2 (base_cell h hr hq)
    have h3 : ¬ ∀ k, pt (mp J) u (triangleCorner k) = g 0 → barycentric q k ≤ 1/2 :=
      fun h3 => h1 (mem_iUnion.2 ⟨u, q, h3, rfl⟩)
    push Not at h3
    obtain ⟨k', h4, h5⟩ := h3
    have hk : k' ≠ ap red := by
      rintro rfl
      exact not_cell h hr (by rw [bary_c, ite_eq_left rfl]; exact one_ne_zero) (h4 ▸ hK)
    exact ⟨k', u, hk, h4, (sect_iff hk u q).2 ⟨.inl rfl, h5, hq⟩⟩
  have hm : 0 < min ε δ := lt_min hε hδ
  obtain ⟨k0, t0, h1, h2, h3⟩ := key (min ε δ / 2) ⟨by positivity, by linarith⟩
  refine ⟨k0, t0, h1, h2, _, hm, ?_⟩
  let U : Set (FlagSphere (mp J).1.val) := ⋃ (x : {x : Fin 3 × Flag (ST4.size J.index) // x.1 ≠ ap red ∧
    Sect red J x.1 x.2 ≠ Sect red J k0 t0}), Sect red J x.1.1 x.1.2
  have hU : IsOpen U := isOpen_iUnion fun x => sect_open _ _
  have hd : Disjoint (Sect red J k0 t0) U := by
    rw [disjoint_left]; intro z hz hz'
    obtain ⟨⟨x, hx, hx'⟩, hz'⟩ := mem_iUnion.1 hz'
    exact hx' (sect_or h1 hx hz hz').2.2.symm
  have hp : IsPreconnected (g '' Ioo 0 (min ε δ)) := isPreconnected_Ioo.image g hg.continuousOn
  intro s hs
  refine hp.subset_left_of_subset_union (sect_open _ _) hU hd ?_ ⟨_, mem_image_of_mem g (show min ε δ / 2 ∈ Ioo 0 (min ε δ) from ⟨by positivity, by linarith⟩), h3⟩
    (mem_image_of_mem g hs)
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨k, t, h4, h5, h6⟩ := key s hs
  by_cases he : Sect red J k t = Sect red J k0 t0
  · exact .inl (he ▸ h6)
  · exact .inr (mem_iUnion.2 ⟨⟨(k, t), h4, he⟩, h6⟩)

omit h in
theorem good_closed {Γ E : Set (FlagSphere (mp J).1.val)} (hE : IsClosed E) {t q} (hq : pt (mp J) t q ∉ E)
    (hΓ : ∀ᶠ q' in 𝓝 q, barycentric q' (ap red) ≠ 0 → pt (mp J) t q' ∈ Γ → pt (mp J) t q' ∈ E) : Good red J Γ t q := by
  have : pt (mp J) t ⁻¹' Eᶜ ∈ 𝓝 q := (hE.isOpen_compl.preimage (P84.inclusion_continuous (mp J).1.val t)).mem_nhds hq
  filter_upwards [this, hΓ] with q' h1 h2 h3 h4 using h1 (h2 h3 h4)

/-- The pattern of the labels when they change at two corners only. -/
theorem pattern {L : ℕ → Prop} {σ τ : Set (FlagSphere (mp J).1.val)} (h0 : ¬ L 0) (h1 : ¬ L (2*p-1))
    (hc : ∀ m, m+1 < 2*p → ¬ (L m ↔ L (m+1)) → Sm h (m+1) = σ ∨ Sm h (m+1) = τ) :
    (∀ m < 2*p, ¬ L m) ∨ ∃ m1 m2, 1 ≤ m1 ∧ m1 < m2 ∧ m2 < 2*p ∧ (∀ m < 2*p, L m ↔ m1 ≤ m ∧ m < m2) ∧
      (Sm h m1 = σ ∧ Sm h m2 = τ ∨ Sm h m1 = τ ∧ Sm h m2 = σ) := by
  by_cases hall : ∀ m < 2*p, ¬ L m
  · exact .inl hall
  right
  push Not at hall
  let m1 := Nat.find hall
  obtain ⟨a1, a2⟩ := Nat.find_spec hall
  have a3 : ∀ m < m1, ¬ L m := fun m hm hl => Nat.find_min hall hm ⟨hm.trans a1, hl⟩
  have a4 : m1 ≠ 0 := fun e => h0 (e ▸ a2)
  have hall2 : ∃ m, m1 < m ∧ m < 2*p ∧ ¬ L m := by
    refine ⟨2*p-1, lt_of_le_of_ne (by omega) fun e => h1 (e ▸ a2), by omega, h1⟩
  let m2 := Nat.find hall2
  obtain ⟨b1, b2, b3⟩ := Nat.find_spec hall2
  have b4 : ∀ m, m1 < m → m < m2 → L m := fun m hm hm' => by
    by_contra hl; exact Nat.find_min hall2 hm' ⟨hm, hm'.trans b2, hl⟩
  have b1 : m1 < m2 := b1
  have b2 : m2 < 2*p := b2
  have b3 : ¬ L m2 := b3
  have a2 : L m1 := a2
  have c1 : Sm h m1 = σ ∨ Sm h m1 = τ := by
    have := hc (m1-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact this fun e => a3 (m1-1) (by omega) (e.2 a2)
  have c2 : Sm h m2 = σ ∨ Sm h m2 = τ := by
    have := hc (m2-1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    refine this fun e => b3 (e.1 ?_)
    rcases Nat.lt_or_ge m1 (m2-1) with h3 | h3
    · exact b4 _ h3 (by omega)
    · rw [show m2-1 = m1 by omega]; exact a2
  have hne : ∀ m m', 1 ≤ m' → m < 2*p → m' < 2*p → Sm h m = Sm h m' → m = m' := fun m m' x y z => Sm_inj h y z x
  have c3 : (Sm h m1 = σ ∧ Sm h m2 = τ ∨ Sm h m1 = τ ∧ Sm h m2 = σ) := by
    rcases c1 with c1 | c1 <;> rcases c2 with c2 | c2
    · exact absurd (hne m1 m2 (by omega) (by omega) b2 (c1.trans c2.symm)) (by omega)
    · exact .inl ⟨c1, c2⟩
    · exact .inr ⟨c1, c2⟩
    · exact absurd (hne m1 m2 (by omega) (by omega) b2 (c1.trans c2.symm)) (by omega)
  refine ⟨m1, m2, by omega, b1, b2, ?_, c3⟩
  have late : ∀ k, m2 + k < 2*p → ¬ L (m2 + k) := by
    intro k
    induction k with
    | zero => intro _; exact b3
    | succ k ih =>
      intro hk hl
      have h3 := hc (m2+k) (by omega) fun e => ih (by omega) (e.2 hl)
      have h4 : m2 + k + 1 = m1 ∨ m2 + k + 1 = m2 := by
        rcases h3 with h3 | h3 <;> rcases c3 with ⟨c4, c5⟩ | ⟨c4, c5⟩
        · exact .inl (hne _ _ (by omega) (by omega) (by omega) (h3.trans c4.symm))
        · exact .inr (hne _ _ (by omega) (by omega) (by omega) (h3.trans c5.symm))
        · exact .inr (hne _ _ (by omega) (by omega) (by omega) (h3.trans c5.symm))
        · exact .inl (hne _ _ (by omega) (by omega) (by omega) (h3.trans c4.symm))
      omega
  intro m hm
  constructor
  · intro hl
    refine ⟨by by_contra hn; exact a3 m (by omega) hl, ?_⟩
    by_contra hn
    exact late (m-m2) (by omega) (by rwa [Nat.add_sub_cancel' (by omega)])
  · rintro ⟨h3, h4⟩
    rcases h3.eq_or_lt with h5 | h5
    · rw [← h5]; exact a2
    · exact b4 m h5 h4

omit h in
/-- The rim corner of a sector. -/
theorem sect_corner {k k0 : Fin 3} {t t0 : Flag (ST4.size J.index)} (hk : k ≠ ap red) (hk0 : k0 ≠ ap red)
    (he : Sect red J k t = Sect red J k0 t0) : pt (mp J) t (triangleCorner k) = pt (mp J) t0 (triangleCorner k0) := by
  obtain ⟨z, hz⟩ := sect_ne hk t
  obtain ⟨rfl, h2, -⟩ := sect_or hk hk0 hz (Set.ext_iff.1 he z |>.1 hz)
  rcases h2 with rfl | rfl
  · rfl
  · exact corner_eq (mp J) t0 (th_ne red hk).symm

/-- **The labels of the ring** for a curve whose part outside of the disk is one open arc from `f b` to `f a`. -/
theorem labels {Γ R S S' : Set (FlagSphere (mp J).1.val)} (hS : IsOpen S) (hS' : IsOpen S') (hd : Disjoint S S')
    (hc : Γᶜ ⊆ S ∪ S') (hRK : R ⊆ K red J) (hout : ∀ z ∈ Γ, z ∉ R → z ∉ K red J) {f : ℝ → FlagSphere (mp J).1.val} {a b : ℝ}
    (hf : Continuous f) (h0a : 0 < a) (hab : a < b) (hb1 : b < 1) (hΓ : f '' Icc 0 1 = Γ) (hR : f '' Icc a b = R)
    (hi : InjOn f (Ico 0 1)) (h01 : f 0 = f 1) (hca : ∃ t k, f a = pt (mp J) t (triangleCorner k))
    (hcb : ∃ t k, f b = pt (mp J) t (triangleCorner k)) (hl0 : ¬ Lab red J S (rf h 0)) (hl1 : ¬ Lab red J S (rf h (2*p-1))) :
    (∀ m < 2*p, ∀ q, barycentric q (ap red) = 0 → pt (mp J) (rf h m) q ∈ S → Lab red J S (rf h m)) ∧
    (∀ m < 2*p, ∀ q, barycentric q (ap red) = 0 → pt (mp J) (rf h m) q ∈ S' → ¬ Lab red J S (rf h m)) ∧
    ((∀ m < 2*p, ¬ Lab red J S (rf h m)) ∨ ∃ m1 m2, 1 ≤ m1 ∧ m1 < m2 ∧ m2 < 2*p ∧
      (∀ m < 2*p, Lab red J S (rf h m) ↔ m1 ≤ m ∧ m < m2) ∧
      (rc' h m1 = f a ∧ rc' h m2 = f b ∨ rc' h m1 = f b ∧ rc' h m2 = f a)) := by
  have outa : ∀ s ∈ Ico 0 a, f s ∉ K red J := by
    intro s hs
    refine hout _ (hΓ ▸ ⟨s, ⟨hs.1, by linarith [hs.2]⟩, rfl⟩) ?_
    rw [← hR]; rintro ⟨s', hs', he⟩
    have := hi ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ ⟨hs.1, by linarith [hs.2]⟩ he
    linarith [hs.2, hs'.1]
  have outb : ∀ s ∈ Ioc b 1, f s ∉ K red J := by
    intro s hs
    rcases hs.2.eq_or_lt with rfl | h1
    · rw [← h01]; exact outa 0 ⟨le_rfl, h0a⟩
    refine hout _ (hΓ ▸ ⟨s, ⟨by linarith [hs.1], hs.2⟩, rfl⟩) ?_
    rw [← hR]; rintro ⟨s', hs', he⟩
    have := hi ⟨by linarith [hs'.1], by linarith [hs'.2]⟩ ⟨by linarith [hs.1], h1⟩ he
    linarith [hs.1, hs'.2]
  have hKa : f a ∈ K red J := hRK (hR ▸ ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩)
  have hKb : f b ∈ K red J := hRK (hR ▸ ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩)
  have hneab : f a ≠ f b := fun e => hab.ne (hi ⟨h0a.le, by linarith⟩ ⟨by linarith, hb1⟩ e)
  obtain ⟨ta, ka, hca⟩ := hca
  obtain ⟨tb, kb, hcb⟩ := hcb
  obtain ⟨k0, t0, a1, a2, εa, a3, a4⟩ := end_sector h (g := fun s => f (a - s)) (by fun_prop) h0a
    (fun s hs => outa _ ⟨by linarith [hs.2], by linarith [hs.1]⟩) (by simpa using hKa) (by simpa using hca)
  obtain ⟨k1, t1, b1, b2, εb, b3, b4⟩ := end_sector h (g := fun s => f (b + s)) (by fun_prop) (sub_pos.2 hb1)
    (fun s hs => outb _ ⟨by linarith [hs.1], by linarith [hs.2]⟩) (by simpa using hKb) (by simpa using hcb)
  simp only [sub_zero, add_zero] at a2 b2
  have cl : ∀ x y, IsClosed (f '' Icc x y) := fun x y => (isCompact_Icc.image hf).isClosed
  -- points of the curve just outside of the rim
  have hsplit : ∀ {t q}, RingFlag J t → barycentric q (ap red) ≠ 0 → pt (mp J) t q ∈ Γ →
      (∃ s ∈ Ico 0 a, f s = pt (mp J) t q) ∨ ∃ s ∈ Ioc b 1, f s = pt (mp J) t q := by
    intro t q ht hq hz
    obtain ⟨s, hs, he⟩ := hΓ ▸ hz
    rcases lt_or_ge s a with h1 | h1
    · exact .inl ⟨s, ⟨hs.1, h1⟩, he⟩
    rcases lt_or_ge b s with h2 | h2
    · exact .inr ⟨s, ⟨h2, hs.2⟩, he⟩
    · exact (not_cell h ht hq (he ▸ hRK (hR ▸ ⟨s, ⟨h1, h2⟩, rfl⟩))).elim
  have na : ∀ {t q}, RingFlag J t → barycentric q (ap red) = 0 → pt (mp J) t q ≠ f a → pt (mp J) t q ∉ f '' Icc 0 a := by
    rintro t q ht hq hne ⟨s, hs, he⟩
    rcases hs.2.eq_or_lt with rfl | h1
    · exact hne he.symm
    · exact outa s ⟨hs.1, h1⟩ (he ▸ base_cell h ht hq)
  have nb : ∀ {t q}, RingFlag J t → barycentric q (ap red) = 0 → pt (mp J) t q ≠ f b → pt (mp J) t q ∉ f '' Icc b 1 := by
    rintro t q ht hq hne ⟨s, hs, he⟩
    rcases hs.1.eq_or_lt with rfl | h1
    · exact hne he.symm
    · exact outb s ⟨h1, hs.2⟩ (he ▸ base_cell h ht hq)
  have good_i : ∀ {t}, RingFlag J t → ∀ q ∈ inr red, Good red J Γ t q := by
    intro t ht q hq
    have hnc : ∀ u k, pt (mp J) t q ≠ pt (mp J) u (triangleCorner k) := by
      intro u k he
      obtain rfl := share_bary (mp J) he
      have h1 := hq.2 1 (ap_one red)
      have h2 := hq.2 (ot red) (ot_ap red)
      rw [bary_c] at h1 h2
      split_ifs at h1 h2 with x y
      · exact ot_one red (y.symm.trans x)
      · exact lt_irrefl _ h2
      · exact lt_irrefl _ h1
      · exact lt_irrefl _ h1
    refine good_closed ((cl 0 a).union (cl b 1)) (fun hz => hz.elim (na ht hq.1 (hca ▸ hnc _ _)) (nb ht hq.1 (hcb ▸ hnc _ _))) ?_
    refine Eventually.of_forall fun q' h1 h2 => ?_
    rcases hsplit ht h1 h2 with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
    · exact .inl ⟨s, ⟨hs.1, hs.2.le⟩, he⟩
    · exact .inr ⟨s, ⟨hs.1.le, hs.2⟩, he⟩
  have good_c : ∀ {t k}, RingFlag J t → k ≠ ap red → Sect red J k t ≠ Sect red J k0 t0 → Sect red J k t ≠ Sect red J k1 t1 →
      Good red J Γ t (triangleCorner k) := by
    intro t k ht hk hs0 hs1
    have hq : barycentric (triangleCorner k) (ap red) = 0 := by rw [bary_c, ite_eq_right hk]
    refine good_closed (E := f '' Icc 0 (a - εa) ∪ f '' Icc (b + εb) 1) ((cl _ _).union (cl _ _)) ?_ ?_
    · rintro (⟨s, hs, he⟩ | ⟨s, hs, he⟩)
      · exact outa s ⟨hs.1, by linarith [hs.2]⟩ (he ▸ base_cell h ht hq)
      · exact outb s ⟨by linarith [hs.1], hs.2⟩ (he ▸ base_cell h ht hq)
    · filter_upwards [sect_near hk t] with q' hn h1 h2
      have hn := hn h1
      rcases hsplit ht h1 h2 with ⟨s, hs, he⟩ | ⟨s, hs, he⟩
      · by_cases h3 : s ≤ a - εa
        · exact .inl ⟨s, ⟨hs.1, h3⟩, he⟩
        · have := a4 (a - s) ⟨by linarith [hs.2], by linarith⟩
          simp only [sub_sub_cancel, he] at this
          exact (hs0 (sect_or hk a1 hn this).2.2).elim
      · by_cases h3 : b + εb ≤ s
        · exact .inr ⟨s, ⟨h3, hs.2⟩, he⟩
        · have := b4 (s - b) ⟨by linarith [hs.1], by linarith⟩
          simp only [add_sub_cancel, he] at this
          exact (hs1 (sect_or hk b1 hn this).2.2).elim
  refine ⟨fun m hm q hq hz => lab_of_mem hS hS' hd hc (good_i (rf_ring h hm)) hq hz, fun m hm q hq hz hl => ?_, ?_⟩
  · exact Lq_not hd hl (lab_of_mem hS' hS hd.symm (by rwa [union_comm]) (good_i (rf_ring h hm)) hq hz)
  · have hpat := pattern h (L := fun m => Lab red J S (rf h m)) (σ := Sect red J k0 t0) (τ := Sect red J k1 t1) hl0 hl1 ?_
    · refine hpat.imp id ?_
      rintro ⟨m1, m2, c1, c2, c3, c4, c5⟩
      refine ⟨m1, m2, c1, c2, c3, c4, c5.imp ?_ ?_⟩
      · rintro ⟨c6, c7⟩
        exact ⟨(sect_corner (crn_ap m1) a1 c6).trans a2, (sect_corner (crn_ap m2) b1 c7).trans b2⟩
      · rintro ⟨c6, c7⟩
        exact ⟨(sect_corner (crn_ap m1) b1 c6).trans b2, (sect_corner (crn_ap m2) a1 c7).trans a2⟩
    · intro m hm hch
      by_contra hn
      push Not at hn
      have hk := crn_ap (red := red) (m+1)
      have hrs := rf_succ h hm
      have hsame : Sect red J (crn red (m+1)) (rf h m) = Sm h (m+1) := by
        refine sect_same hk (.inr ?_)
        rw [hrs, P70.across_involutive]
      have r0 := rf_ring h (m := m) (by omega)
      have r1 := rf_ring h hm
      have g0 := good_c r0 hk (hsame ▸ hn.1) (hsame ▸ hn.2)
      have g1 := good_c r1 hk hn.1 hn.2
      apply hch
      constructor
      · intro hl
        rw [hrs]
        exact lab_across hS hS' hd hc _ hk (good_i r0) (hrs ▸ good_i r1) g0 (hrs ▸ g1) hl
      · intro hl
        have h2 : rf h m = across (mp J).1.val (th red (crn red (m+1))) (rf h (m+1)) := by rw [hrs, P70.across_involutive]
        rw [h2]
        exact lab_across hS hS' hd hc _ hk (good_i r1) (h2 ▸ good_i r0) g1 (h2 ▸ g0) hl

end Label
end CriticalFK.P1494
