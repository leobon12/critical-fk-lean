import CriticalFK.P557Kernels

/-! P1601: finite combinatorics of a selected set of rings: a union over few separated chains of rings. -/
noncomputable section
open Set
open scoped Classical BigOperators
namespace CriticalFK.P1601
open S15 P557

theorem ringAt_injective : Function.Injective ringAt := by
  rintro ⟨l, a, b, i⟩ ⟨l', a', b', i'⟩ h
  have h1 := congrArg Shell.level h
  have h2 := congrArg Shell.label h
  have h3 := congrArg Shell.center h
  simp only [ringAt, gridShell] at h1 h2 h3
  subst h1 h2
  have hr : ((ringGeometry.gridMesh : ℂ) * (((ringGeometry.base : ℝ) ^ (-(l : ℤ)) : ℝ) : ℂ)) ≠ 0 := by
    simp [ringGeometry]
  have h4 := mul_left_cancel₀ hr h3
  have h5 := congrArg Complex.re h4
  have h6 := congrArg Complex.im h4
  simp at h5 h6
  subst h5 h6; rfl

/-- What is used of the selection. -/
structure IsSel (K : Set ℂ) (M m N : ℕ) (β a : ℝ) (S : Finset GridCode) : Prop where
  lab : ∀ c ∈ S, (ringAt c).label ∈ Finset.Icc (N : ℤ) (2 * N) ∧ 0 < (ringAt c).radius ∧ (ringAt c).radius ≤ Real.exp (-a * N)
  ovl : OverlapAtMost ringGeometry M (S.image ringAt)
  rng : ∀ (l : ℕ) (x : ℂ), (S.filter fun c => c.1 = l ∧ inAncestry ringGeometry x (ringAt c)).card ≤ m
  sep : ∀ c ∈ S, ∀ d ∈ S, c.1 < d.1 → 32 * (ringAt d).radius ≤ (ringAt c).radius
  cov : ∀ x ∈ K, β * N ≤ ((S.filter fun c => inAncestry ringGeometry x (ringAt c) ∧ x ∈ shellHole ringGeometry (ringAt c)).card : ℝ)
  few : S.card ≤ 2 ^ (24 * N)

/-- Chains: separated sets of rings around one centre. -/
def fam (S : Finset GridCode) (ζ : ℕ) : Finset (Finset GridCode) :=
  S.powerset.filter fun s => Separated s ∧ ζ ≤ s.card ∧
    ∃ c ∈ S, ∀ d ∈ s, (ringAt c).center ∈ enlargedDisk ringGeometry (ringAt d)

variable {K : Set ℂ} {M m N : ℕ} {β a : ℝ} {S : Finset GridCode}

theorem IsSel.fam_card (h : IsSel K M m N β a S) (ζ : ℕ) : (fam S ζ).card ≤ 2 ^ (24 * N + (N + 1) * M) := by
  let T : GridCode → Finset GridCode := fun c => S.filter fun d => (ringAt c).center ∈ enlargedDisk ringGeometry (ringAt d)
  have h1 : ∀ c, (T c).card ≤ (N + 1) * M := fun c => by
    have h2 : ((T c).image ringAt).card = (T c).card := Finset.card_image_of_injective _ ringAt_injective
    rw [← h2]
    have h3 : (T c).image ringAt ⊆ (Finset.Icc (N : ℤ) (2 * N)).biUnion fun i =>
        (S.image ringAt).filter fun s => s.label = i ∧ (ringAt c).center ∈ enlargedDisk ringGeometry s := fun s hs => by
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨hd1, hd2⟩ := Finset.mem_filter.1 hd
      exact Finset.mem_biUnion.2 ⟨_, (h.lab d hd1).1, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hd1, rfl, hd2⟩⟩
    refine (Finset.card_le_card h3).trans (Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ M fun i _ => h.ovl i _).trans ?_))
    rw [Int.card_Icc, show (2 * (N : ℤ) + 1 - N).toNat = N + 1 by omega, smul_eq_mul]
  have h4 : fam S ζ ⊆ S.biUnion fun c => (T c).powerset := fun s hs => by
    obtain ⟨h5, -, -, c, hc, h6⟩ := Finset.mem_filter.1 hs
    exact Finset.mem_biUnion.2 ⟨c, hc, Finset.mem_powerset.2 fun d hd => Finset.mem_filter.2 ⟨Finset.mem_powerset.1 h5 hd, h6 d hd⟩⟩
  refine (Finset.card_le_card h4).trans (Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ (2 ^ ((N + 1) * M)) fun c _ => ?_).trans ?_))
  · rw [Finset.card_powerset]; exact Nat.pow_le_pow_right (by norm_num) (h1 c)
  · rw [smul_eq_mul, pow_add]; exact Nat.mul_le_mul_right _ h.few

theorem anc_dist {x : ℂ} {s : Shell} (h : inAncestry ringGeometry x s) : dist x s.center ≤ s.radius / 100 := by
  obtain ⟨h1, h2⟩ := h
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e : ringGeometry.gridMesh = 1 / 100 := rfl
  rw [e] at h1 h2
  linarith

theorem bands_disjoint {x : ℂ} {s t : Shell} (hs : inAncestry ringGeometry x s) (ht : inAncestry ringGeometry x t)
    (h0 : 0 < t.radius) (h : 32 * t.radius ≤ s.radius) : Disjoint (shellBand ringGeometry s) (shellBand ringGeometry t) := by
  rw [Set.disjoint_left]
  rintro z ⟨h1, -⟩ ⟨-, h2⟩
  have h3 := anc_dist hs; have h4 := anc_dist ht
  have e1 : ringGeometry.inner = 1 / 2 := rfl
  have e2 : ringGeometry.outer = 3 := rfl
  rw [e1] at h1; rw [e2] at h2
  have h5 := dist_triangle4 z t.center x s.center
  rw [dist_comm x t.center] at h4
  linarith

/-- **If no chain is bad as a whole, half of the cover is good.** -/
theorem IsSel.cover (h : IsSel K M m N β a S) (hm : 0 < m) (Bd : GridCode → Prop)
    (hB : ∀ s ∈ fam S ⌈β * N / (2 * m)⌉₊, ¬ ∀ c ∈ s, Bd c) {x : ℂ} (hx : x ∈ K) :
    β / 2 * N ≤ ((S.filter fun c => ¬ Bd c ∧ x ∈ shellHole ringGeometry (ringAt c)).card : ℝ) := by
  by_contra hlt
  let A := S.filter fun c => inAncestry ringGeometry x (ringAt c) ∧ x ∈ shellHole ringGeometry (ringAt c)
  let T := A.filter Bd
  have hT : ∀ c ∈ T, c ∈ S ∧ inAncestry ringGeometry x (ringAt c) ∧ Bd c := fun c hc => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hc
    obtain ⟨h3, h4, -⟩ := Finset.mem_filter.1 h1
    exact ⟨h3, h4, h2⟩
  have h1 : (A.card : ℝ) ≤ T.card + (S.filter fun c => ¬ Bd c ∧ x ∈ shellHole ringGeometry (ringAt c)).card := by
    have h2 : A ⊆ T ∪ S.filter fun c => ¬ Bd c ∧ x ∈ shellHole ringGeometry (ringAt c) := fun c hc => by
      obtain ⟨h3, h4, h5⟩ := Finset.mem_filter.1 hc
      by_cases hb : Bd c
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hc, hb⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨h3, hb, h5⟩)
    exact_mod_cast (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
  have h2 : β * N ≤ A.card := h.cov x hx
  have h3 : β * N / 2 < T.card := by linarith [not_le.1 hlt]
  -- one ring for each level
  let f : ℕ → GridCode := fun l => if hl : ∃ c ∈ T, c.1 = l then hl.choose else 0
  have hf : ∀ l ∈ T.image Prod.fst, f l ∈ T ∧ (f l).1 = l := fun l hl => by
    have hl' : ∃ c ∈ T, c.1 = l := by simpa using hl
    simp only [f, dite_eq_left hl']; exact hl'.choose_spec
  let s := (T.image Prod.fst).image f
  have hsT : ∀ c ∈ s, c ∈ T ∧ f c.1 = c := fun c hc => by
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨(hf l hl).1, by rw [(hf l hl).2]⟩
  have hcard : s.card = (T.image Prod.fst).card := Finset.card_image_of_injOn fun l hl l' hl' he => by
    rw [← (hf l hl).2, ← (hf l' hl').2]; exact congrArg Prod.fst he
  have h4 : T.card ≤ m * s.card := by
    rw [hcard]
    refine Finset.card_le_mul_card_image T m fun l _ => (Finset.card_le_card fun c hc => ?_).trans (h.rng l x)
    obtain ⟨h5, h6⟩ := Finset.mem_filter.1 hc
    exact Finset.mem_filter.2 ⟨(hT c h5).1, h6, (hT c h5).2.1⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have h5 : β * N / (2 * m) < s.card := by
    have h6 : (T.card : ℝ) ≤ m * s.card := by exact_mod_cast h4
    rw [div_lt_iff₀ (by positivity)]; linarith
  have h7 : 0 < s.card := by
    by_contra h8
    have h9 : s.card = 0 := by omega
    have h10 : (T.card : ℝ) ≤ 0 := by rw [h9] at h4; exact_mod_cast h4
    have h11 : β * N < 0 := by linarith
    have h12 := (Nat.cast_nonneg (α := ℝ) (S.filter fun c => ¬ Bd c ∧ x ∈ shellHole ringGeometry (ringAt c)).card)
    exact hlt (by linarith)
  have hne : s.Nonempty := Finset.card_pos.1 h7
  obtain ⟨c0, hc0, hmin⟩ := Finset.exists_min_image s (fun c => (ringAt c).radius) hne
  refine hB s (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun c hc => (hT c (hsT c hc).1).1, fun c hc d hd hcd => ?_, Nat.ceil_le.2 h5.le, c0,
    (hT c0 (hsT c0 hc0).1).1, fun d hd => ?_⟩) fun c hc => (hT c (hsT c hc).1).2.2
  · have hc' := hT c (hsT c hc).1; have hd' := hT d (hsT d hd).1
    have hl : c.1 ≠ d.1 := fun he => hcd (by rw [← (hsT c hc).2, ← (hsT d hd).2, he])
    rcases lt_or_gt_of_ne hl with hl | hl
    · exact bands_disjoint hc'.2.1 hd'.2.1 (h.lab d hd'.1).2.1 (h.sep c hc'.1 d hd'.1 hl)
    · exact (bands_disjoint hd'.2.1 hc'.2.1 (h.lab c hc'.1).2.1 (h.sep d hd'.1 c hc'.1 hl)).symm
  · have h1 := anc_dist (hT c0 (hsT c0 hc0).1).2.1
    have h2 := anc_dist (hT d (hsT d hd).1).2.1
    have h3 := hmin d hd
    have h4 := (h.lab d (hT d (hsT d hd).1).1).2.1
    have e : ringGeometry.enlargement = 4 := rfl
    change dist _ _ < _
    rw [e]
    have h5 := dist_triangle_left (ringAt c0).center (ringAt d).center x
    linarith

end CriticalFK.P1601
