import CriticalFK.P227Visit

/-! P227: arcs of the rims of infinitely many callers which have the same rim in V. If their ends in V belong to a
finite set, then they have finitely many traces on a compact part of V (`arcs_finite`). If one end belongs to a finite set
and the other end is the first point of a common set, then there are finitely many such ends (`ends_finite`). -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227

/-- An open arc J of the closed curve R with the ends a, b. -/
structure RimArc (R J : Set Sph) (a b : Sph) : Prop where
  sub : J ⊆ R
  left : a ∈ R
  right : b ∈ R
  notLeft : a ∉ J
  notRight : b ∉ J
  nearLeft : a ∈ closure J
  nearRight : b ∈ closure J
  isolate : ∀ N ⊆ R, IsPreconnected N → (N ∩ J).Nonempty → a ∉ N → b ∉ N → N ⊆ J

theorem RimArc.symm {R J : Set Sph} {a b : Sph} (h : RimArc R J a b) : RimArc R J b a :=
  ⟨h.sub, h.right, h.left, h.notRight, h.notLeft, h.nearRight, h.nearLeft, fun N h1 h2 h3 h4 h5 => h.isolate N h1 h2 h3 h5 h4⟩

/-- A chart of R around the point φ c. -/
structure RimChart (R : Set Sph) (φ : ℝ → Sph) (a c b : ℝ) : Prop where
  lt : a < c
  lt' : c < b
  cont : ContinuousOn φ (Ioo a b)
  inj : InjOn φ (Ioo a b)
  maps : MapsTo φ (Ioo a b) R
  nhds : ∀ s t u, a ≤ s → s < t → t < u → u ≤ b → φ '' Ioo s u ∈ 𝓝[R] (φ t)

section family
variable {ι : Type*} {R₀ V K : Set Sph} {R J : ι → Set Sph} {a b : ι → Sph} {E : Set Sph}

theorem part_or {R : Set Sph} {φ : ℝ → Sph} {α c β s u : ℝ} (hφ : RimChart R φ α c β) (hs : α ≤ s) (hu : u ≤ β)
    {R' J : Set Sph} {a b : Sph} (hJ : RimArc R' J a b) (hR : φ '' Ioo s u ⊆ R') (ha : a ∉ φ '' Ioo s u) (hb : b ∉ φ '' Ioo s u) :
    φ '' Ioo s u ⊆ J ∨ Disjoint (φ '' Ioo s u) J := by
  by_cases h : (φ '' Ioo s u ∩ J).Nonempty
  · exact Or.inl (hJ.isolate _ hR (isPreconnected_Ioo.image _ (hφ.cont.mono (Ioo_subset_Ioo hs hu))) h ha hb)
  · exact Or.inr (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h))

/-- Every point of the rim has a small chart. -/
def Charted (R : Set Sph) : Prop :=
  ∀ z ∈ R, ∀ O : Set Sph, IsOpen O → z ∈ O → ∃ (φ : ℝ → Sph) (α c β : ℝ), RimChart R φ α c β ∧ φ c = z ∧ φ '' Ioo α β ⊆ O

theorem RimChart.split {φ : ℝ → Sph} {α c β : ℝ} (hφ : RimChart R₀ φ α c β) :
    φ '' Ioo α β = φ '' Ioo α c ∪ {φ c} ∪ φ '' Ioo c β := by
  rw [← image_singleton, ← image_union, ← image_union]
  congr 1
  ext t
  constructor
  · intro ht
    rcases lt_trichotomy t c with h | h | h
    · exact Or.inl (Or.inl ⟨ht.1, h⟩)
    · exact Or.inl (Or.inr h)
    · exact Or.inr ⟨h, ht.2⟩
  · rintro ((ht | ht) | ht)
    · exact ⟨ht.1, ht.2.trans hφ.lt'⟩
    · rw [mem_singleton_iff] at ht; rw [ht]; exact ⟨hφ.lt, hφ.lt'⟩
    · exact ⟨hφ.lt.trans ht.1, ht.2⟩

/-- **Finitely many traces.** -/
theorem arcs_finite (hR₀ : IsClosed R₀) (hc : Charted R₀) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (hR : ∀ i, R i ∩ V = R₀ ∩ V) (hE : E.Finite) (hJ : ∀ i, RimArc (R i) (J i) (a i) (b i))
    (ha : ∀ i, a i ∈ V → a i ∈ E) (hb : ∀ i, b i ∈ V → b i ∈ E) : (range fun i => J i ∩ K).Finite := by
  refine hK.induction_on (p := fun S => (range fun i => J i ∩ S).Finite) ?_ ?_ ?_ ?_
  · refine (finite_singleton (∅ : Set Sph)).subset ?_
    rintro _ ⟨i, rfl⟩; simp
  · intro S T hST h
    refine (h.image fun A => A ∩ S).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, by show (J i ∩ T) ∩ S = J i ∩ S; rw [inter_assoc, inter_eq_right.2 hST]⟩
  · intro S T h1 h2
    refine (h1.image2 (fun A B => A ∪ B) h2).subset ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, _, ⟨i, rfl⟩, (inter_union_distrib_left _ _ _).symm⟩
  · intro z hz
    by_cases hzR : z ∈ R₀
    swap
    · refine ⟨R₀ᶜ ∩ V, mem_nhdsWithin_of_mem_nhds (inter_mem (hR₀.isOpen_compl.mem_nhds hzR) (hV.mem_nhds (hKV hz))), ?_⟩
      refine (finite_singleton (∅ : Set Sph)).subset ?_
      rintro _ ⟨i, rfl⟩
      refine eq_empty_iff_forall_notMem.2 fun w hw => hw.2.1 ((hR i).subset ⟨(hJ i).sub hw.1, hw.2.2⟩).1
    obtain ⟨φ, α, c, β, hφ, rfl, hO⟩ := hc z hzR (V ∩ (E \ {z})ᶜ) (hV.inter (hE.subset sdiff_subset).isClosed.isOpen_compl)
      ⟨hKV hz, fun h => h.2 rfl⟩
    have hN := hφ.nhds α c β le_rfl hφ.lt hφ.lt' le_rfl
    obtain ⟨O, hO1, hO2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN
    refine ⟨O ∩ V, mem_nhdsWithin_of_mem_nhds (inter_mem hO1 (hV.mem_nhds (hKV hz))), ?_⟩
    let F : Set (Set Sph) := (fun x : Prop × Prop × Prop =>
      ({w | w ∈ φ '' Ioo α c ∧ x.1} ∪ {w | w = φ c ∧ x.2.1} ∪ {w | w ∈ φ '' Ioo c β ∧ x.2.2}) ∩ (O ∩ V)) '' univ
    refine (finite_univ.image _ : F.Finite).subset ?_
    rintro _ ⟨i, rfl⟩
    have hsub : ∀ {s u}, α ≤ s → u ≤ β → φ '' Ioo s u ⊆ R i := fun hs hu w hw =>
      ((hR i).superset ⟨(image_subset_iff.2 (hφ.maps.mono_left (Ioo_subset_Ioo hs hu))) hw,
        (hO (image_mono (Ioo_subset_Ioo hs hu) hw)).1⟩).1
    have avoid : ∀ e : Sph, (e ∈ V → e ∈ E) → ∀ {s u}, α ≤ s → u ≤ β → (c ∉ Ioo s u) → e ∉ φ '' Ioo s u := by
      rintro e he s u hs hu hcs ⟨t, ht, rfl⟩
      have ht' := Ioo_subset_Ioo hs hu ht
      have h1 := hO (mem_image_of_mem _ ht')
      refine h1.2 ⟨he h1.1, fun h2 => hcs ?_⟩
      rw [hφ.inj ⟨hφ.lt, hφ.lt'⟩ ht' (mem_singleton_iff.1 h2).symm]; exact ht
    have p1 := part_or hφ (s := α) (u := c) le_rfl hφ.lt'.le (hJ i) (hsub le_rfl hφ.lt'.le)
      (avoid _ (ha i) le_rfl hφ.lt'.le fun h => lt_irrefl _ h.2) (avoid _ (hb i) le_rfl hφ.lt'.le fun h => lt_irrefl _ h.2)
    have p2 := part_or hφ (s := c) (u := β) hφ.lt.le le_rfl (hJ i) (hsub hφ.lt.le le_rfl)
      (avoid _ (ha i) hφ.lt.le le_rfl fun h => lt_irrefl _ h.1) (avoid _ (hb i) hφ.lt.le le_rfl fun h => lt_irrefl _ h.1)
    refine ⟨(φ '' Ioo α c ⊆ J i, φ c ∈ J i, φ '' Ioo c β ⊆ J i), mem_univ _, ?_⟩
    ext w
    constructor
    · rintro ⟨((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩), h3⟩
      · exact ⟨h2 h1, h3⟩
      · exact ⟨h1 ▸ h2, h3⟩
      · exact ⟨h2 h1, h3⟩
    · rintro ⟨h1, h3⟩
      have h4 : w ∈ φ '' Ioo α β := hO2 ⟨h3.1, ((hR i).subset ⟨(hJ i).sub h1, h3.2⟩).1⟩
      rw [hφ.split] at h4
      refine ⟨?_, h3⟩
      rcases h4 with (h4 | h4) | h4
      · exact Or.inl (Or.inl ⟨h4, p1.resolve_right fun h => disjoint_left.1 h h4 h1⟩)
      · exact Or.inl (Or.inr ⟨h4, (mem_singleton_iff.1 h4) ▸ h1⟩)
      · exact Or.inr ⟨h4, p2.resolve_right fun h => disjoint_left.1 h h4 h1⟩

/-- **Finitely many ends.** -/
theorem ends_finite {C : Set Sph} (hR₀ : IsClosed R₀) (hc : Charted R₀) (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (hR : ∀ i, R i ∩ V = R₀ ∩ V) (hE : E.Finite) (hJ : ∀ i, RimArc (R i) (J i) (a i) (b i))
    (ha : ∀ i, a i ∈ V → a i ∈ E) (hb : ∀ i, b i ∈ V → b i ∈ C) (hC : ∀ i, Disjoint (J i) (C ∩ V)) :
    ((range b) ∩ K).Finite := by
  refine hK.induction_on (p := fun S => (range b ∩ S).Finite) (by simp) ?_ ?_ ?_
  · intro S T hST h; exact h.subset (inter_subset_inter_right _ hST)
  · intro S T h1 h2; rw [inter_union_distrib_left]; exact h1.union h2
  · intro z hz
    by_cases hzR : z ∈ R₀
    swap
    · refine ⟨R₀ᶜ ∩ V, mem_nhdsWithin_of_mem_nhds (inter_mem (hR₀.isOpen_compl.mem_nhds hzR) (hV.mem_nhds (hKV hz))), ?_⟩
      convert finite_empty
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro _ ⟨⟨i, rfl⟩, hw⟩
      exact hw.1 ((hR i).subset ⟨(hJ i).right, hw.2⟩).1
    obtain ⟨φ, α, c, β, hφ, rfl, hO⟩ := hc z hzR (V ∩ (E \ {z})ᶜ) (hV.inter (hE.subset sdiff_subset).isClosed.isOpen_compl)
      ⟨hKV hz, fun h => h.2 rfl⟩
    have hN := hφ.nhds α c β le_rfl hφ.lt hφ.lt' le_rfl
    obtain ⟨O, hO1, hO2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hN
    refine ⟨O ∩ V, mem_nhdsWithin_of_mem_nhds (inter_mem hO1 (hV.mem_nhds (hKV hz))), ?_⟩
    -- the part (s, u) of the chart next to the end φ t belongs to the arc
    let T : ℝ → ℝ → Set ℝ := fun s u => {t | t ∈ Ioo α β ∧ t ≠ c ∧ ∃ i, b i = φ t ∧ φ '' Ioo s u ⊆ J i}
    have hsub : ∀ i, ∀ {s u}, α ≤ s → u ≤ β → φ '' Ioo s u ⊆ R i := fun i s u hs hu w hw =>
      ((hR i).superset ⟨(image_subset_iff.2 (hφ.maps.mono_left (Ioo_subset_Ioo hs hu))) hw,
        (hO (image_mono (Ioo_subset_Ioo hs hu) hw)).1⟩).1
    have avoidA : ∀ i, ∀ {s u}, α ≤ s → u ≤ β → (c ∉ Ioo s u) → a i ∉ φ '' Ioo s u := by
      rintro i s u hs hu hcs ⟨t, ht, he⟩
      have ht' := Ioo_subset_Ioo hs hu ht
      have h1 := hO (mem_image_of_mem _ ht')
      rw [he] at h1
      refine h1.2 ⟨ha i h1.1, fun h2 => hcs ?_⟩
      have h3 : φ t = φ c := he.trans (mem_singleton_iff.1 h2)
      rw [← hφ.inj ht' ⟨hφ.lt, hφ.lt'⟩ h3]; exact ht
    have avoidB : ∀ i t, t ∈ Ioo α β → b i = φ t → ∀ {s u}, α ≤ s → u ≤ β → t ∉ Ioo s u → b i ∉ φ '' Ioo s u := by
      rintro i t ht he s u hs hu hts ⟨t', ht', he'⟩
      rw [he] at he'
      exact hts (hφ.inj (Ioo_subset_Ioo hs hu ht') ht he' ▸ ht')
    have two : ∀ i t, b i = φ t → ∀ s u, α ≤ s → s < t → t < u → u ≤ β → c ∉ Ioo s t → c ∉ Ioo t u →
        φ '' Ioo s t ⊆ J i ∨ φ '' Ioo t u ⊆ J i := by
      intro i t he s u hs hst htu hu c1 c2
      have htI : t ∈ Ioo α β := ⟨hs.trans_lt hst, htu.trans_le hu⟩
      have hNt := hφ.nhds s t u hs hst htu hu
      have hNt' : φ '' Ioo s u ∈ 𝓝[R i] (φ t) := by
        obtain ⟨O', h1, h2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hNt
        refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨O' ∩ V, inter_mem h1 (hV.mem_nhds (hO (mem_image_of_mem _ htI)).1), ?_⟩
        rintro w ⟨⟨w1, w2⟩, w3⟩
        exact h2 ⟨w1, ((hR i).subset ⟨w3, w2⟩).1⟩
      obtain ⟨O', h1, h2⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hNt'
      obtain ⟨w, hwO, hwJ⟩ := mem_closure_iff_nhds.1 (hJ i).nearRight O' (he ▸ h1)
      obtain ⟨t', ht', rfl⟩ := h2 ⟨hwO, (hJ i).sub hwJ⟩
      have hne : t' ≠ t := fun e => (hJ i).notRight (by rw [he, ← e]; exact hwJ)
      rcases lt_or_gt_of_ne hne with h3 | h3
      · refine Or.inl ((part_or hφ hs htI.2.le (hJ i) (hsub i hs htI.2.le) (avoidA i hs htI.2.le c1)
          (avoidB i t htI he hs htI.2.le fun h => lt_irrefl _ h.2)).resolve_right fun h =>
            disjoint_left.1 h (mem_image_of_mem _ ⟨ht'.1, h3⟩) hwJ)
      · refine Or.inr ((part_or hφ htI.1.le hu (hJ i) (hsub i htI.1.le hu) (avoidA i htI.1.le hu c2)
          (avoidB i t htI he htI.1.le hu fun h => lt_irrefl _ h.1)).resolve_right fun h =>
            disjoint_left.1 h (mem_image_of_mem _ ⟨h3, ht'.2⟩) hwJ)
    have clash : ∀ i j t s u, α ≤ s → u ≤ β → t ∈ Ioo s u → b j = φ t → φ '' Ioo s u ⊆ J i → False := by
      intro i j t s u hs hu ht he hJi
      have h1 := (hO (mem_image_of_mem _ (Ioo_subset_Ioo hs hu ht))).1
      exact disjoint_left.1 (hC i) (hJi (mem_image_of_mem _ ht)) ⟨he ▸ hb j (he ▸ h1), h1⟩
    let S₁ : Set ℝ := {t | t ∈ Ioo α c ∧ ∃ i, b i = φ t ∧ φ '' Ioo α t ⊆ J i}
    let S₂ : Set ℝ := {t | t ∈ Ioo α c ∧ ∃ i, b i = φ t ∧ φ '' Ioo t c ⊆ J i}
    let S₃ : Set ℝ := {t | t ∈ Ioo c β ∧ ∃ i, b i = φ t ∧ φ '' Ioo c t ⊆ J i}
    let S₄ : Set ℝ := {t | t ∈ Ioo c β ∧ ∃ i, b i = φ t ∧ φ '' Ioo t β ⊆ J i}
    have f1 : S₁.Subsingleton := by
      rintro t ⟨ht, i, hi, hJi⟩ t' ⟨ht', j, hj, hJj⟩
      rcases lt_trichotomy t t' with h | h | h
      · exact (clash j i t α t' le_rfl (ht'.2.le.trans hφ.lt'.le) ⟨ht.1, h⟩ hi hJj).elim
      · exact h
      · exact (clash i j t' α t le_rfl (ht.2.le.trans hφ.lt'.le) ⟨ht'.1, h⟩ hj hJi).elim
    have f2 : S₂.Subsingleton := by
      rintro t ⟨ht, i, hi, hJi⟩ t' ⟨ht', j, hj, hJj⟩
      rcases lt_trichotomy t t' with h | h | h
      · exact (clash i j t' t c ht.1.le hφ.lt'.le ⟨h, ht'.2⟩ hj hJi).elim
      · exact h
      · exact (clash j i t t' c ht'.1.le hφ.lt'.le ⟨h, ht.2⟩ hi hJj).elim
    have f3 : S₃.Subsingleton := by
      rintro t ⟨ht, i, hi, hJi⟩ t' ⟨ht', j, hj, hJj⟩
      rcases lt_trichotomy t t' with h | h | h
      · exact (clash j i t c t' hφ.lt.le ht'.2.le ⟨ht.1, h⟩ hi hJj).elim
      · exact h
      · exact (clash i j t' c t hφ.lt.le ht.2.le ⟨ht'.1, h⟩ hj hJi).elim
    have f4 : S₄.Subsingleton := by
      rintro t ⟨ht, i, hi, hJi⟩ t' ⟨ht', j, hj, hJj⟩
      rcases lt_trichotomy t t' with h | h | h
      · exact (clash i j t' t β (hφ.lt.le.trans ht.1.le) le_rfl ⟨h, ht'.2⟩ hj hJi).elim
      · exact h
      · exact (clash j i t t' β (hφ.lt.le.trans ht'.1.le) le_rfl ⟨h, ht.2⟩ hi hJj).elim
    refine (((((f1.finite.union f2.finite).union f3.finite).union f4.finite).image φ).union (finite_singleton (φ c))).subset ?_
    rintro _ ⟨⟨i, rfl⟩, hw⟩
    obtain ⟨t, ht, he⟩ := hO2 ⟨hw.1, ((hR i).subset ⟨(hJ i).right, hw.2⟩).1⟩
    rcases lt_trichotomy t c with h | h | h
    · left
      refine ⟨t, ?_, he⟩
      rcases two i t he.symm α c le_rfl ht.1 h hφ.lt'.le (fun k => absurd k.2 (not_lt.2 h.le)) (fun k => lt_irrefl _ k.2) with k | k
      · exact Or.inl (Or.inl (Or.inl ⟨⟨ht.1, h⟩, i, he.symm, k⟩))
      · exact Or.inl (Or.inl (Or.inr ⟨⟨ht.1, h⟩, i, he.symm, k⟩))
    · right; rw [← he, h]; rfl
    · left
      refine ⟨t, ?_, he⟩
      rcases two i t he.symm c β hφ.lt.le h ht.2 le_rfl (fun k => lt_irrefl _ k.1) (fun k => absurd k.1 (not_lt.2 h.le)) with k | k
      · exact Or.inl (Or.inr ⟨⟨h, ht.2⟩, i, he.symm, k⟩)
      · exact Or.inr ⟨⟨h, ht.2⟩, i, he.symm, k⟩

end family

/-! ### The rim of a caller -/

/-- The rim, and its arc between two turns from x. -/
def rimOf (F : SphereMap) : Set Sph := F '' (pt '' Metric.sphere (0 : ℂ) 1)
def turnArc (F : SphereMap) (x : ℂ) (l r : ℝ) : Set Sph := {z | ∃ w : ℂ, ‖w‖ = 1 ∧ l < S04.turn x w ∧ S04.turn x w < r ∧ z = F (pt w)}

theorem circle_sub : pt '' Metric.sphere (0 : ℂ) 1 ⊆ closure disc := by
  rw [N78Ray.closure_disc]; exact image_mono Metric.sphere_subset_closedBall

section rim
variable {F : SphereMap} (hF : CallerMap F) {x : ℂ} (hx : ‖x‖ = 1)
include hF hx

theorem rimMap_cont : Continuous fun t : ℝ => F (pt (S04.circleFrom x t)) :=
  hF.cont.comp_continuous (OnePoint.continuous_coe.comp (continuous_circleFrom x)) fun t =>
    circle_sub ⟨_, mem_sphere_zero_iff_norm.2 (P91.circleFrom_mem hx t), rfl⟩

theorem rimMap_inj : InjOn (fun t : ℝ => F (pt (S04.circleFrom x t))) (Ico 0 1) := fun s hs t ht e =>
  P91.circleFrom_inj hx hs ht (OnePoint.coe_injective (hF.inj
    (circle_sub ⟨_, mem_sphere_zero_iff_norm.2 (P91.circleFrom_mem hx s), rfl⟩)
    (circle_sub ⟨_, mem_sphere_zero_iff_norm.2 (P91.circleFrom_mem hx t), rfl⟩) e))

theorem rimOf_eq : rimOf F = (fun t : ℝ => F (pt (S04.circleFrom x t))) '' Icc 0 1 := by
  ext z
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    exact ⟨S04.turn x w, ⟨(P91.turn_mem x w).1, (P91.turn_mem x w).2.le⟩,
      by show F (pt (S04.circleFrom x _)) = _; rw [P91.circleFrom_turn hx (mem_sphere_zero_iff_norm.1 hw)]⟩
  · rintro ⟨t, -, rfl⟩
    exact ⟨_, ⟨_, mem_sphere_zero_iff_norm.2 (P91.circleFrom_mem hx t), rfl⟩, rfl⟩

theorem rim_closed : IsClosed (rimOf F) := by
  rw [rimOf_eq hF hx]; exact (isCompact_Icc.image (rimMap_cont hF hx)).isClosed

theorem turnArc_eq {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) :
    turnArc F x l r = (fun t : ℝ => F (pt (S04.circleFrom x t))) '' Ioo l r := by
  ext z
  constructor
  · rintro ⟨w, hw, h1, h2, rfl⟩
    exact ⟨S04.turn x w, ⟨h1, h2⟩, by show F (pt (S04.circleFrom x _)) = _; rw [P91.circleFrom_turn hx hw]⟩
  · rintro ⟨t, ht, rfl⟩
    have h1 := P91.turn_circleFrom hx (u := t) ⟨hl.trans ht.1.le, ht.2.trans_le hr⟩
    exact ⟨_, P91.circleFrom_mem hx t, by rw [h1]; exact ht.1, by rw [h1]; exact ht.2, rfl⟩

theorem turnArc_rim {l r : ℝ} (hl : 0 ≤ l) (hlr : l < r) (hr : r < 1) :
    RimArc (rimOf F) (turnArc F x l r) (F (pt (S04.circleFrom x l))) (F (pt (S04.circleFrom x r))) := by
  set g : ℝ → Sph := fun t => F (pt (S04.circleFrom x t)) with hg
  have gc : Continuous g := rimMap_cont hF hx
  have gi : InjOn g (Ico 0 1) := rimMap_inj hF hx
  have g1 : g 1 = g 0 := by show F (pt (S04.circleFrom x 1)) = F (pt (S04.circleFrom x 0)); rw [P91.circleFrom_one, P91.circleFrom_zero]
  rw [turnArc_eq hF hx hl hr.le, rimOf_eq hF hx]
  have hlI : l ∈ Ico (0:ℝ) 1 := ⟨hl, hlr.trans hr⟩
  have hrI : r ∈ Ico (0:ℝ) 1 := ⟨hl.trans hlr.le, hr⟩
  have io : Ioo l r ⊆ Ico 0 1 := fun t ht => ⟨hl.trans ht.1.le, ht.2.trans hr⟩
  have hcl : closure (g '' Ioo l r) ⊇ g '' Icc l r := by
    rw [← closure_Ioo hlr.ne]; exact image_closure_subset_closure_image gc
  refine ⟨image_mono fun t ht => ⟨hl.trans ht.1.le, (ht.2.trans hr).le⟩, ⟨l, ⟨hl, hlI.2.le⟩, rfl⟩, ⟨r, ⟨hrI.1, hr.le⟩, rfl⟩, ?_, ?_,
    hcl ⟨l, ⟨le_rfl, hlr.le⟩, rfl⟩, hcl ⟨r, ⟨hlr.le, le_rfl⟩, rfl⟩, ?_⟩
  · rintro ⟨t, ht, e⟩; exact ht.1.ne' (gi (io ht) hlI e)
  · rintro ⟨t, ht, e⟩; exact ht.2.ne (gi (io ht) hrI e)
  · intro N hN hNc hNJ ha hb
    let C₁ : Set Sph := g '' Icc 0 l ∪ g '' Icc r 1
    let C₂ : Set Sph := g '' Icc l r
    have k1 : IsClosed C₁ := (isCompact_Icc.image gc).isClosed.union (isCompact_Icc.image gc).isClosed
    have k2 : IsClosed C₂ := (isCompact_Icc.image gc).isClosed
    have hcov : N ⊆ C₁ ∪ C₂ := fun z hz => by
      obtain ⟨t, ht, rfl⟩ := hN hz
      rcases le_total t l with h | h
      · exact Or.inl (Or.inl ⟨t, ⟨ht.1, h⟩, rfl⟩)
      rcases le_total t r with h' | h'
      · exact Or.inr ⟨t, ⟨h, h'⟩, rfl⟩
      · exact Or.inl (Or.inr ⟨t, ⟨h', ht.2⟩, rfl⟩)
    have h0 : ∀ z ∈ C₁ ∩ C₂, z = g l ∨ z = g r := by
      rintro _ ⟨h1, ⟨t, ht, rfl⟩⟩
      have htI : t ∈ Ico (0:ℝ) 1 := ⟨hl.trans ht.1, ht.2.trans_lt hr⟩
      rcases h1 with ⟨s, hs, e⟩ | ⟨s, hs, e⟩
      · have := gi ⟨hs.1, hs.2.trans_lt hlI.2⟩ htI e
        left; rw [le_antisymm ht.1 (this ▸ hs.2)]
      · rcases hs.2.lt_or_eq with h1 | h1
        · have := gi ⟨hrI.1.trans hs.1, h1⟩ htI e
          right; rw [le_antisymm (this ▸ hs.1) ht.2]
        · rw [h1, g1] at e
          have := gi ⟨le_rfl, one_pos⟩ htI e
          left; rw [le_antisymm ht.1 (this ▸ hl)]
    have hN1 : ¬ (N ∩ C₁).Nonempty := fun h1 => by
      obtain ⟨z, hz, hz'⟩ := isPreconnected_closed_iff.1 hNc C₁ C₂ k1 k2 hcov h1
        (hNJ.mono (inter_subset_inter_right _ (image_mono Ioo_subset_Icc_self)))
      rcases h0 z hz' with rfl | rfl
      · exact ha hz
      · exact hb hz
    intro z hz
    obtain ⟨t, ht, rfl⟩ := (hcov hz).resolve_left fun h => hN1 ⟨_, hz, h⟩
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, rfl⟩
    · rintro rfl; exact ha hz
    · rintro rfl; exact hb hz

theorem rim_charted : Charted (rimOf F) := by
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩ O hO hz
  have hw1 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 hw
  let x' := S04.circleFrom w (1 / 2)
  have hx' : ‖x'‖ = 1 := P91.circleFrom_mem hw1 _
  set g : ℝ → Sph := fun t => F (pt (S04.circleFrom x' t)) with hg
  have gc : Continuous g := rimMap_cont hF hx'
  have gi : InjOn g (Ico 0 1) := rimMap_inj hF hx'
  have g1 : g 1 = g 0 := by show F (pt (S04.circleFrom x' 1)) = F (pt (S04.circleFrom x' 0)); rw [P91.circleFrom_one, P91.circleFrom_zero]
  have hh : S04.circleFrom x' (1 / 2) = w := by
    show S04.circleFrom w (1/2) * _ = w
    unfold S04.circleFrom
    rw [mul_assoc, ← Complex.exp_add]
    have : ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) * Complex.I + ((2 * Real.pi * (1 / 2) : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I, mul_one]
  have gh : g (1 / 2) = F (pt w) := by show F (pt (S04.circleFrom x' (1/2))) = _; rw [hh]
  obtain ⟨δ, hδ, hδO⟩ := Metric.mem_nhds_iff.1 (gc.continuousAt.preimage_mem_nhds (gh ▸ hO.mem_nhds hz))
  let η := min δ (1 / 4)
  have hη : 0 < η := lt_min hδ (by norm_num)
  have hη4 : η ≤ 1 / 4 := min_le_right _ _
  have hI : Ioo (1 / 2 - η) (1 / 2 + η) ⊆ Ico 0 1 := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨g, 1 / 2 - η, 1 / 2, 1 / 2 + η, ⟨by linarith, by linarith, gc.continuousOn, gi.mono hI, fun t ht => ?_, ?_⟩, gh, ?_⟩
  · exact ⟨_, ⟨_, mem_sphere_zero_iff_norm.2 (P91.circleFrom_mem hx' t), rfl⟩, rfl⟩
  · intro s t u hs hst htu hu
    let D : Set Sph := g '' Icc 0 s ∪ g '' Icc u 1
    have hD : IsClosed D := (isCompact_Icc.image gc).isClosed.union (isCompact_Icc.image gc).isClosed
    have ht : t ∈ Ico (0:ℝ) 1 := hI ⟨hs.trans_lt hst, htu.trans_le hu⟩
    have hnD : g t ∉ D := by
      rintro (⟨v, hv, e⟩ | ⟨v, hv, e⟩)
      · have := gi ⟨hv.1, by linarith [hv.2]⟩ ht e
        linarith [hv.2]
      · rcases hv.2.lt_or_eq with h1 | h1
        · have := gi ⟨by linarith [hv.1], h1⟩ ht e
          linarith [hv.1]
        · rw [h1, g1] at e
          have := gi ⟨le_rfl, one_pos⟩ ht e
          linarith
    refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨Dᶜ, hD.isOpen_compl.mem_nhds hnD, ?_⟩
    rintro z ⟨hzD, hzR⟩
    rw [rimOf_eq hF hx'] at hzR
    obtain ⟨v, hv, rfl⟩ := hzR
    refine ⟨v, ⟨not_le.1 fun h => hzD (Or.inl ⟨v, ⟨hv.1, h⟩, rfl⟩), not_le.1 fun h => hzD (Or.inr ⟨v, ⟨h, hv.2⟩, rfl⟩)⟩, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hδO (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> [linarith [ht.1, min_le_left δ (1/4)]; linarith [ht.2, min_le_left δ (1/4)]])

end rim
end CriticalFK.P227
#print axioms CriticalFK.P227.arcs_finite
#print axioms CriticalFK.P227.ends_finite
#print axioms CriticalFK.P227.turnArc_rim
#print axioms CriticalFK.P227.rim_charted
