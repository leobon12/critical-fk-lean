import CriticalFK.P2114Defs

/-! P2190, part 2: two rings which run through the same arcs (`P2067.RingMatch`) and are run through once: the change g of the fractions is onto and continuous, and it carries points to points. -/
noncomputable section
open Set Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2190
open P2067

variable {γ γ' : ℝ → ST1.Sphere} {g : ℝ → ℝ}

private theorem i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
private theorem i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp

theorem ring_maps (R : RingMatch γ γ' g) : MapsTo g (Icc 0 1) (Icc 0 1) := fun _ hc =>
  ⟨R.zero ▸ R.mono.monotoneOn i0 hc hc.1,R.one ▸ R.mono.monotoneOn hc i1 hc.2⟩

theorem ring_maps' (R : RingMatch γ γ' g) : MapsTo g (Ioo 0 1) (Ioo 0 1) := fun _ hc =>
  ⟨R.zero ▸ R.mono i0 ⟨hc.1.le,hc.2.le⟩ hc.1,R.one ▸ R.mono ⟨hc.1.le,hc.2.le⟩ i1 hc.2⟩

/-- Near c every other fraction is an inner one. -/
theorem inner_near {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) : ∃ ε > 0, ∀ t ∈ Icc (0:ℝ) 1, |t - c| ≤ ε → t ≠ c → t ∈ Ioo (0:ℝ) 1 := by
  rcases hc.1.eq_or_lt with rfl | h0
  · refine ⟨1/2,by norm_num,fun t ht h hne => ⟨ht.1.lt_of_ne' hne,?_⟩⟩
    linarith [(abs_le.1 h).2]
  rcases hc.2.eq_or_lt with rfl | h1
  · refine ⟨1/2,by norm_num,fun t ht h hne => ⟨?_,ht.2.lt_of_ne hne⟩⟩
    linarith [(abs_le.1 h).1]
  refine ⟨min c (1 - c) / 2,by have : 0 < min c (1 - c) := lt_min h0 (by linarith); linarith,fun t _ h _ => ⟨?_,?_⟩⟩
  · linarith [(abs_le.1 h).1,min_le_left c (1 - c)]
  · linarith [(abs_le.1 h).2,min_le_right c (1 - c)]

/-- A point of γ' which lies in all arcs around c is γ c. -/
theorem ring_squeeze (R : RingMatch γ γ' g) (I : InjOn γ (Ioo 0 1)) {c y : ℝ} (hc : c ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (h1 : ∀ e ∈ Icc (0:ℝ) 1, e < c → g e ≤ y) (h2 : ∀ e ∈ Icc (0:ℝ) 1, c < e → y ≤ g e) :
    γ' y = γ c := by
  have near : ∀ ε > 0, ∃ t ∈ Icc (0:ℝ) 1, |t - c| ≤ ε ∧ γ t = γ' y := fun ε hε => by
    have he : max 0 (c - ε) ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _,max_le zero_le_one (by linarith [hc.2])⟩
    have he' : min 1 (c + ε) ∈ Icc (0:ℝ) 1 := ⟨le_min zero_le_one (by linarith [hc.1]),min_le_left _ _⟩
    have hlt : max 0 (c - ε) < min 1 (c + ε) := max_lt (lt_min one_pos (by linarith [hc.1])) (lt_min (by linarith [hc.2]) (by linarith))
    have : γ' y ∈ γ' '' Icc (g (max 0 (c - ε))) (g (min 1 (c + ε))) := by
      refine mem_image_of_mem _ ⟨?_,?_⟩
      · rcases max_choice 0 (c - ε) with e | e
        · rw [e, R.zero]; exact hy.1
        · exact h1 _ he (by rw [e]; linarith)
      · rcases min_choice 1 (c + ε) with e | e
        · rw [e, R.one]; exact hy.2
        · exact h2 _ he' (by rw [e]; linarith)
    rw [R.arcs _ he _ he' hlt] at this
    obtain ⟨t,ht,e⟩ := this
    refine ⟨t,⟨he.1.trans ht.1,ht.2.trans he'.2⟩,abs_le.2 ⟨?_,?_⟩,e⟩
    · linarith [(le_max_right 0 (c - ε)).trans ht.1]
    · linarith [ht.2.trans (min_le_right 1 (c + ε))]
  by_contra hn
  obtain ⟨ε,hε,H⟩ := inner_near hc
  obtain ⟨t,a1,a2,a3⟩ := near ε hε
  have tc : t ≠ c := fun e => hn (e ▸ a3.symm)
  have hd := abs_pos.2 (sub_ne_zero.2 tc)
  obtain ⟨t',b1,b2,b3⟩ := near (min ε (|t - c| / 2)) (lt_min hε (half_pos hd))
  have tc' : t' ≠ c := fun e => hn (e ▸ b3.symm)
  have := I (H t a1 a2 tc) (H t' b1 (b2.trans (min_le_left _ _)) tc') (a3.trans b3.symm)
  subst this
  linarith [b2.trans (min_le_right _ _)]

/-- **Partners are one point.** -/
theorem ring_point (R : RingMatch γ γ' g) (I : InjOn γ (Ioo 0 1)) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) : γ' (g c) = γ c :=
  ring_squeeze R I hc (ring_maps R hc) (fun _ he h => (R.mono he hc h).le) fun _ he h => (R.mono hc he h).le

/-- **g is onto.** -/
theorem ring_onto (R : RingMatch γ γ' g) (I : InjOn γ (Ioo 0 1)) (I' : InjOn γ' (Ioo 0 1)) : SurjOn g (Icc 0 1) (Icc 0 1) := by
  -- a gap holds two inner fractions
  have gap : ∀ c ∈ Icc (0:ℝ) 1, ∀ p q : ℝ, 0 ≤ p → p < q → q ≤ 1 → (∀ e ∈ Icc (0:ℝ) 1, e < c → g e ≤ p) → (∀ e ∈ Icc (0:ℝ) 1, c < e → q ≤ g e) → False := fun c hc p q hp hpq hq h1 h2 => by
    have key : ∀ y ∈ Ioo p q, γ' y = γ c := fun y hy =>
      ring_squeeze R I hc ⟨hp.trans hy.1.le,hy.2.le.trans hq⟩ (fun e he h => (h1 e he h).trans hy.1.le) fun e he h => hy.2.le.trans (h2 e he h)
    obtain ⟨y,y1,y2⟩ := exists_between hpq
    obtain ⟨y',y3,y4⟩ := exists_between y2
    have := I' ⟨hp.trans_lt y1,y2.trans_le hq⟩ ⟨hp.trans_lt (y1.trans y3),y4.trans_le hq⟩ ((key y ⟨y1,y2⟩).trans (key y' ⟨y1.trans y3,y4⟩).symm)
    exact absurd this y3.ne
  intro y hy
  set S := {e | e ∈ Icc (0:ℝ) 1 ∧ g e ≤ y}
  have hS : S.Nonempty := ⟨0,i0,by rw [R.zero]; exact hy.1⟩
  have hb : BddAbove S := ⟨1,fun e he => he.1.2⟩
  have hc : sSup S ∈ Icc (0:ℝ) 1 := ⟨le_csSup hb ⟨i0,by rw [R.zero]; exact hy.1⟩,csSup_le hS fun e he => he.1.2⟩
  have lo : ∀ e ∈ Icc (0:ℝ) 1, e < sSup S → g e ≤ y := fun e he h => by
    obtain ⟨e',h1,h2⟩ := exists_lt_of_lt_csSup hS h
    exact (R.mono he h1.1 h2).le.trans h1.2
  have hi : ∀ e ∈ Icc (0:ℝ) 1, sSup S < e → y ≤ g e := fun e he h => by
    by_contra hn
    exact absurd (le_csSup hb ⟨he,(not_le.1 hn).le⟩) (not_le.2 h)
  refine ⟨sSup S,hc,?_⟩
  rcases lt_trichotomy (g (sSup S)) y with h | h | h
  · exact (gap _ hc _ _ (ring_maps R hc).1 h hy.2 (fun e he h => (R.mono he hc h).le) hi).elim
  · exact h
  · exact (gap _ hc _ _ hy.1 h (ring_maps R hc).2 lo fun e he h => (R.mono hc he h).le).elim

theorem ring_onto' (R : RingMatch γ γ' g) (I : InjOn γ (Ioo 0 1)) (I' : InjOn γ' (Ioo 0 1)) : SurjOn g (Ioo 0 1) (Ioo 0 1) := fun y hy => by
  obtain ⟨c,hc,rfl⟩ := ring_onto R I I' ⟨hy.1.le,hy.2.le⟩
  refine ⟨c,⟨hc.1.lt_of_ne' ?_,hc.2.lt_of_ne ?_⟩,rfl⟩
  · rintro rfl; rw [R.zero] at hy; exact lt_irrefl _ hy.1
  · rintro rfl; rw [R.one] at hy; exact lt_irrefl _ hy.2

/-- **g is continuous.** -/
theorem ring_cont (R : RingMatch γ γ' g) (I : InjOn γ (Ioo 0 1)) (I' : InjOn γ' (Ioo 0 1)) : ContinuousOn g (Icc 0 1) := by
  have M := ring_maps R
  have s1 : StrictMono (M.restrict g _ _) := fun a b h => R.mono a.2 b.2 h
  have s2 : Function.Surjective (M.restrict g _ _) := fun y => by
    obtain ⟨c,hc,e⟩ := ring_onto R I I' y.2
    exact ⟨⟨c,hc⟩,Subtype.ext e⟩
  have := (s1.orderIsoOfSurjective _ s2).continuous
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp this

end CriticalFK.P2190
