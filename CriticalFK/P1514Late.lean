import CriticalFK.P1514Limit

/-! P1514: every late stage is a `Sit`; two late stages have the same order. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1514
open S08 I01 P1153 P1374 P1160 P865

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {h : ℕ} {m : MosaicMarks}

/-- The clause `flag` of `Sit` for one listed step. -/
def FlagAt (x : PalmSample) (P : ℝ) (q : MosaicRequests) (m : MosaicMarks) (n : S12.Address) (u : Lab) : Prop :=
  ∃ (l : ℕ) (e : PeelEvent (ST1.representative x.2.1.1.1)) (t : ST1.Flag (ST4.size x.1)),
    P1514.val x P m q n u ≤ l ∧ (mosaicTrace x n)[l]? = some e ∧ (.inl t) ∈ range e.child.dart ∧
    (∀ w, IsLab q n w → P1514.val x P m q n u < P1514.val x P m q n w → l < P1514.val x P m q n w) ∧
    ∀ s, Occurs q (P873.child n s) → birthStep x n s = l → birthStep x n s = P1514.val x P m q n u

theorem flag_ev (H : Typ p ω m h) {n} (hn : Named (mosaicRequests h) n) {u} (hu : IsLab (mosaicRequests h) n u) :
    ∀ᶠ j in atTop, FlagAt (p.finite j ω) (p.scale j) (mosaicRequests h) m n u := by
  obtain ⟨a, v, hv, hf⟩ := node_of H hn
  have g := H.base
  have G0 := node_good H.good hv
  have hall : ∀ w, ∃ f s, IsLab (mosaicRequests h) n w → Ends p ω m h n a v w f s := by
    intro w
    by_cases hw : IsLab (mosaicRequests h) n w
    · obtain ⟨f, s, k⟩ := lab_ends H hv hf hw
      exact ⟨f, s, fun _ => k⟩
    · exact ⟨fun _ => 0, 0, fun h => (hw h).elim⟩
  choose F S hE using hall
  have U := hE u hu
  rcases end_cases U.isEnd with hpast | ⟨h0, I, hI, he⟩
  · -- a jump after the listed step and before the next one
    let B : Finset ℝ≥0 := insert (life v).toReal.toNNReal (((lab_finite (mosaicRequests h) n).toFinset.image S).filter (S u < ·))
    have hB : B.Nonempty := Finset.insert_nonempty _ _
    have hsB : S u < B.min' hB := by
      rw [Finset.lt_min'_iff]
      intro s hs
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact Real.lt_toNNReal_iff_coe_lt.2 U.life
      · exact (Finset.mem_filter.1 hs).2
    have hlife : B.min' hB ≤ (life v).toReal.toNNReal := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have hlife' : ((B.min' hB : ℝ≥0) : ℝ) ≤ (life v).toReal := by
      have := NNReal.coe_le_coe.2 hlife
      rwa [Real.coe_toNNReal _ ENNReal.toReal_nonneg] at this
    obtain ⟨σ, ⟨h1, h2⟩, h3⟩ := G0.jumps hsB hlife'
    have hσ : σ ≤ top v := top_of ((NNReal.coe_le_coe.2 h2.le).trans hlife')
    obtain ⟨I, hI⟩ := jump_at g hv hσ h3
    have hEnd : P1374.End p ω a v I σ := .inr ⟨h3, I, 0, zero_le_one, hI, Eventually.of_forall fun j => rfl⟩
    have hw : ∀ w ∈ {w | IsLab (mosaicRequests h) n w}, ∀ᶠ j in atTop,
        (P1514.val (p.finite j ω) (p.scale j) m (mosaicRequests h) n w ≤ F u j ∨
          I j < P1514.val (p.finite j ω) (p.scale j) m (mosaicRequests h) n w) := by
      intro w hw
      have W := hE w hw
      rcases le_or_gt (S w) (S u) with h4 | h4
      · filter_upwards [le_past g hv U.isEnd hpast W.isEnd h4, W.eq] with j k1 k2
        exact .inl (k2 ▸ k1)
      · have h5 : B.min' hB ≤ S w := Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_filter.2
          ⟨Finset.mem_image_of_mem _ ((lab_finite (mosaicRequests h) n).mem_toFinset.2 hw), h4⟩))
        filter_upwards [lt_end g hv hEnd W.isEnd (h2.trans_le h5), W.eq] with j k1 k2
        exact .inr (k2 ▸ k1)
    filter_upwards [(lab_finite (mosaicRequests h) n).eventually_all.2 hw, U.eq, lt_end g hv U.isEnd hEnd h1,
      jump_flag g H.good hv hf hσ h3 hI] with j k1 k2 k3 ⟨e, t, k4, k5⟩
    refine ⟨I j, e, t, by rw [k2]; exact k3.le, k4, k5, fun w hw hlt => ?_, fun s hs hb => ?_⟩
    · rcases k1 w hw with k | k
      · rw [k2] at hlt; exact absurd hlt (not_lt.2 k)
      · exact k
    · rcases k1 (.birth s) hs with k | k
      · change birthStep _ _ _ ≤ _ at k; omega
      · change _ < birthStep _ _ _ at k; omega
  · -- the listed step is the jump itself
    have hσ : S u ≤ top v := top_of U.life.le
    filter_upwards [U.eq, he, jump_flag g H.good hv hf hσ h0 hI] with j k1 k2 ⟨e, t, k4, k5⟩
    have k3 : P1514.val (p.finite j ω) (p.scale j) m (mosaicRequests h) n u = I j := k1.trans k2
    exact ⟨I j, e, t, k3.le, k4, k5, fun w _ hlt => k3 ▸ hlt, fun s _ hb => hb.trans k3.symm⟩

theorem ring_ev (H : Typ p ω m h) {i r} (hi : (mosaicRequests h)[i]? = some r) (hr : isRing r = true) :
    ∀ᶠ j in atTop, ∀ (e : PeelEvent (ST1.representative (p.finite j ω).2.1.1.1)) side runs,
      (mosaicTrace (p.finite j ω) r.address)[firstAt (p.finite j ω) (p.scale j) m (mosaicRequests h) i]? = some e →
        e.step = .face side runs → Spread m (mosaicRequests h) runs.length := by
  obtain ⟨hj, hc⟩ := ring_jump hr
  obtain ⟨a, v, hv, hf⟩ := node_of H (named_of_occurs (occurs_of hi hc))
  obtain ⟨f, s, E⟩ := lab_ends H hv hf (u := .first i) ⟨r, hi, rfl, .inr (.inl hj)⟩
  obtain ⟨h0, hI⟩ := E.jump (.inl ⟨i, r, rfl, hi, hj⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (spread_ev m (mosaicRequests h))
  filter_upwards [ring_large H.base hv hf h0 hI N, E.eq] with j k1 k2 e side runs he hs
  change firstAt _ _ _ _ _ = _ at k2
  rw [k2] at he
  exact hN _ (k1 e side runs he hs)

/-- **Every late stage is a `Sit`.** -/
theorem sit_ev (H : Typ p ω m h) : ∀ᶠ j in atTop, Sit (p.finite j ω) (p.scale j) (mosaicRequests h) m := by
  have hF : ∀ᶠ j in atTop, ∀ n ∈ {n | Named (mosaicRequests h) n}, ∀ u ∈ {u | IsLab (mosaicRequests h) n u},
      FlagAt (p.finite j ω) (p.scale j) (mosaicRequests h) m n u :=
    (named_finite _).eventually_all.2 fun n hn => (lab_finite _ n).eventually_all.2 fun u hu => flag_ev H hn hu
  have fin : ∀ Q : ℕ → ℕ → MosaicRequest → Prop, (∀ i r, (mosaicRequests h)[i]? = some r → ∀ᶠ j in atTop, Q j i r) →
      ∀ᶠ j in atTop, ∀ i r, (mosaicRequests h)[i]? = some r → Q j i r := by
    intro Q hQ
    have : ∀ᶠ j in atTop, ∀ i ∈ Iio (mosaicRequests h).length, ∀ r, (mosaicRequests h)[i]? = some r → Q j i r := by
      refine (finite_Iio _).eventually_all.2 fun i hi => ?_
      have h1 := List.getElem?_eq_getElem (show i < (mosaicRequests h).length from hi)
      exact (hQ i _ h1).mono fun j hj r hr => by
        obtain rfl := Option.some.inj (h1.symm.trans hr); exact hj
    exact this.mono fun j hj i r hr => hj i (List.getElem?_eq_some_iff.mp hr).1 r hr
  filter_upwards [hF, fin (fun j i r => (readMosaicPiece (p.finite j ω) (p.scale j) (mosaicRequests h) m i r).Valid (p.scale j)
      (mosaicRequests h) m) fun i r hi => H.legal.at hi,
    fin (fun j i r => isRing r = true → ∀ (e : PeelEvent (ST1.representative (p.finite j ω).2.1.1.1)) side runs,
      (mosaicTrace (p.finite j ω) r.address)[firstAt (p.finite j ω) (p.scale j) m (mosaicRequests h) i]? = some e →
        e.step = .face side runs → Spread m (mosaicRequests h) runs.length) (fun i r hi => by
          by_cases hr : isRing r = true
          · exact (ring_ev H hi hr).mono fun j hj _ => hj
          · exact Eventually.of_forall fun j h => (hr h).elim),
    (blue_tendsto H.base).eventually (spread_ev m (mosaicRequests h))] with j k1 k2 k3 k4
  exact ⟨k2, fun n hn u hu => k1 n hn u hu, k3, k4⟩

/-- **The order of the listed steps is eventually constant.** -/
theorem same_ev (H : Typ p ω m h) : ∃ R : S12.Address → Lab → Lab → Prop, ∀ᶠ j in atTop,
    ∀ n ∈ {n | Named (mosaicRequests h) n}, ∀ u ∈ {u | IsLab (mosaicRequests h) n u}, ∀ w ∈ {u | IsLab (mosaicRequests h) n u},
      (P1514.val (p.finite j ω) (p.scale j) m (mosaicRequests h) n u ≤
        P1514.val (p.finite j ω) (p.scale j) m (mosaicRequests h) n w ↔ R n u w) := by
  refine ⟨fun n u w => ∀ᶠ j in atTop, P1514.val (p.finite j ω) (p.scale j) m (mosaicRequests h) n u ≤
    P1514.val (p.finite j ω) (p.scale j) m (mosaicRequests h) n w, ?_⟩
  refine (named_finite _).eventually_all.2 fun n hn => (lab_finite _ n).eventually_all.2 fun u hu =>
    (lab_finite _ n).eventually_all.2 fun w hw => ?_
  obtain ⟨a, v, hv, hf⟩ := node_of H hn
  obtain ⟨f, s, E⟩ := lab_ends H hv hf hu
  obtain ⟨f', s', E'⟩ := lab_ends H hv hf hw
  rcases end_order H.base hv E.isEnd E'.isEnd with k | k
  · have k' : ∀ᶠ j in atTop, P1514.val (p.finite j ω) (p.scale j) m (mosaicRequests h) n u ≤
        P1514.val (p.finite j ω) (p.scale j) m (mosaicRequests h) n w := by
      filter_upwards [k, E.eq, E'.eq] with j a b c; rw [b, c]; exact a
    exact k'.mono fun j hj => ⟨fun _ => k', fun _ => hj⟩
  · have k' : ∀ᶠ j in atTop, ¬ P1514.val (p.finite j ω) (p.scale j) m (mosaicRequests h) n u ≤
        P1514.val (p.finite j ω) (p.scale j) m (mosaicRequests h) n w := by
      filter_upwards [k, E.eq, E'.eq] with j a b c; rw [b, c]; exact not_le.2 a
    exact k'.mono fun j hj => ⟨fun h => (hj h).elim, fun h => by
      obtain ⟨i, h1, h2⟩ := (h.and k').exists
      exact (h2 h1).elim⟩

/-- **At a typical sample admissibility is eventually constant.** -/
theorem admissible_ev (H : Typ p ω m h) (hA : ∃ᶠ j in atTop, finiteMosaicAdmissible (p.finite j ω) (p.scale j) h m) :
    ∀ᶠ j in atTop, finiteMosaicAdmissible (p.finite j ω) (p.scale j) h m := by
  obtain ⟨R, hR⟩ := same_ev H
  obtain ⟨x, h1, h2, h3⟩ := (hA.and_eventually ((sit_ev H).and hR)).exists
  filter_upwards [sit_ev H, hR, (T_atTop H.base.scale).eventually_gt_atTop 0] with y k1 k2 k3
  exact admissible_of h1 h2 k1 (fun n hn u w hu hw => (h3 n hn u hu w hw).trans (k2 n hn u hu w hw).symm) k3

end CriticalFK.P1514
#print axioms CriticalFK.P1514.admissible_ev
