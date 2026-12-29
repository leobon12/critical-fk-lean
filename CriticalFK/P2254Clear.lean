import CriticalFK.P1647Last
import CriticalFK.P1680

/-! P2254, for `P2180.Gap1`: integer readings which are at most 0 or of the order of the scale (`Clear`), and the relations between the readings of a caller
which can not hold: the source, the target and the least lengths of a caller are not near a number which was fixed before (`src_near`, `tgt_near`, `low_near`). -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2254
open I01 S08 P799 P965 P1153 P1374 P1645 P1647 P1680 S48
open P1644 (Set3 num mn cut_all low_mn mn_limit no_less)

/-- From some size on at most 0, or of the order of the scale. -/
def Clear (P : ℕ → ℝ) (y : ℕ → ℤ) : Prop := (∀ᶠ j in atTop, y j ≤ 0) ∨ ∃ c : ℝ, 0 < c ∧ Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 c)

section clear
variable {P : ℕ → ℝ} {y y' : ℕ → ℤ}

theorem Clear.congr (h : Clear P y) (e : ∀ᶠ j in atTop, y j = y' j) : Clear P y' := by
  rcases h with h | ⟨c, hc, h⟩
  · exact .inl (by filter_upwards [h, e] with j a b; omega)
  · exact .inr ⟨c, hc, h.congr' (e.mono fun j hj => by simp only [hj])⟩

theorem Clear.min (hP : Tendsto P atTop atTop) (h : Clear P y) (h' : Clear P y') : Clear P fun j => min (y j) (y' j) := by
  rcases h with h | ⟨c, hc, h⟩
  · exact .inl (h.mono fun j hj => (min_le_left _ _).trans hj)
  rcases h' with h' | ⟨c', hc', h'⟩
  · exact .inl (h'.mono fun j hj => (min_le_right _ _).trans hj)
  refine .inr ⟨_, lt_min hc hc', (h.min h').congr' ((hP.eventually_gt_atTop 0).mono fun j hj => ?_)⟩
  rw [min_div_div_right hj.le]; push_cast; rfl

theorem Clear.subc (hP : Tendsto P atTop atTop) (h : Clear P y) {a : ℤ} (ha : 0 ≤ a) : Clear P fun j => y j - a := by
  rcases h with h | ⟨c, hc, h⟩
  · exact .inl (h.mono fun j hj => by dsimp only; omega)
  · refine .inr ⟨c, hc, ?_⟩
    have := h.sub ((tendsto_const_nhds (x := (a : ℝ))).div_atTop hP)
    rw [sub_zero] at this
    exact this.congr fun j => by push_cast; ring

/-- A bounded change does not matter if the reading is of the order of the scale. -/
theorem Clear.addc (hP : Tendsto P atTop atTop) {c : ℝ} (hc : 0 < c) (h : Tendsto (fun j => (y j : ℝ) / P j) atTop (𝓝 c)) (a : ℤ) : Clear P fun j => y j + a := by
  refine .inr ⟨c, hc, ?_⟩
  have := h.add ((tendsto_const_nhds (x := (a : ℝ))).div_atTop hP)
  rw [add_zero] at this
  exact this.congr fun j => by push_cast; ring

theorem Clear.of_tame (hP : Tendsto P atTop atTop) (h : Tame P y) (h0 : ∀ c : ℤ, (∀ᶠ j in atTop, y j = c) → c ≤ 0) : Clear P y := by
  rcases h with ⟨c, h⟩ | ⟨c, hc, h⟩
  · exact .inl (h.mono fun j hj => hj ▸ h0 c h)
  rcases lt_or_gt_of_ne hc with k | k
  · refine .inl ?_
    filter_upwards [h.eventually (gt_mem_nhds k), hP.eventually_gt_atTop 0] with j h1 h2
    have := (div_lt_iff₀ h2).1 h1
    rw [zero_mul] at this
    exact_mod_cast this.le
  · exact .inr ⟨c, k, h⟩

theorem Clear.of_not (hP : Tendsto P atTop atTop) (h : Tame P y) (h0 : ¬ Fixed y) : Clear P y := .of_tame hP h fun c hc => (h0 ⟨c, hc⟩).elim

theorem Clear.len (hP : Tendsto P atTop atTop) (h : Clear P y) : (∀ᶠ j in atTop, y j ≤ 0) ∨ ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, δ * P j ≤ y j := by
  refine h.imp id fun ⟨c, hc, h⟩ => ⟨c / 2, by positivity, ?_⟩
  filter_upwards [h.eventually (lt_mem_nhds (half_lt_self hc)), hP.eventually_gt_atTop 0] with j h1 h2
  exact ((lt_div_iff₀ h2).1 h1).le
end clear

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n n₁ : S12.Address} {h : ℕ}

/-- The readings at the caller `n` without ring cuts. -/
abbrev K0 (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (y : ℕ → ℤ) : Prop := Seen false (fun j => p.finite j ω) p.scale h m n y

/-- The least length of the side `s` between two cuts. -/
abbrev lw (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (s : F14.Side) (t u : MosaicTime) (j : ℕ) : ℤ :=
  lowAt (fun j => p.finite j ω) p.scale h m n t u s j

/-- Two cuts in the right order. -/
structure Wn (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (n : S12.Address) (t u : MosaicTime) : Prop where
  fst : IsCut h n t
  lst : IsCut h n u
  le : ∀ᶠ j in atTop, stp p ω h m n t j ≤ stp p ω h m n u j

theorem Wn.one {t : MosaicTime} (ht : IsCut h n t) : Wn p ω h m n t t := ⟨ht, ht, .of_forall fun _ => le_rfl⟩

/-- What is used of one sample and one choice of marks. -/
structure Gen (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop where
  env : Env p ω h m
  site : Site p ω h m
  tame : ∀ n y, K0 p ω h m n y → Tame p.scale y
  pos : ∀ n s t u, Here p ω n → Wn p ω h m n t u → ∃ c : ℝ, 0 < c ∧ Tendsto (fun j => (lw p ω h m n s t u j : ℝ) / p.scale j) atTop (𝓝 c)
  eqv : ∀ n s t u t' u', Here p ω n → Wn p ω h m n t u → Wn p ω h m n t' u' → ∀ c : ℝ, Tendsto (fun j => (lw p ω h m n s t u j : ℝ) / p.scale j) atTop (𝓝 c) →
    Tendsto (fun j => (lw p ω h m n s t' u' j : ℝ) / p.scale j) atTop (𝓝 c) → ∀ᶠ j in atTop, lw p ω h m n s t u j = lw p ω h m n s t' u' j

/-- A window of cuts is a window of the limit path. -/
theorem win_of (S : Set3 p ω m) (hadm : eventuallyAdmissible p ω h m) {a v} (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) (hc : Here p ω n)
    {t u : MosaicTime} (W : Wn p ω h m n t u) (s : F14.Side) :
    ∃ f f' x y, P1644.Win p ω a v f f' x y ∧ ∀ᶠ j in atTop, lw p ω h m n s t u j = mn p ω a f f' (num s) j := by
  have hV := hadm.mono fun j hj => hj.2.1
  obtain ⟨f, x, C, e⟩ := cut_all S hv hf hc hV W.fst
  obtain ⟨f', y, C', e'⟩ := cut_all S hv hf hc hV W.lst
  refine ⟨f, f', x, y, ⟨C, C', ?_⟩, ?_⟩
  · filter_upwards [W.le, e, e'] with j h1 h2 h3
    rw [stp, stp, h2.1, h3.1] at h1; exact h1
  · filter_upwards [hc, hf, e, e'] with j ⟨c, r0⟩ r r1 r2
    simp only [lw, lowAt, r1.1, r2.1]
    rw [low_mn r0 r r2.2 s]

/-- **Almost every sample and choice of marks is generic.** -/
theorem gen_ae (hT : S48.TreeExists) (hF : S48.FanTheorem) (hp : Extraction p) (hm : HasMosaicLimits p) (h : ℕ) :
    ∀ᵐ z ∂p.law.prod mosaicMarkLaw, eventuallyAdmissible p z.1 h z.2 → Gen p z.1 h z.2 := by
  have hL := P1674.Gap1_of hT hF
  have hE := P1645.equal_of hT hF hL
  have hG := P1677.Gap4_of P1676.Gap3_of P1675.Gap2_of
  have hC := P1679.Gap6_of hT hF P1678.Gap5_of
  have hM := P1675.Gap2_of
  filter_upwards [P1644.set3_ae hT hF hp hm, setting_ae hT hF (tame_of hT hF (P1681.Gap8_of hT hF)) hp hm h, TopsFixed_of hT hF Ω p hp hm h,
    site_ae hT hF hL hE hG hC hM hp hm h, P1680.Gap7_of hT hF hL hE hG hC hM Ω p hp hm h] with z S h1 h2 h3 h4 ha
  have g := S.ready.base
  refine ⟨⟨h1 ha, ha, h2 ha⟩, h3 ha, h4 ha, fun n s t u hn W => ?_, fun n s t u t' u' hn W W' c l l' => ?_⟩
  · obtain ⟨a, v, hv, hf⟩ := follow g n hn
    obtain ⟨f, f', x, y, w, e⟩ := win_of S ha hv hf hn W s
    obtain ⟨c, hc, h5⟩ := mn_limit g hv (S.fine a v hv) w (num s)
    exact ⟨c, hc, h5.congr' (e.mono fun j hj => by simp only [hj, Int.cast_natCast])⟩
  · obtain ⟨a, v, hv, hf⟩ := follow g n hn
    obtain ⟨f, f', x, y, w, e⟩ := win_of S ha hv hf hn W s
    obtain ⟨f₂, f₂', x₂, y₂, w₂, e₂⟩ := win_of S ha hv hf hn W' s
    have k : Tendsto (fun j => (mn p z.1 a f f' (num s) j : ℝ) / p.scale j) atTop (𝓝 c) := l.congr' (e.mono fun j hj => by simp only [hj, Int.cast_natCast])
    have k₂ : Tendsto (fun j => (mn p z.1 a f₂ f₂' (num s) j : ℝ) / p.scale j) atTop (𝓝 c) := l'.congr' (e₂.mono fun j hj => by simp only [hj, Int.cast_natCast])
    filter_upwards [e, e₂, not_frequently.1 (no_less g hv (S.fine a v hv) w w₂ (num s) k k₂), not_frequently.1 (no_less g hv (S.fine a v hv) w₂ w (num s) k₂ k)] with j q1 q2 q3 q4
    rw [q1, q2]; omega

section
variable (E : Gen p ω h m)
include E

theorem Gen.scale : Tendsto p.scale atTop atTop := E.site.ready.base.scale

/-- Least lengths of one side of one caller. -/
theorem lows_clear (hn : Here p ω n) {s : F14.Side} {t u t' u' : MosaicTime} (W : Wn p ω h m n t u) (W' : Wn p ω h m n t' u') :
    Clear p.scale fun j => lw p ω h m n s t u j - lw p ω h m n s t' u' j := by
  refine .of_tame E.scale (E.tame n _ ((Seen.low W.fst W.lst).sub (.low W'.fst W'.lst))) fun c hc => ?_
  obtain ⟨a, -, ha⟩ := E.pos n s t u hn W
  obtain ⟨b, -, hb⟩ := E.pos n s t' u' hn W'
  have h1 := (ha.sub hb).congr' (f₂ := fun j => (c : ℝ) / p.scale j) (by
    filter_upwards [hc] with j hj
    rw [← hj]; push_cast; ring)
  have h2 := tendsto_nhds_unique h1 (tendsto_const_nhds.div_atTop E.scale)
  obtain rfl : a = b := by linarith
  obtain ⟨j, h3, h4⟩ := ((E.eqv n s t u t' u' hn W W' a ha hb).and hc).exists
  omega

/-- A relation which holds at the finite sizes has no source, and its least lengths cancel. -/
theorem no_rel (hn : Here p ω n) {y y' c f} (Q : Parts p ω h m n y c f y') (h0 : Fixed y) :
    (f = 0 ∨ ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) ∧ ∃ (v : S12.PrimaryNode) (d : ℤ),
      (∀ s t u, Wn p ω h m n t u → 0 < limLow h m (path v) s t u ∧ Tendsto (fun j => (lw p ω h m n s t u j : ℝ) / p.scale j) atTop (𝓝 (limLow h m (path v) s t u))) ∧
      Cancels (fun k => (c.get k).2.1) (fun k => (c.get k).1) (fun k => limLow h m (path v) (c.get k).2.1 (c.get k).2.2.1 (c.get k).2.2.2) (fun s => sideVal (path v) s 0) d := by
  have S := E.site
  obtain ⟨a, v, -, hf⟩ := follow S.ready.base n hn
  rw [← P661.sideAddress_sideOf a] at hf
  generalize (P661.sideOf a).1 = s at hf
  generalize (P661.sideOf a).2 = b at hf
  obtain ⟨v, hv, hg⟩ := P964.present S.ready.conv.good (sideAddress s b)
  obtain ⟨C, h1, h2⟩ := rest_code S (fun b' _ => has_code S s _ b' rfl) hf Q
  obtain ⟨f', h4, h3⟩ := level_lim S hv hf Q
  have lim := (h3.add h2).congr' (f₂ := fun j => (y j : ℝ) / p.scale j) (Q.eq.mono fun j hj => by simp only [hj]; push_cast; ring)
  have h0 := tendsto_nhds_unique lim (fixed_limit E.scale h0)
  obtain ⟨e1, e2⟩ := pathAt_eq hv
  have hl : 0 < tot (path v) 0 := hg.start
  have L := S.elim s b (c, f') C h1
  rw [e1, e2] at L
  obtain ⟨hf0, d, h5, h6⟩ := L hl (fun k => ⟨(S.lows n _ v hv hf).1 _ (Q.cuts _ (List.get_mem c k)).1, (S.lows n _ v hv hf).1 _ (Q.cuts _ (List.get_mem c k)).2⟩)
    (by rw [e1] at h0; exact h0)
  refine ⟨?_, v, d, fun s t u W => ?_, h6⟩
  · by_cases hf : f = 0
    · exact .inl hf
    · refine .inr (h4.mono fun j hj => ?_)
      have hf0 : f' = 0 := hf0
      rw [hf0, zero_mul] at hj
      exact (mul_eq_zero.1 hj).resolve_left hf
  · have k := (S.lows n _ v hv hf).2 s t u W.fst W.lst
    obtain ⟨c, hc, k'⟩ := E.pos n s t u hn W
    exact ⟨tendsto_nhds_unique k' k ▸ hc, k⟩

/-- **The source is 0 or not near a number which was fixed before.** -/
theorem src_near (H : Parent p ω h m n₁ n) {A : ℕ → ℤ} (hA : K0 p ω h m n₁ A) (h0 : Fixed fun j => sourceAt (p.finite j ω) n - A j) :
    ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0 := by
  have Q : Parts p ω h m n (fun j => sourceAt (p.finite j ω) n - A j) [] 1 fun j => - A j :=
    ⟨by simp, .of_forall fun j => by simp [lowsAt]; ring, .inr ⟨n₁, H, ((Seen.const n₁ 0).sub hA).congr (.of_forall fun j => by ring)⟩⟩
  exact (no_rel E H.here.2 Q h0).1.resolve_left one_ne_zero

/-- The target from the source and the left side. -/
theorem tgt_eq (hn : Here p ω n) : ∃ q : ℤ, ∀ᶠ j in atTop,
    targetAt (p.finite j ω) n = sourceAt (p.finite j ω) n + lw p ω h m n .left .start .start j + 1 - q * rimLen (p.finite j ω) n := by
  have hR : K0 p ω h m n fun j => rimLen (p.finite j ω) n :=
    (((Seen.side n .left).add (Seen.side n .right)).addc 2).congr ((rim_ev E.site.ready hn).mono fun j hj => hj.1.symm)
  obtain ⟨l, hl, hlim⟩ := rim_limit E.site.ready hn
  have hz : K0 p ω h m n fun j => sourceAt (p.finite j ω) n + sideLen (p.finite j ω) n 0 .left + 1 := ((Seen.source n).add (Seen.side n .left)).addc 1
  obtain ⟨q, hq⟩ := emod_fixed E.scale hl hlim fun q => E.tame n _ (hz.sub (hR.zsmul q))
  refine ⟨q, ?_⟩
  filter_upwards [hq, rim_ev E.site.ready hn] with j h1 h2
  simp only [lw, start_side]
  rw [h2.2, h1]

/-- **The target is not near a number which was fixed before.** -/
theorem tgt_near (H : Parent p ω h m n₁ n) {A : ℕ → ℤ} (hA : K0 p ω h m n₁ A) : ¬ Fixed fun j => targetAt (p.finite j ω) n - A j := by
  intro h0
  have hn := H.here.2
  obtain ⟨q, hq⟩ := tgt_eq E hn
  have Q : Parts p ω h m n (fun j => targetAt (p.finite j ω) n - A j) [(1, .left, .start, .start)] 1 fun j => 1 - q * rimLen (p.finite j ω) n - A j := by
    refine ⟨by simp [IsCut.start], hq.mono fun j hj => ?_, .inr ⟨n₁, H, (((Seen.const n₁ 1).sub ((H.rim E.site.ready).zsmul q)).sub hA)⟩⟩
    dsimp only
    rw [hj]; simp [lowsAt]; ring
  obtain ⟨-, v, d, hs, hc⟩ := no_rel E hn Q h0
  have p0 := fun s => (hs s .start .start (.one .start)).1
  simp only [start_low] at p0
  have h1 := hc .left _ (p0 .left).ne'
  have h2 := hc .right _ (p0 .right).ne'
  simp [start_low] at h1 h2
  omega

/-- **A least length of a side is the starting length of this side, or not near a number which was fixed before**, also after the target is added. -/
theorem low_near (H : Parent p ω h m n₁ n) {A : ℕ → ℤ} (hA : K0 p ω h m n₁ A) {s : F14.Side} {t u : MosaicTime} (W : Wn p ω h m n t u) (ρ : ℤ)
    (h0 : Fixed fun j => lw p ω h m n s t u j + ρ * targetAt (p.finite j ω) n - A j) : ∀ᶠ j in atTop, lw p ω h m n s t u j = lw p ω h m n s .start .start j := by
  have hn := H.here.2
  obtain ⟨q, hq⟩ := tgt_eq E hn
  have Q : Parts p ω h m n (fun j => lw p ω h m n s t u j + ρ * targetAt (p.finite j ω) n - A j) [(1, s, t, u), (ρ, .left, .start, .start)] ρ
      fun j => ρ - ρ * q * rimLen (p.finite j ω) n - A j := by
    refine ⟨by simp [IsCut.start, W.fst, W.lst], hq.mono fun j hj => ?_, .inr ⟨n₁, H, (((Seen.const n₁ ρ).sub ((H.rim E.site.ready).zsmul (ρ * q))).sub hA)⟩⟩
    dsimp only
    rw [hj]; simp [lowsAt]; ring
  obtain ⟨-, v, d, hs, hc⟩ := no_rel E hn Q h0
  by_cases he : limLow h m (path v) s t u = limLow h m (path v) s .start .start
  · exact E.eqv n s t u .start .start hn W (.one .start) _ (hs s t u W).2 (he ▸ (hs s .start .start (.one .start)).2)
  · exfalso
    have h1 := hc s _ (hs s t u W).1.ne'
    rw [start_low] at he
    have h2 : ¬ (F14.Side.left = s ∧ sideVal (path v) .left 0 = limLow h m (path v) s t u) := by rintro ⟨rfl, h⟩; exact he h.symm
    rw [Finset.sum_filter, ite_eq_right he] at h1
    simp only [List.length_cons, List.length_nil, Nat.reduceAdd, Fin.sum_univ_two] at h1
    simp [start_low, h2] at h1
end

end CriticalFK.P2254
