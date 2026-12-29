import CriticalFK.P1680Line
import CriticalFK.P1680Elim
import CriticalFK.P1645Plan
import CriticalFK.P964

/-! P1680: **`P1645.Gap7`**: all readings without ring cuts are tame. Induction over the length of the limit address of the caller. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1680
open I01 S08 P965 P1153 P1374 P1513 P1645 S48

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}

/-- What holds at one good sample and one good choice of marks. -/
structure Site (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop where
  ready : Ready p ω m
  adm : eventuallyAdmissible p ω h m
  keyed : ∀ A, P964.Keyed (P964.limT (p.limit ω) A)
  lows : ∀ n a v, (p.limit ω).tree a = .inr v → P873.Follows p ω n a →
    (∀ t, IsCut h n t → GoodSpec (path v) (specOf (mosaicRequests h) m t)) ∧
    ∀ s t u, IsCut h n t → IsCut h n u →
      Tendsto (fun j => (lowAt (fun j => p.finite j ω) p.scale h m n t u s j : ℝ) / p.scale j) atTop (𝓝 (limLow h m (path v) s t u))
  same : ∀ n a v, (p.limit ω).tree a = .inr v → P873.Follows p ω n a → ∀ s t u, IsCut h n t → IsCut h n u →
    (limLow h m (path v) s t u = 0 → Fixed (lowAt (fun j => p.finite j ω) p.scale h m n t u s)) ∧
    ∀ t' u', IsCut h n t' → IsCut h n u' → limLow h m (path v) s t u = limLow h m (path v) s t' u' →
      Fixed fun j => lowAt (fun j => p.finite j ω) p.scale h m n t u s j - lowAt (fun j => p.finite j ω) p.scale h m n t' u' s j
  elim : ∀ (s : Bool) (b : List ℕ) (c : Lv) (C : List (ℕ × Lv)), (∀ q ∈ C, q.1 < b.length) →
    Elim h m (pathAt (p.limit ω) (sideAddress s b)) ((p.limit ω).sources (Encodable.encode (sideAddress s b))) ((p.limit ω).perimeter (sideAddress s b))
      (val h m (pathOf (p.limit ω) s b) (srcOf (p.limit ω) s b) C) c

theorem start_low (w : S12.SidePath) (s : F14.Side) : limLow h m w s .start .start = sideVal w s 0 := by
  have : lowSet w s ((0 : ℝ≥0), true) ((0 : ℝ≥0), true) = {sideVal w s 0} := by
    ext x
    simp only [lowSet, mem_union, mem_ofPred_eq, mem_singleton_iff]
    constructor
    · rintro (⟨r, h1, h2, -, rfl⟩ | ⟨h1, -⟩)
      · rw [le_antisymm h2 h1]
      · cases h1
    · rintro rfl
      exact .inl ⟨0, le_rfl, le_rfl, by simp, rfl⟩
  change sInf (lowSet w s ((0 : ℝ≥0), true) ((0 : ℝ≥0), true)) = _
  rw [this, csInf_singleton]

theorem start_side (s : F14.Side) (j : ℕ) : lowAt (fun j => p.finite j ω) p.scale h m n .start .start s j = sideLen (p.finite j ω) n 0 s := by
  simp only [lowAt]; rw [low_self]; rfl

variable {a : S12.Address} {v : S12.PrimaryNode}

theorem here_of (S : Site p ω h m) (hf : P873.Follows p ω n a) : Here p ω n := by
  filter_upwards [hf, S.ready.conv.caller a] with j h1 ⟨c, hc, _⟩ using ⟨c, h1.trans hc⟩

theorem rim_lim (S : Site p ω h m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) :
    Tendsto (fun j => (rimLen (p.finite j ω) n : ℝ) / p.scale j) atTop (𝓝 (tot (path v) 0)) := by
  have h1 := fun s => (S.lows n a v hv hf).2 s .start .start .start .start
  have h2 := ((h1 .left).add (h1 .right)).add (tendsto_const_nhds (x := (2 : ℝ)).div_atTop S.ready.base.scale)
  rw [start_low, start_low, add_zero] at h2
  refine h2.congr' ((rim_ev S.ready (here_of S hf)).mono fun j hj => ?_)
  simp only [start_side]
  rw [hj.1]; push_cast; ring

/-- The source is 0, or its limit is the source number times the length. -/
theorem source_lim (S : Site p ω h m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) :
    (∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) ∨
      Tendsto (fun j => (sourceAt (p.finite j ω) n : ℝ) / p.scale j) atTop (𝓝 ((p.limit ω).sources (Encodable.encode a) * tot (path v) 0)) := by
  have C := S.ready.conv
  have hfr := P964.fresh_fin C (S.keyed a)
  by_cases h0 : (P964.limT (p.limit ω) a).1 = 0
  · left
    filter_upwards [hf, hfr, C.caller a] with j h1 h2 ⟨c, hc, _⟩
    rw [hc] at h2
    simp only [Option.map_some, h0, ne_eq, not_true_eq_false, decide_false, Option.some.injEq] at h2
    rw [sourceAt_eq (h1.trans hc)]
    rcases (P964.clear_mosaic n (h1.trans hc)).shape with ⟨h3, -⟩ | ⟨h3, h4⟩
    · rw [h2] at h3; cases h3
    · first | exact_mod_cast h3 | exact_mod_cast h4
  · right
    have l1 : Tendsto (fun j => (P964.finT (p.finite j ω) a).1) atTop (𝓝 (P964.limT (p.limit ω) a).1) := (continuous_fst.tendsto _).comp (C.fin a)
    have l2 : Tendsto (fun j => (P964.finT (p.finite j ω) a).2.1) atTop (𝓝 (P964.limT (p.limit ω) a).2.1) :=
      ((continuous_fst.comp continuous_snd).tendsto _).comp (C.fin a)
    have e0 : (P964.limT (p.limit ω) a).1 = (p.limit ω).sources (Encodable.encode a) := by
      refine tendsto_nhds_unique l1 (Tendsto.congr' ?_ l2)
      filter_upwards [hfr, P964.fin_val C a] with j h2 ⟨c, hc, h3, h4⟩
      rw [hc] at h2
      simp only [Option.map_some, ne_eq, h0, not_false_eq_true, decide_true, Option.some.injEq] at h2
      rw [h4, P964.valT_source h3, ite_eq_left h2]
    have hR := rim_lim S hv hf
    have hpos : 0 < tot (path v) 0 := by
      obtain ⟨v', hv', hg⟩ := P964.present C.good a
      cases hv.symm.trans hv'
      exact hg.start
    have l3 : Tendsto (fun j => 1 / (rimLen (p.finite j ω) n : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (top_of S.ready.base.scale hpos hR)
    have l4 : Tendsto (fun j => (sourceAt (p.finite j ω) n : ℝ) / rimLen (p.finite j ω) n - (P964.finT (p.finite j ω) a).1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ l3
      filter_upwards [hf, P964.fin_val C a, P964.fin_seed C (S.keyed a)] with j h1 ⟨c, hc, h3, h4⟩ h5
      rw [h4] at h5
      have h6 := P964.source_near (P964.clear_mosaic n (h1.trans hc)) h3 h5
      rw [Real.norm_eq_abs, sourceAt_eq (h1.trans hc), rimLen_eq (h1.trans hc), h4, Int.cast_natCast, Int.cast_natCast]
      exact h6
    have l5 := (l4.add l1).mul hR
    rw [zero_add, e0] at l5
    refine l5.congr' ?_
    filter_upwards [(top_of S.ready.base.scale hpos hR).eventually_gt_atTop 0] with j hj
    rw [sub_add_cancel, div_mul_div_comm, mul_comm (rimLen _ _ : ℝ), mul_div_mul_right _ _ hj.ne']

theorem lows_lim (S : Site p ω h m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) (c : List (ℤ × F14.Side × MosaicTime × MosaicTime))
    (hc : ∀ q ∈ c, IsCut h n q.2.2.1 ∧ IsCut h n q.2.2.2) :
    Tendsto (fun j => (lowsAt p ω h m n c j : ℝ) / p.scale j) atTop (𝓝 (lowSum h m (path v) c)) := by
  induction c with
  | nil => simp [lowsAt, lowSum]
  | cons q c ih =>
    obtain ⟨h1, h2⟩ := hc q List.mem_cons_self
    have h3 := ((((S.lows n a v hv hf).2 q.2.1 _ _ h1 h2).const_mul (q.1 : ℝ)).add (ih fun q hq => hc q (List.mem_cons_of_mem _ hq)))
    simp only [lowsAt, lowSum, List.map_cons, List.sum_cons] at h3 ⊢
    refine h3.congr fun j => ?_
    push_cast; ring

theorem pathAt_eq (hv : (p.limit ω).tree a = .inr v) : pathAt (p.limit ω) a = path v ∧ (p.limit ω).perimeter a = tot (path v) 0 := by
  refine ⟨by unfold pathAt; rw [hv]; rfl, ?_⟩
  unfold PrimaryLimit.perimeter PrimaryLimit.node
  rw [hv]; rfl

/-- The part of one caller has a limit; the coefficient of a source which is 0 is dropped. -/
theorem level_lim (S : Site p ω h m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {y y' c f} (P : Parts p ω h m n y c f y') :
    ∃ f' : ℤ, (∀ᶠ j in atTop, f * sourceAt (p.finite j ω) n = f' * sourceAt (p.finite j ω) n) ∧
      Tendsto (fun j => ((lowsAt p ω h m n c j + f * sourceAt (p.finite j ω) n : ℤ) : ℝ) / p.scale j) atTop
        (𝓝 (lvVal h m (pathAt (p.limit ω) a) ((p.limit ω).sources (Encodable.encode a)) (c, f'))) := by
  have h1 := lows_lim S hv hf c P.cuts
  rw [(pathAt_eq hv).1]
  rcases source_lim S hv hf with h2 | h2
  · refine ⟨0, h2.mono fun j hj => by simp [hj], ?_⟩
    refine (h1.congr' (h2.mono fun j hj => by simp [hj])).trans_eq ?_
    simp [lvVal]
  · refine ⟨f, .of_forall fun _ => rfl, ?_⟩
    refine ((h1.add (h2.const_mul (f : ℝ))).congr fun j => by push_cast; ring).trans_eq ?_
    simp only [lvVal, mul_assoc]

/-- Every reading has a limit, which is the value of a code. -/
def HasCode (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) (s : Bool) (b : List ℕ) : Prop :=
  ∀ n y, P873.Follows p ω n (sideAddress s b) → Seen false (fun j => p.finite j ω) p.scale h m n y → ∃ C : List (ℕ × Lv), (∀ q ∈ C, q.1 ≤ b.length) ∧
    Tendsto (fun j => (y j : ℝ) / p.scale j) atTop (𝓝 (val h m (pathOf (p.limit ω) s b) (srcOf (p.limit ω) s b) C))

theorem rest_code (S : Site p ω h m) {s : Bool} {b : List ℕ} (ih : ∀ b' : List ℕ, b'.length < b.length → HasCode p ω h m s b')
    (hf : P873.Follows p ω n (sideAddress s b)) {y y' c f} (P : Parts p ω h m n y c f y') : ∃ C : List (ℕ × Lv), (∀ q ∈ C, q.1 < b.length) ∧
      Tendsto (fun j => (y' j : ℝ) / p.scale j) atTop (𝓝 (val h m (pathOf (p.limit ω) s b) (srcOf (p.limit ω) s b) C)) := by
  rcases P.rest with h1 | ⟨n₁, H, hs⟩
  · exact ⟨[], by simp, by simpa [val] using fixed_limit S.ready.base.scale h1⟩
  · obtain ⟨b', i, rfl, hf'⟩ := H.kid_side S.ready hf
    obtain ⟨C, h2, h3⟩ := ih b' (by simp) n₁ y' hf' hs
    refine ⟨C, fun q hq => by have := h2 q hq; simp only [List.length_append, List.length_singleton]; omega, h3.trans_eq ?_⟩
    rw [val_congr fun q hq => ?_]
    simp only [pathOf, srcOf, List.take_append_of_le_length (h2 q hq), and_self]

theorem has_code (S : Site p ω h m) (s : Bool) : ∀ (N : ℕ) (b : List ℕ), b.length = N → HasCode p ω h m s b := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rintro b rfl n y hf hy
    obtain ⟨c, f, y', P⟩ := parts_of S.ready S.adm rfl hy
    obtain ⟨v, hv, -⟩ := P964.present S.ready.conv.good (sideAddress s b)
    obtain ⟨C, h1, h2⟩ := rest_code S (fun b' hb => ih _ hb b' rfl) hf P
    obtain ⟨f', -, h3⟩ := level_lim S hv hf P
    refine ⟨(b.length, (c, f')) :: C, fun q hq => ?_, ?_⟩
    · rcases List.mem_cons.1 hq with rfl | hq
      · exact le_rfl
      · exact (h1 q hq).le
    · refine ((h3.add h2).congr' (P.eq.mono fun j hj => ?_)).trans_eq ?_
      · simp only [hj]; push_cast; ring
      · simp only [val, List.map_cons, List.sum_cons, pathOf, srcOf, List.take_length]

/-- After the elimination the side minima are `d` times the length of the rim, up to a constant. -/
theorem lows_fixed (S : Site p ω h m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) {c : List (ℤ × F14.Side × MosaicTime × MosaicTime)}
    (hc : ∀ q ∈ c, IsCut h n q.2.2.1 ∧ IsCut h n q.2.2.2) {d : ℤ}
    (H : Cancels (fun k => (c.get k).2.1) (fun k => (c.get k).1) (fun k => limLow h m (path v) (c.get k).2.1 (c.get k).2.2.1 (c.get k).2.2.2)
      (fun s => sideVal (path v) s 0) d) : Fixed fun j => lowsAt p ω h m n c j - d * rimLen (p.finite j ω) n := by
  have cut := fun k : Fin c.length => hc _ (List.get_mem c k)
  have two : ∀ {s s' t u t' u'}, s = s' → IsCut h n t → IsCut h n u → IsCut h n t' → IsCut h n u' →
      limLow h m (path v) s t u = limLow h m (path v) s' t' u' →
      Fixed fun j => lowAt (fun j => p.finite j ω) p.scale h m n t u s j - lowAt (fun j => p.finite j ω) p.scale h m n t' u' s' j := by
    rintro s _ t u t' u' rfl q1 q2 q3 q4 q5
    exact (S.same n a v hv hf s t u q1 q2).2 t' u' q3 q4 q5
  obtain ⟨A, hA⟩ := cancel_fixed H (fun k => lowAt (fun j => p.finite j ω) p.scale h m n (c.get k).2.2.1 (c.get k).2.2.2 (c.get k).2.1)
    (fun s => lowAt (fun j => p.finite j ω) p.scale h m n .start .start s)
    (fun k hk => (S.same n a v hv hf _ _ _ (cut k).1 (cut k).2).1 hk)
    (fun k k' e1 e2 => two e1 (cut k).1 (cut k).2 (cut k').1 (cut k').2 e2)
    (fun k e => two rfl (cut k).1 (cut k).2 .start .start (e.trans (start_low _ _).symm))
    (fun s e => (S.same n a v hv hf s _ _ .start .start).1 ((start_low _ _).trans e))
  refine ⟨A - 2 * d, ?_⟩
  filter_upwards [hA, rim_ev S.ready (here_of S hf)] with j h1 h2
  have e1 : lowsAt p ω h m n c j = ∑ k : Fin c.length, (c.get k).1 *
      lowAt (fun j => p.finite j ω) p.scale h m n (c.get k).2.2.1 (c.get k).2.2.2 (c.get k).2.1 j := by
    unfold lowsAt
    rw [← Fin.sum_univ_fun_getElem]; rfl
  rw [start_side, start_side, ← e1] at h1
  rw [h2.1, ← h1]; ring

/-- **All readings are tame at a good sample.** -/
theorem tame_of (S : Site p ω h m) (s : Bool) : ∀ (N : ℕ) (b : List ℕ), b.length = N → ∀ n y, P873.Follows p ω n (sideAddress s b) →
    Seen false (fun j => p.finite j ω) p.scale h m n y → Tame p.scale y := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    rintro b rfl n y hf hy
    obtain ⟨c, f, y', P⟩ := parts_of S.ready S.adm rfl hy
    obtain ⟨v, hv, hg⟩ := P964.present S.ready.conv.good (sideAddress s b)
    obtain ⟨C, h1, h2⟩ := rest_code S (fun b' _ => has_code S s _ b' rfl) hf P
    obtain ⟨f', h4, h3⟩ := level_lim S hv hf P
    have lim := (h3.add h2).congr' (f₂ := fun j => (y j : ℝ) / p.scale j) (P.eq.mono fun j hj => by simp only [hj]; push_cast; ring)
    by_cases h0 : lvVal h m (pathAt (p.limit ω) (sideAddress s b)) ((p.limit ω).sources (Encodable.encode (sideAddress s b))) (c, f') +
        val h m (pathOf (p.limit ω) s b) (srcOf (p.limit ω) s b) C = 0
    swap
    · exact .inr ⟨_, h0, lim⟩
    obtain ⟨e1, e2⟩ := pathAt_eq hv
    have hl : 0 < tot (path v) 0 := hg.start
    have E := S.elim s b (c, f') C h1
    rw [e1, e2] at E
    obtain ⟨hf0, d, h5, h6⟩ := E hl (fun k => ⟨(S.lows n _ v hv hf).1 _ (P.cuts _ (List.get_mem c k)).1, (S.lows n _ v hv hf).1 _ (P.cuts _ (List.get_mem c k)).2⟩)
      (by rw [e1] at h0; exact h0)
    obtain ⟨A, hA⟩ := lows_fixed S hv hf P.cuts h6
    have hy' : y =ᶠ[atTop] fun j => d * rimLen (p.finite j ω) n + y' j + A := by
      filter_upwards [P.eq, h4, hA] with j q1 q2 q3
      have hf0 : f' = 0 := hf0
      rw [q1, q2, hf0, ← q3]; ring
    rcases P.rest with ⟨B, hB⟩ | ⟨n₁, H, hs⟩
    · have h7 := tendsto_nhds_unique h2 (fixed_limit S.ready.base.scale ⟨B, hB⟩)
      rw [h7, neg_zero] at h5
      have hd : d = 0 := by exact_mod_cast (mul_eq_zero.1 h5.symm).resolve_right hl.ne'
      exact .inl ⟨B + A, by filter_upwards [hy', hB] with j q1 q2; rw [q1, q2, hd]; ring⟩
    · obtain ⟨b', i, rfl, hf'⟩ := H.kid_side S.ready hf
      exact ih _ (by simp) b' rfl n₁ y hf' ((((H.rim S.ready).zsmul d).add hs).addc A |>.congr hy'.symm)

theorem site_ae (hT : S48.TreeExists) (hF : S48.FanTheorem) (hL : LowsConverge) (hE : EqualLows) (hP : PathGeneric) (hC : ChainLaw) (hM : LowMeasurable)
    (hp : Extraction p) (hm : HasMosaicLimits p) (h : ℕ) : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, eventuallyAdmissible p z.1 h z.2 → Site p z.1 h z.2 := by
  have X : P964.Ext p := by
    rcases hp with hp | ⟨n, hp⟩
    exacts [P964.ext_raw hT hF ⟨hp, hm⟩, P964.ext_exact hT hF hp]
  have pp := X.prob
  have cS : Countable F14.Side := Function.Injective.countable (f := fun s : F14.Side => decide (s = .left)) fun a b => by cases a <;> cases b <;> simp
  have he : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ∀ (s : Bool) (b : List ℕ) (c : Lv) (C : List (ℕ × Lv)), (∀ q ∈ C, q.1 < b.length) →
      Elim h z.2 (pathAt (p.limit z.1) (sideAddress s b)) ((p.limit z.1).sources (Encodable.encode (sideAddress s b)))
        ((p.limit z.1).perimeter (sideAddress s b)) (val h z.2 (pathOf (p.limit z.1) s b) (srcOf (p.limit z.1) s b) C) c :=
    ae_all_iff.2 fun s => ae_all_iff.2 fun b => ae_all_iff.2 fun c => ae_all_iff.2 fun C => by
      by_cases hc : ∀ q ∈ C, q.1 < b.length
      · exact (elim_ae hP hC hM hp hm h s b c C hc).mono fun z hz _ => hz
      · exact .of_forall fun z hz => absurd hz hc
  have hk : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ∀ A, P964.Keyed (P964.limT (p.limit z.1) A) :=
    Measure.quasiMeasurePreserving_fst.ae (P964.keyed_ae hT hF X)
  filter_upwards [P1644.set3_ae hT hF hp hm, hL Ω p hp hm h, hE Ω p hp hm h, he, hk] with z a1 a2 a3 a4 a5 ha
  exact ⟨a1.ready, ha, a5, a2 ha, a3 ha, a4⟩

/-- **`P1645.Gap7`.** -/
theorem Gap7_of (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P1645.Gap7 := by
  intro hL hE hP hC hM Ω _ p hp hm h
  filter_upwards [site_ae hT hF hL hE hP hC hM hp hm h] with z hz ha n y hy
  have S := hz ha
  rcases here_or S.ready n with hn | hn
  · obtain ⟨a, v, -, hf⟩ := follow S.ready.base n hn
    rw [← P661.sideAddress_sideOf a] at hf
    exact tame_of S _ _ _ rfl n y hf hy
  · exact .inl (none_fixed hn rfl hy)

end CriticalFK.P1680
#print axioms CriticalFK.P1680.Gap7_of
