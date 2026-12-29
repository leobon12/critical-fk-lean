import CriticalFK.P1649Fan
import CriticalFK.P1649Loc
import CriticalFK.P1514Late
import CriticalFK.P1645Caller
import CriticalFK.P1644
import CriticalFK.P964

/-! P1649: the limit facts at one caller: cuts, least lengths, source and target. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1649
open I01 S08 P965 P873 P1514 P1153 P1374 P1644
open P1645 (Here)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}

/-- What is used of one sample and one choice of the marks. -/
structure Late (p : PrimaryData Ω) (ω : Ω) (m : MosaicMarks) (h : ℕ) : Prop where
  set : Set3 p ω m
  keyed : ∀ A, P964.Keyed (P964.limT (p.limit ω) A)
  far : ∀ A, Far (P964.limT (p.limit ω) A)
  legal : P1311.Legal p ω m h

theorem Late.typ (L : Late p ω m h) : P1514.Typ p ω m h := ⟨L.set.ready.base, L.set.ready.conv.good, L.set.ready.quiet, L.legal⟩

/-- The limit node of a caller, and its cuts. -/
theorem Late.node (L : Late p ω m h) (hn : Here p ω n) : ∃ a v, (p.limit ω).tree a = .inr v ∧ Follows p ω n a ∧ Fine (side (path v), life v) ∧
    ∀ t, IsCut h n t → ∃ f s, P1644.Cut p ω a v f s ∧ ∀ᶠ j in atTop, stp (fun j => p.finite j ω) p.scale h m n t j = f j ∧
      f j ≤ (mosaicTrace (p.finite j ω) n).length := by
  obtain ⟨a, v, hv, hf⟩ := follow L.set.ready.base n hn
  exact ⟨a, v, hv, hf, L.set.fine a v hv, fun t ht => cut_all L.set hv hf hn L.legal ht⟩

theorem Late.alive (L : Late p ω m h) (hn : Here p ω n) : ∀ᶠ j in atTop, Alive (p.finite j ω) n := by
  obtain ⟨a, v, -, hf⟩ := follow L.set.ready.base n hn
  obtain ⟨v, hv, hg⟩ := P964.present L.set.ready.conv.good a
  filter_upwards [hf, (P872.present_ae (L.set.ready.conv.node a)).2 v hv hg.life_pos] with j q1 ⟨c, hc, h1⟩
  exact ⟨⟨c, q1.trans hc⟩, by rw [mosaicTrace, q1.trans hc]; exact h1⟩

theorem Late.cut (L : Late p ω m h) (hn : Here p ω n) {t : MosaicTime} (ht : IsCut h n t) :
    ∀ᶠ j in atTop, stp (fun j => p.finite j ω) p.scale h m n t j ≤ (mosaicTrace (p.finite j ω) n).length := by
  obtain ⟨a, v, hv, hf, hF, hc⟩ := L.node hn
  obtain ⟨f, s, -, h1⟩ := hc t ht
  exact h1.mono fun j hj => hj.1 ▸ hj.2

theorem Late.order (L : Late p ω m h) (hn : Here p ω n) {t u : MosaicTime} (ht : IsCut h n t) (hu : IsCut h n u) :
    Settles fun j => stp (fun j => p.finite j ω) p.scale h m n t j < stp (fun j => p.finite j ω) p.scale h m n u j := by
  obtain ⟨a, v, hv, hf, hF, hc⟩ := L.node hn
  obtain ⟨f, s, C, h1⟩ := hc t ht
  obtain ⟨f', s', C', h2⟩ := hc u hu
  rcases end_order L.set.ready.base hv C'.fin C.fin with h3 | h3
  · exact .inr ((h1.and (h2.and h3)).mono fun j hj => by dsimp only; rw [hj.1.1, hj.2.1.1]; exact not_lt.2 hj.2.2)
  · exact .inl ((h1.and (h2.and h3)).mono fun j hj => by rw [hj.1.1, hj.2.1.1]; exact hj.2.2)

/-- **Least lengths grow without bound.** -/
theorem Late.large (L : Late p ω m h) (hn : Here p ω n) {t u : MosaicTime} (ht : IsCut h n t) (hu : IsCut h n u)
    (hl : ∀ᶠ j in atTop, stp (fun j => p.finite j ω) p.scale h m n t j ≤ stp (fun j => p.finite j ω) p.scale h m n u j) (s : F14.Side) :
    Tendsto (lowAt (fun j => p.finite j ω) p.scale h m n t u s) atTop atTop := by
  obtain ⟨a, v, hv, hf, hF, hc⟩ := L.node hn
  obtain ⟨f, x, C, h1⟩ := hc t ht
  obtain ⟨f', y, C', h2⟩ := hc u hu
  have W : Win p ω a v f f' x y := ⟨C, C', by filter_upwards [h1, h2, hl] with j a b c; rwa [a.1, b.1] at c⟩
  obtain ⟨r, h0, hr⟩ := mn_limit L.set.ready.base hv hF W (num s)
  have h3 := hr.pos_mul_atTop h0 L.set.ready.base.scale
  refine tendsto_intCast_atTop_iff (R := ℝ).1 (h3.congr' ?_)
  filter_upwards [h1, h2, hn, hf, L.set.ready.base.scale.eventually_gt_atTop 0] with j a1 a2 ⟨c, hc⟩ a3 a4
  rw [div_mul_cancel₀ _ a4.ne']
  have h4 := low_mn (f := f) (f' := f') hc a3 a2.2 s
  rw [← a1.1, ← a2.1] at h4
  change ((mn p ω a f f' (num s) j : ℕ) : ℝ) = (((P965.low (p.finite j ω) n _ _ s : ℕ) : ℤ) : ℝ)
  rw [Int.cast_natCast]; exact congrArg _ h4.symm

theorem Late.sides (L : Late p ω m h) (hn : Here p ω n) (s : F14.Side) :
    Tendsto (fun j => (sideLen (p.finite j ω) n 0 s : ℤ)) atTop atTop :=
  (L.large hn (.start) (.start) (.of_forall fun _ => le_rfl) s).congr fun j => by
    change (P965.low _ n 0 0 s : ℤ) = _
    rw [P965.low_self]

/-- **Source and target of the first frame.** -/
theorem Late.rim (L : Late p ω m h) (hn : Here p ω n) :
    ((∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0) ∨ Tendsto (fun j => sourceAt (p.finite j ω) n) atTop atTop) ∧
    Tendsto (fun j => targetAt (p.finite j ω) n) atTop atTop ∧
    Tendsto (fun j => rimLen (p.finite j ω) n - targetAt (p.finite j ω) n) atTop atTop := by
  have g := L.set.ready
  have C := g.conv
  have st : ∀ᶠ j in atTop, ∃ R T S, Start (p.finite j ω) n R T S := (L.alive hn).mono fun j H => start_of H caller_valid
  obtain ⟨a, -, -, hf⟩ := follow g.base n hn
  have hP := g.base.scale
  obtain ⟨ρ, h0, hρ⟩ := P1645.rim_limit g hn
  have hR : Tendsto (fun j => (rimLen (p.finite j ω) n : ℝ)) atTop atTop :=
    (hρ.pos_mul_atTop h0 hP).congr' ((hP.eventually_gt_atTop 0).mono fun j hj => div_mul_cancel₀ _ hj.ne')
  have K := L.keyed a
  have hsc : Tendsto (fun j => (P964.finT (p.finite j ω) a).1) atTop (𝓝 (P964.limT (p.limit ω) a).1) := (continuous_fst.tendsto _).comp (C.fin a)
  have hτ : Tendsto (fun j => (P964.finT (p.finite j ω) a).2.1) atTop (𝓝 (P964.limT (p.limit ω) a).2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp (C.fin a)
  by_cases hs : (P964.limT (p.limit ω) a).1 = 0
  · -- an inherited source is the slot 0
    have e : ∀ᶠ j in atTop, sourceAt (p.finite j ω) n = 0 := by
      filter_upwards [P964.fresh_fin C K, hf, P964.fin_val C a] with j h1 h2 ⟨c, h3, _⟩
      rw [h3] at h1
      have h4 : c.fresh = false := by simpa [hs] using h1
      have h5 := h2.trans h3
      have h6 := (P964.clear_mosaic n h5).shape.resolve_left fun h => by rw [h4] at h; cases h.1
      simp [sourceAt, h5, h6.2]
    refine ⟨.inl e, ((L.sides hn .left).atTop_add (tendsto_const_nhds (x := (1 : ℤ)))).congr' ?_,
      ((L.sides hn .right).atTop_add (tendsto_const_nhds (x := (1 : ℤ)))).congr' ?_⟩
    all_goals
      filter_upwards [e, st] with j h1 ⟨R, T, S, F⟩
      have h2 := F.src_eq; have h3 := F.cyc; have h4 := F.len; have h5 := F.hT
      rw [F.tgt_eq]
    · omega
    · rw [F.rim_eq]; omega
  · -- a fresh source is far from the slot 0, and so is the first label
    have hfr : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ finiteCaller (p.finite j ω) a = some c ∧ c.fresh = true ∧
        0 < c.disk.filling.1 ∧ P964.finT (p.finite j ω) a = P964.valT (p.finite j ω).2.1 c := by
      filter_upwards [P964.fresh_fin C K, hf, P964.fin_val C a] with j h1 h2 ⟨c, h3, h4, h5⟩
      rw [h3] at h1
      exact ⟨c, h2.trans h3, h3, by simpa [hs] using h1, h4, h5⟩
    have e : (P964.limT (p.limit ω) a).1 = (P964.limT (p.limit ω) a).2.1 := by
      refine tendsto_nhds_unique hsc (hτ.congr' ?_)
      filter_upwards [hfr] with j ⟨c, _, _, h1, h2, h3⟩
      rw [h3, P964.valT_source h2, h1]; rfl
    have hseed := K.seed
    rw [← e] at hseed
    set sc := (P964.limT (p.limit ω) a).1
    have rl : ∀ {j} {c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1)}, mosaicCaller (p.finite j ω) n = some c →
        rimLen (p.finite j ω) n = c.disk.filling.1 := fun {j c} hc => by
      simp [rimLen, hc, P656.boundary_length]
    refine ⟨.inr (tendsto_intCast_atTop_iff (R := ℝ).1 ?_), ?_⟩
    · have h1 : ∀ᶠ j in atTop, sc / 2 * rimLen (p.finite j ω) n - 1 ≤ (sourceAt (p.finite j ω) n : ℝ) := by
        filter_upwards [hfr, P964.fin_seed C K, hsc.eventually (lt_mem_nhds (half_lt_self hseed.1))] with j ⟨c, h1, _, h2, h3, h4⟩ h5 h6
        rw [h4] at h5 h6
        have h7 := P964.source_near (P964.clear_mosaic n h1) h3 h5
        have hp : (0 : ℝ) < c.disk.filling.1 := by exact_mod_cast h3
        have h8 := (abs_le.1 h7).1
        rw [rl h1, show sourceAt (p.finite j ω) n = c.sourceIndex by simp [sourceAt, h1]]
        have h9 : sc / 2 - 1 / c.disk.filling.1 ≤ (c.sourceIndex : ℝ) / c.disk.filling.1 := by linarith
        rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne'] at h9
        exact_mod_cast h9
      exact tendsto_atTop_mono' _ h1 (tendsto_atTop_add_const_right _ (-1) (hR.const_mul_atTop (half_pos hseed.1)))
    · obtain ⟨r, hr, hr'⟩ := L.far a hs
      have hlab : Tendsto (fun j => (P964.finT (p.finite j ω) a).2.2.1 0) atTop (𝓝 (.inr r)) := hr' ▸
        (((continuous_apply 0).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).tendsto _).comp (C.fin a)
      have pk := P964.pick_stable hP C L.keyed (A := a) (B := a) (hfr.mono fun j ⟨c, h1, h2, h3, h4, h5⟩ =>
        ⟨c, c, h2, h2, h3, rfl, rfl, P964.clear_mosaic n h1⟩) 0
      have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, |(targetAt (p.finite j ω) n : ℝ) - r * rimLen (p.finite j ω) n| ≤ ε * rimLen (p.finite j ω) n := by
        intro ε hε
        filter_upwards [hfr, pk, P964.near_inr hlab hε] with j ⟨c, h1, h2, h3, h4, h5⟩ h6 ⟨s, h7, h8⟩
        obtain ⟨t, t1, t2, t3⟩ := (h6 c h2).2 (by rw [hr']; exact fun h => hr.2.ne (Sum.inr.inj h))
        have hex : ∃ j', ∃ t, c.targetAt (p.finite j ω).2.1 j' = some t ∧ t ∈ c.eligible ∧ t ≠ c.active := ⟨0, t, t1, t2, t3⟩
        have h9 : c.target (p.finite j ω).2.1 = some t := by
          unfold FanCaller.target
          rw [dite_eq_left hex, (Nat.find_eq_zero hex).2 ⟨t, t1, t2, t3⟩]; exact t1
        have h10 : targetAt (p.finite j ω) n = c.disk.boundary.idxOf t := by simp [targetAt, h1, h9]
        rw [h5, P964.valT_lab h4, t1] at h7
        have h7 : ((c.disk.boundary.idxOf t : ℝ) / c.disk.filling.1) = s := Sum.inr.inj h7
        have hp : (0 : ℝ) < c.disk.filling.1 := by exact_mod_cast h4
        rw [h10, rl h1, Int.cast_natCast, Int.cast_natCast]
        rw [← h7] at h8
        have h11 : (c.disk.boundary.idxOf t : ℝ) - r * c.disk.filling.1 = ((c.disk.boundary.idxOf t : ℝ) / c.disk.filling.1 - r) * c.disk.filling.1 := by
          field_simp
        rw [h11, abs_mul, abs_of_pos hp]
        exact mul_le_mul_of_nonneg_right h8.le hp.le
      constructor
      · refine tendsto_intCast_atTop_iff (R := ℝ).1 (tendsto_atTop_mono' _ ?_ (hR.const_mul_atTop (half_pos hr.1)))
        filter_upwards [key _ (half_pos hr.1)] with j hj
        have := (abs_le.1 hj).1
        linarith
      · refine tendsto_intCast_atTop_iff (R := ℝ).1 (tendsto_atTop_mono' _ ?_ (hR.const_mul_atTop (half_pos (sub_pos.2 hr.2))))
        filter_upwards [key _ (half_pos (sub_pos.2 hr.2))] with j hj
        have := (abs_le.1 hj).2
        push_cast
        linarith

end CriticalFK.P1649
