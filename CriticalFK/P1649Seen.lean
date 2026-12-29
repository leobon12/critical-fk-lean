import CriticalFK.P1649Rim
import CriticalFK.P1645Places

/-! P1649: all marks are sharp, by the tame readings of P1645; the source of a fresh caller is far from the ends of the rim. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1649
open I01 S08 P965 P873 P1514 P1374
open P1645 (Here Seen Setting)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n : S12.Address} {h : ℕ}
local notation "XX" => fun j => p.finite j ω
local notation "SeenAt" => Seen true (fun j => p.finite j ω) p.scale h m

/-- **Every mark is seen**; at a caller which does not exist it is constant. -/
theorem mark_seen (S : Setting p ω h m) {s y} (hy : Mark XX p.scale h m n s y) :
    (Here p ω n ∧ SeenAt n y) ∨ ((∀ᶠ j in atTop, mosaicCaller (p.finite j ω) n = none) ∧ Fixed y) := by
  induction hy with
  | zero n => exact (P1645.here_or S.ready n).imp (fun h => ⟨h, .const n 0⟩) fun h => ⟨h, .const 0⟩
  | full n => exact (P1645.here_or S.ready n).imp (fun h => ⟨h, P1645.seen_rim S h⟩) fun h => ⟨h, 0, h.mono fun j hj => by simp [rimLen, hj]⟩
  | low a b => exact P1645.mark_seen S (.low a b)
  | slice a b => exact P1645.mark_seen S (.slice a b)
  | source n => exact P1645.mark_seen S (.source n)
  | target n => exact P1645.mark_seen S (.target n)
  | blue a b => exact P1645.mark_seen S (.blue a b)
  | red a b => exact P1645.mark_seen S (.red a b)
  | ring a b => exact P1645.mark_seen S (.ring a b)
  | inner hc hy =>
    have hn' : Here p ω _ := hy.mono fun j ⟨z, e, s, runs, ⟨h1, c, _, hc⟩, _⟩ => ⟨_, hc⟩
    refine .inl ⟨hn', ((P1645.seen_rim S hn').sub (P1645.seen_ring S hc (y := fun j => rimLen (p.finite j ω) _ - _) ?_)).congr (.of_forall fun j => sub_sub_cancel _ _)⟩
    filter_upwards [hy] with j ⟨z, e, s, runs, ⟨h1, c, h2, h3⟩, h4, h5⟩
    refine ⟨z, e, s, runs, ⟨h1, c, h2, h3⟩, h4, ?_⟩
    rw [h5, P1645.rimLen_eq h3, P505.detachedCaller_disk, ((P1645.step_lengths h1.1 h1.2).2 _ _ h4).1]
  | @fall_left n y K _ _ ih =>
    refine ih.imp (fun ⟨h, h1⟩ => ⟨h, P1645.seen_mod S h (((P1645.seen_target S h).subc 1).sub h1)⟩) fun ⟨h, d, hd⟩ => ⟨h, (0 - 1 - d) % 0, ?_⟩
    filter_upwards [h, hd] with j h1 h2
    simp [targetAt, rimLen, h1, h2]
  | @fall_right n y K _ _ ih =>
    refine ih.imp (fun ⟨h, h1⟩ => ⟨h, P1645.seen_mod S h ((h1.sub (P1645.seen_target S h)).subc 1)⟩) fun ⟨h, d, hd⟩ => ⟨h, (d - 0 - 1) % 0, ?_⟩
    filter_upwards [h, hd] with j h1 h2
    simp [targetAt, rimLen, h1, h2]
  | @born_left n n' i y b _ _ hb ih =>
    have hn : Here p ω n := hb.mono fun j ⟨z, e, k, ⟨_, c, hc, _⟩, _⟩ => ⟨c, hc⟩
    have hs := (ih.resolve_right fun h => hn.not_none h.1).2
    have hd := P1645.born_designated S.ready (h := h) (hb.mono fun j ⟨z, e, k, h1, _⟩ => ⟨z, e, h1⟩)
    obtain ⟨r, hr, ha, hj⟩ := P1645.designated_request hd.exists.choose_spec
    refine .inl ⟨hb.mono fun j ⟨z, e, k, ⟨_, c, _, hc⟩, _⟩ => ⟨_, hc⟩, .up hr ha hj ?_ (hb.mono fun j ⟨z, e, k, h1, h2, _⟩ => ⟨z, e, .left, k, h1, h2⟩)⟩
    refine (((P1645.Seen.before hr ha hj .left).subc 1).sub hs).congr (hb.mono fun j ⟨z, e, k, ⟨⟨hz, _⟩, _⟩, _, h2⟩ => ?_)
    simp only [sideLen, hz, h2]; rfl
  | @born_right n n' i y b k _ _ hb ih =>
    have hn : Here p ω n := hb.mono fun j ⟨z, e, ⟨_, c, hc, _⟩, _⟩ => ⟨c, hc⟩
    have hn' : Here p ω n' := hb.mono fun j ⟨z, e, ⟨_, c, _, hc⟩, _⟩ => ⟨_, hc⟩
    have hs := (ih.resolve_right fun h => hn.not_none h.1).2
    have hd := P1645.born_designated S.ready (h := h) (hb.mono fun j ⟨z, e, h1, _⟩ => ⟨z, e, h1⟩)
    obtain ⟨r, hr, ha, hj⟩ := P1645.designated_request hd.exists.choose_spec
    have h1 : SeenAt n' fun j => y j - (sideLen (p.finite j ω) n (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.beforeJump i)) .right : ℤ) :=
      .up hr ha hj (hs.sub (P1645.Seen.before hr ha hj .right)) (hb.mono fun j ⟨z, e, h1, h2, _⟩ => ⟨z, e, .right, k j, h1, h2⟩)
    refine .inl ⟨hn', (h1.add (P1645.seen_rim S hn')).congr ?_⟩
    filter_upwards [hb] with j ⟨z, e, ⟨⟨hz, he⟩, c, _, hc⟩, h2, h3⟩
    have h4 := (P1645.step_lengths hz he).1 _ _ h2
    have h5 : (sideLen (p.finite j ω) n (requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.beforeJump i)) .right : ℤ) = b j := by
      simp only [sideLen, hz, h3]; rfl
    rw [h5, P1645.rimLen_eq hc, P505.detachedCaller_disk, h4]; ring

/-- **All marks are sharp.** -/
theorem mark_seen_sharp (S : Setting p ω h m) {s : Option F14.Side} {y y' : ℕ → ℤ} (h1 : Mark XX p.scale h m n s y) (h2 : Mark XX p.scale h m n s y') :
    Sharp fun j => y j - y' j := by
  rcases mark_seen S h1 with ⟨h3, h4⟩ | ⟨h3, d, h4⟩
  · obtain ⟨-, h5⟩ := (mark_seen S h2).resolve_right fun h => h3.not_none h.1
    exact (S.tame n _ (h4.sub h5)).sharp S.ready.base.scale
  · obtain ⟨-, d', h5⟩ := (mark_seen S h2).resolve_left fun h => h.1.not_none h3
    exact .inl ⟨d - d', (h4.and h5).mono fun j hj => by simp only [hj.1, hj.2]⟩

/-- **The source of a fresh caller is far from both ends of the rim.** -/
theorem Late.fresh_source (L : Late p ω m h) (hn : Here p ω n) (hw : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ c.fresh = true) :
    Tendsto (fun j => sourceAt (p.finite j ω) n) atTop atTop ∧ Tendsto (fun j => rimLen (p.finite j ω) n - sourceAt (p.finite j ω) n) atTop atTop := by
  have g := L.set.ready
  have C := g.conv
  obtain ⟨a, -, -, hf⟩ := follow g.base n hn
  have hP := g.base.scale
  obtain ⟨ρ, h0, hρ⟩ := P1645.rim_limit g hn
  have hR : Tendsto (fun j => (rimLen (p.finite j ω) n : ℝ)) atTop atTop :=
    (hρ.pos_mul_atTop h0 hP).congr' ((hP.eventually_gt_atTop 0).mono fun j hj => div_mul_cancel₀ _ hj.ne')
  have K := L.keyed a
  have hsc : Tendsto (fun j => (P964.finT (p.finite j ω) a).1) atTop (𝓝 (P964.limT (p.limit ω) a).1) := (continuous_fst.tendsto _).comp (C.fin a)
  have hτ : Tendsto (fun j => (P964.finT (p.finite j ω) a).2.1) atTop (𝓝 (P964.limT (p.limit ω) a).2.1) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp (C.fin a)
  have hfr : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c ∧ c.fresh = true ∧
      0 < c.disk.filling.1 ∧ P964.finT (p.finite j ω) a = P964.valT (p.finite j ω).2.1 c := by
    filter_upwards [hw, hf, P964.fin_val C a] with j ⟨c', h0, h1⟩ h2 ⟨c, h3, h4, h5⟩
    obtain rfl : c' = c := Option.some.inj (h0.symm.trans (h2.trans h3))
    exact ⟨c', h0, h1, h4, h5⟩
  have e : (P964.limT (p.limit ω) a).1 = (P964.limT (p.limit ω) a).2.1 := by
    refine tendsto_nhds_unique hsc (hτ.congr' ?_)
    filter_upwards [hfr] with j ⟨c, _, h1, h2, h3⟩
    rw [h3, P964.valT_source h2, h1]; rfl
  have hseed := K.seed
  rw [← e] at hseed
  set sc := (P964.limT (p.limit ω) a).1
  have rl : ∀ {j} {c : FanCaller (ST1.representative (p.finite j ω).2.1.1.1)}, mosaicCaller (p.finite j ω) n = some c →
      rimLen (p.finite j ω) n = c.disk.filling.1 := fun {j c} hc => by
    simp [rimLen, hc, P656.boundary_length]
  have h1 : ∀ᶠ j in atTop, sc / 2 * rimLen (p.finite j ω) n - 1 ≤ (sourceAt (p.finite j ω) n : ℝ) ∧
      (sourceAt (p.finite j ω) n : ℝ) ≤ (1 + sc) / 2 * rimLen (p.finite j ω) n + 1 := by
    filter_upwards [hfr, P964.fin_seed C K, hsc.eventually (lt_mem_nhds (half_lt_self hseed.1)),
      hsc.eventually (gt_mem_nhds (show sc < (1 + sc) / 2 by linarith [hseed.2]))] with j ⟨c, h1, h2, h3, h4⟩ h5 h6 h6'
    rw [h4] at h5 h6 h6'
    have h7 := P964.source_near (P964.clear_mosaic n h1) h3 h5
    have hp : (0 : ℝ) < c.disk.filling.1 := by exact_mod_cast h3
    have h8 := abs_le.1 h7
    rw [rl h1, show sourceAt (p.finite j ω) n = c.sourceIndex by simp [sourceAt, h1]]
    have h9 : sc / 2 - 1 / c.disk.filling.1 ≤ (c.sourceIndex : ℝ) / c.disk.filling.1 := by linarith [h8.1]
    have h10 : (c.sourceIndex : ℝ) / c.disk.filling.1 ≤ (1 + sc) / 2 + 1 / c.disk.filling.1 := by linarith [h8.2]
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne'] at h9
    rw [div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne'] at h10
    push_cast
    exact ⟨h9, h10⟩
  constructor
  · exact tendsto_intCast_atTop_iff (R := ℝ).1 (tendsto_atTop_mono' _ (h1.mono fun j h => h.1)
      (tendsto_atTop_add_const_right _ (-1) (hR.const_mul_atTop (half_pos hseed.1))))
  · refine tendsto_intCast_atTop_iff (R := ℝ).1 (tendsto_atTop_mono' _ (h1.mono fun j h => ?_)
      (tendsto_atTop_add_const_right _ (-1) (hR.const_mul_atTop (show 0 < (1 - sc) / 2 by linarith [hseed.2]))))
    push_cast; linarith [h.2]

end CriticalFK.P1649
