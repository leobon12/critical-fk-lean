import CriticalFK.P2187Aim
import CriticalFK.P2229
import CriticalFK.P1674
import CriticalFK.P1674Limit
import CriticalFK.P1680Line
import CriticalFK.P1680
import CriticalFK.P1681Rings
import CriticalFK.P2110Rings
import CriticalFK.P2114Defs
import CriticalFK.P2081One

/-! P2187: one good sample with good marks (`Env`), the numbers which are known above a caller (`known`), and the limits of the numbers of a rim: length, source and target. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2187
open S08 I01 P598 P1645 P2069 P2114 P965
open P1153 (path tot)
open P2036 (nd)

/-- **Remainders have limits**, away from the multiples. -/
theorem mod_lim {P : ℕ → ℝ} (hP : Tendsto P atTop atTop) {z L : ℕ → ℤ} {ζ l r : ℝ} (hz : Tendsto (fun j => (z j : ℝ) / P j) atTop (𝓝 ζ)) (hL : Tendsto (fun j => (L j : ℝ) / P j) atTop (𝓝 l))
    (k : ℤ) (e : ζ = r + k * l) (h0 : 0 < r) (h1 : r < l) : Tendsto (fun j => ((z j % L j : ℤ) : ℝ) / P j) atTop (𝓝 r) := by
  have h2 : Tendsto (fun j => ((z j - k * L j : ℤ) : ℝ) / P j) atTop (𝓝 r) := by
    have := hz.sub (hL.const_mul (k : ℝ))
    rw [e, add_sub_cancel_right] at this
    exact this.congr fun j => by push_cast; ring
  refine h2.congr' ?_
  filter_upwards [h2.eventually_const_lt h0, h2.eventually_lt hL h1, hP.eventually_gt_atTop 0] with j h3 h4 h5
  have h6 : 0 < z j - k * L j := by exact_mod_cast (div_pos_iff_of_pos_right h5).1 h3
  have h7 : z j - k * L j < L j := by exact_mod_cast (div_lt_div_iff_of_pos_right h5).1 h4
  rw [← Int.sub_mul_emod_self_right (z j) k, Int.emod_eq_of_lt h6.le h7]

variable {Ω : Type} [MeasurableSpace Ω]

/-- The numbers which are known above the caller b: integer combinations and products. -/
def known (h : ℕ) (u : MosaicMarks) (L : PrimaryLimit) (b : S12.Address) : Subring ℝ :=
  Subring.closure (range (atom h u (above L (P661.sideOf b).1 (P661.sideOf b).2) (L.sources (Encodable.encode b))))

/-- A good sample with good marks. -/
structure Env (x : RawSurfaceData Ω) (h : ℕ) (ω : Ω) (u : MosaicMarks) : Prop where
  fit : P1860.Fit x ω
  set3 : P1644.Set3 x.primary ω u
  adm : eventuallyAdmissible x.primary ω h u
  lows : ∀ n a v, (x.primary.limit ω).tree a = .inr v → P873.Follows x.primary ω n a →
    (∀ t, IsCut h n t → GoodSpec (path v) (specOf (mosaicRequests h) u t)) ∧
    ∀ s t t', IsCut h n t → IsCut h n t' →
      Tendsto (fun j => (lowAt (fun j => x.primary.finite j ω) x.primary.scale h u n t t' s j : ℝ) / x.primary.scale j) atTop (𝓝 (limLow h u (path v) s t t'))
  slices : SliceBalance x.primary ω
  one : ∀ (lo hi : ℚ) (k : ℕ), lo < hi → mosaicTime u (.mark lo hi k) ≠ 1
  new : ∀ b, 0 < perimOf (nd (surfaceInput x ω) b) → sideVal (path (nd (surfaceInput x ω) b)) .left 0 ∉ known h u (x.primary.limit ω) b

theorem env_ae (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) (h : ℕ) :
    ∀ᵐ p ∂x.primary.law.prod mosaicMarkLaw, eventuallyAdmissible x.primary p.1 h p.2 → Env x h p.1 p.2 := by
  obtain ⟨hp, hm⟩ := P590.extraction_of hx
  have X : P964.Ext x.primary := by
    rcases hp with h | ⟨n, h⟩
    exacts [P964.ext_raw hT hF ⟨h, hm⟩, P964.ext_exact hT hF h]
  have hprob := X.prob
  have sf := P599.marks_sfinite
  have fit : ∀ᵐ p ∂x.primary.law.prod mosaicMarkLaw, P1860.Fit x p.1 :=
    Measure.quasiMeasurePreserving_fst.ae ((P1860.fit_ae hT hF hx).mono fun _ h => h.1)
  have hs : ∀ᵐ p ∂x.primary.law.prod mosaicMarkLaw, SliceBalance x.primary p.1 :=
    Measure.quasiMeasurePreserving_fst.ae (X.mesh.mono fun ω h => h.2.2.2.2)
  have ho : ∀ᵐ p ∂x.primary.law.prod mosaicMarkLaw, ∀ (lo hi : ℚ) (k : ℕ), lo < hi → mosaicTime p.2 (.mark lo hi k) ≠ 1 :=
    Measure.quasiMeasurePreserving_snd.ae P2081.marks_one
  filter_upwards [fit, hs, ho, P1644.set3_ae hT hF hp hm, P1674.Gap1_of hT hF Ω x.primary hp hm h, start_new hT hF P2229.Gap1_of hp hm h] with p a1 a5 a6 a2 a3 a4 ha
  refine ⟨a1, a2, ha, a3 ha, a5, a6, fun b hb => ?_⟩
  have h1 := a4 (P661.sideOf b).1 (P661.sideOf b).2
  rw [P661.sideAddress_sideOf] at h1
  refine h1 ?_
  change 0 < (x.primary.limit p.1).perimeter (S48.sideAddress (P661.sideOf b).1 (P661.sideOf b).2)
  rw [P661.sideAddress_sideOf, P594.perimeter_eq]
  exact hb.trans_eq ((P2066.facts_of a1).perim b)

namespace Env
variable {x : RawSurfaceData Ω} {h : ℕ} {ω : Ω} {u : MosaicMarks} (E : Env x h ω u) {A b : S12.Address}
include E

theorem facts : P2066.Facts (surfaceInput x ω) := P2066.facts_of E.fit
theorem node (b) : nodeAt (surfaceInput x ω) b = some (nd (surfaceInput x ω) b) := E.facts.node_at b
theorem tree (b) : (x.primary.limit ω).tree b = .inr (nd (surfaceInput x ω) b) := E.facts.tree.node b
theorem base : P1374.Base x.primary ω := E.set3.ready.base
theorem scale : Tendsto x.primary.scale atTop atTop := E.base.scale
theorem legal : P1311.Legal x.primary ω u h := E.adm.mono fun _ hj => hj.2.1

theorem perim_pos (b) : 0 < perimOf (nd (surfaceInput x ω) b) := by
  obtain ⟨v', hv', hg⟩ := P964.present E.set3.ready.conv.good b
  cases (E.tree b).symm.trans hv'
  exact hg.start

/-- An address has one tree name. -/
theorem same {a a'} (hf : P873.Follows x.primary ω A a) (hf' : P873.Follows x.primary ω A a') : a = a' := by
  obtain ⟨j, h1, h2⟩ := ((P1866.code_ev E.fit.sam.fine.full hf).and (P1866.code_ev E.fit.sam.fine.full hf')).exists
  exact Encodable.encode_injective (h1.symm.trans h2)

theorem here (hf : P873.Follows x.primary ω A b) : Here x.primary ω A := by
  filter_upwards [hf, E.set3.ready.conv.caller b] with j h1 ⟨c, hc, _⟩ using ⟨c, h1.trans hc⟩

/-! ## Known numbers -/

omit E in
theorem known_time (b t) : mosaicTime u t ∈ known h u (x.primary.limit ω) b := Subring.subset_closure ⟨.inr (.inr (.inr t)), rfl⟩

theorem known_perim (b) : perimOf (nd (surfaceInput x ω) b) ∈ known h u (x.primary.limit ω) b := by
  refine Subring.subset_closure ⟨.inr (.inr (.inl false)), ?_⟩
  change (x.primary.limit ω).perimeter (S48.sideAddress (P661.sideOf b).1 (P661.sideOf b).2) = _
  rw [P661.sideAddress_sideOf, P594.perimeter_eq, E.facts.perim b]; rfl

theorem known_source (b) : sourceOf (nd (surfaceInput x ω) b) ∈ known h u (x.primary.limit ω) b := by
  rcases P2185.source_or E.fit.sam.typ b with h1 | h1
  · exact (show sourceOf (nd (surfaceInput x ω) b) = 0 from h1) ▸ Subring.zero_mem _
  · exact Subring.subset_closure ⟨.inr (.inr (.inl true)), h1.symm⟩

omit E in
theorem sideOf_kid (b n) : P661.sideOf (kid b n) = ((P661.sideOf b).1, (P661.sideOf b).2 ++ [n]) := by
  match b with
  | [] => rfl
  | 0 :: a => rfl
  | (i + 1) :: a => rfl

omit E in
theorem known_low (b n s t t') : limLow h u (path (nd (surfaceInput x ω) b)) s t t' ∈ known h u (x.primary.limit ω) (kid b n) := by
  refine Subring.subset_closure ⟨.inl ((P661.sideOf b).2.length, s, t, t'), ?_⟩
  rw [sideOf_kid]
  have h1 : (P661.sideOf b).2.length < ((P661.sideOf b).2 ++ [n]).length := by simp
  simp only [atom, P1680.exW, dite_eq_left h1, above, List.take_left, P661.sideAddress_sideOf]
  rfl

theorem known_up (b n) : known h u (x.primary.limit ω) b ≤ known h u (x.primary.limit ω) (kid b n) := by
  refine Subring.closure_le.2 ?_
  rintro _ ⟨a, rfl⟩
  set l := (P661.sideOf b).2 with hl
  have e : ∀ i < l.length, (l ++ [n]).take i = l.take i := fun i hi => List.take_append_of_le_length hi.le
  rcases a with ⟨i, s, t, t'⟩ | i | c | t
  · by_cases hi : i < l.length
    · refine Subring.subset_closure ⟨.inl (i, s, t, t'), ?_⟩
      rw [sideOf_kid]
      simp only [atom, P1680.exW, ← hl, dite_eq_left hi, dite_eq_left (show i < (l ++ [n]).length by simp; omega), above, e i hi]
    · refine Subring.subset_closure ⟨.inl (i + 1, s, t, t'), ?_⟩
      rw [sideOf_kid]
      simp only [atom, P1680.exW, ← hl, dite_eq_right hi, dite_eq_right (show ¬ i + 1 < (l ++ [n]).length by simp; omega)]
  · by_cases hi : i < l.length
    · refine Subring.subset_closure ⟨.inr (.inl i), ?_⟩
      rw [sideOf_kid]
      simp only [atom, P1680.exX, ← hl, dite_eq_left hi, dite_eq_left (show i < (l ++ [n]).length by simp; omega), above, e i hi]
    · refine Subring.subset_closure ⟨.inr (.inl (i + 1)), ?_⟩
      rw [sideOf_kid]
      simp only [atom, P1680.exX, ← hl, dite_eq_right hi, dite_eq_right (show ¬ i + 1 < (l ++ [n]).length by simp; omega)]
  · cases c
    · have h1 : atom h u (above (x.primary.limit ω) (P661.sideOf b).1 l) ((x.primary.limit ω).sources (Encodable.encode b)) (.inr (.inr (.inl false))) =
          limLow h u (path (nd (surfaceInput x ω) b)) .left .start .start + limLow h u (path (nd (surfaceInput x ω) b)) .right .start .start := by
        rw [P1680.start_low, P1680.start_low]
        change (x.primary.limit ω).perimeter (S48.sideAddress (P661.sideOf b).1 (P661.sideOf b).2) = _
        rw [P661.sideAddress_sideOf, P594.perimeter_eq]
        exact (E.facts.perim b).symm
      rw [h1]
      exact Subring.add_mem _ (known_low b n _ _ _) (known_low b n _ _ _)
    · refine Subring.subset_closure ⟨.inr (.inl l.length), ?_⟩
      rw [sideOf_kid]
      have h1 : l.length < (l ++ [n]).length := by simp
      simp only [atom, P1680.exX, ← hl, dite_eq_left h1, above, List.take_left, ite_true]
      rw [hl, P661.sideAddress_sideOf]
  · exact known_time _ t

/-! ## The target -/

theorem aim_way (b) : ∃ m : ℤ, aimOf (nd (surfaceInput x ω) b) = sourceOf (nd (surfaceInput x ω) b) * perimOf (nd (surfaceInput x ω) b) + sideVal (path (nd (surfaceInput x ω) b)) .left 0 + m * perimOf (nd (surfaceInput x ω) b) :=
  P2185.aim_way (E.perim_pos b)

/-- **The target is at no known place.** -/
theorem aim_new (b) : aimOf (nd (surfaceInput x ω) b) ∉ known h u (x.primary.limit ω) b := fun hn => by
  obtain ⟨m, hm⟩ := E.aim_way b
  refine E.new b (E.perim_pos b) ?_
  have : sideVal (path (nd (surfaceInput x ω) b)) .left 0 = aimOf (nd (surfaceInput x ω) b) - sourceOf (nd (surfaceInput x ω) b) * perimOf (nd (surfaceInput x ω) b) - m * perimOf (nd (surfaceInput x ω) b) := by rw [hm]; ring
  rw [this]
  exact sub_mem (sub_mem hn (mul_mem (E.known_source b) (E.known_perim b))) (mul_mem (intCast_mem _ m) (E.known_perim b))

theorem aim_mem (b) : aimOf (nd (surfaceInput x ω) b) ∈ Ioo 0 (perimOf (nd (surfaceInput x ω) b)) := by
  have hP := E.perim_pos b
  refine ⟨lt_of_le_of_ne (mul_nonneg (Int.fract_nonneg _) hP.le) fun h0 => E.aim_new b (h0 ▸ zero_mem _), ?_⟩
  exact (mul_lt_mul_of_pos_right (Int.fract_lt_one _) hP).trans_eq (one_mul _)

theorem aim_up (b n) : aimOf (nd (surfaceInput x ω) b) ∈ known h u (x.primary.limit ω) (kid b n) := by
  obtain ⟨m, hm⟩ := E.aim_way b
  rw [hm]
  have h1 := known_low (x := x) (h := h) (ω := ω) (u := u) b n .left .start .start
  rw [P1680.start_low] at h1
  have h2 := E.known_up b n (E.known_perim b)
  exact add_mem (add_mem (mul_mem (E.known_up b n (E.known_source b)) h2) h1) (mul_mem (intCast_mem _ m) h2)

/-! ## Limits on the rim -/

theorem rim_lim (hf : P873.Follows x.primary ω A b) : Tendsto (fun j => (rimLen (x.primary.finite j ω) A : ℝ) / x.primary.scale j) atTop (𝓝 (perimOf (nd (surfaceInput x ω) b))) := by
  have h1 := fun s => (E.lows A b _ (E.tree b) hf).2 s .start .start .start .start
  have h2 := ((h1 .left).add (h1 .right)).add (tendsto_const_nhds (x := (2 : ℝ)).div_atTop E.scale)
  rw [P1680.start_low, P1680.start_low, add_zero] at h2
  refine h2.congr' ((rim_ev E.set3.ready (E.here hf)).mono fun j hj => ?_)
  simp only [P1680.start_side]
  rw [hj.1]; push_cast; ring

theorem left_lim (hf : P873.Follows x.primary ω A b) (s) : Tendsto (fun j => (sideLen (x.primary.finite j ω) A 0 s : ℝ) / x.primary.scale j) atTop (𝓝 (sideVal (path (nd (surfaceInput x ω) b)) s 0)) := by
  have h1 := (E.lows A b _ (E.tree b) hf).2 s .start .start .start .start
  rw [P1680.start_low] at h1
  exact h1.congr fun j => by rw [P1680.start_side]; push_cast; rfl

theorem source_lim (hf : P873.Follows x.primary ω A b) : Tendsto (fun j => (sourceAt (x.primary.finite j ω) A : ℝ) / x.primary.scale j) atTop (𝓝 (P2114.srcOf (nd (surfaceInput x ω) b))) := by
  have C := E.set3.ready.conv
  have hR := E.rim_lim hf
  have hpos := E.perim_pos b
  have l1 : Tendsto (fun j => (P964.finT (x.primary.finite j ω) b).1) atTop (𝓝 (sourceOf (nd (surfaceInput x ω) b))) := (continuous_fst.tendsto _).comp (C.fin b)
  have ht := top_of E.scale hpos hR
  have l3 : Tendsto (fun j => 1 / (rimLen (x.primary.finite j ω) A : ℝ)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ht
  have l4 : Tendsto (fun j => (sourceAt (x.primary.finite j ω) A : ℝ) / rimLen (x.primary.finite j ω) A - (P964.finT (x.primary.finite j ω) b).1) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ l3
    filter_upwards [hf, P964.fin_val C b, P964.fin_seed C (E.fit.sam.typ.keyed b)] with j h1 ⟨c, hc, h3, h4⟩ h5
    rw [h4] at h5
    have h6 := P964.source_near (P964.clear_mosaic A (h1.trans hc)) h3 h5
    rw [Real.norm_eq_abs, sourceAt_eq (h1.trans hc), rimLen_eq (h1.trans hc), h4, Int.cast_natCast, Int.cast_natCast]
    exact h6
  have l5 := (l4.add l1).mul hR
  rw [zero_add] at l5
  refine l5.congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with j hj
  rw [sub_add_cancel, div_mul_div_comm, mul_comm (rimLen _ _ : ℝ), mul_div_mul_right _ _ hj.ne']

theorem target_lim (hf : P873.Follows x.primary ω A b) : Tendsto (fun j => (targetAt (x.primary.finite j ω) A : ℝ) / x.primary.scale j) atTop (𝓝 (aimOf (nd (surfaceInput x ω) b))) := by
  obtain ⟨m, hm⟩ := E.aim_way b
  have h1 := ((E.source_lim hf).add (E.left_lim hf .left)).add (tendsto_const_nhds (x := (1 : ℝ)).div_atTop E.scale)
  rw [add_zero] at h1
  refine (mod_lim E.scale (z := fun j => sourceAt (x.primary.finite j ω) A + sideLen (x.primary.finite j ω) A 0 .left + 1) (h1.congr fun j => by push_cast; ring) (E.rim_lim hf) (-m) ?_ (E.aim_mem b).1 (E.aim_mem b).2).congr' ?_
  · rw [hm]; unfold P2114.srcOf; push_cast; ring
  · filter_upwards [rim_ev E.set3.ready (E.here hf)] with j hj
    rw [hj.2]

end Env
end CriticalFK.P2187
