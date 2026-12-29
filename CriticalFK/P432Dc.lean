import CriticalFK.P432Path3
import CriticalFK.P432Pal
import CriticalFK.P291Match
import MoT.S15A51A
import MoT.S34J1B

/-! P432, part 23: dilations of a surface with a curve: the pieces are the same, the seams stay matched. -/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT
open IGBlueprint.Lib.N5_3Fin (Good)
open MoT.S15A51 (moveList of_move moved_ray)
open MoT.S16RB (Moved exists_time mul)
open CriticalFK.S41 (len bank IsCut SeamMatched)
open CriticalFK.P291 (cr)
open scoped ENNReal NNReal Classical

namespace CriticalFK.P432

theorem dil_cut {a : ℝ} (ha : 0 < a) (h : HField) (c : Curve) {d : Side → CutData}
    (hd : IsCut 2 (S41.Cut.raw (chg 2 hWin (mulChart (a : ℂ)) h, c)) d) :
    ∃ (τ : ℝ ≃o ℝ) (d' : Side → CutData), IsCut 2 (S41.Cut.raw (h, c.map (mul (a : ℂ)))) d' ∧ (∀ s, (d' s).out = (d s).out ∧ (d' s).idx = (d s).idx) ∧
      (∀ m x, ((d' .left).piece m).u .right x = τ (((d .left).piece m).u .right x)) ∧
      ∀ m x, ((d' .right).piece m).u .left x = τ (((d .right).piece m).u .left x) := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hai : (0 : ℝ) < a⁻¹ := inv_pos.2 ha
  have hb : (((a⁻¹ : ℝ) : ℂ)⁻¹) = (a : ℂ) := by push_cast; exact inv_inv _
  have e : mulDec 2 ((a⁻¹ : ℝ) : ℂ) ((chg 2 hWin (mulChart (a : ℂ)) h, fun _ => c) : Dec hWin 1) = (h, fun _ => c.map (mul (a : ℂ))) := by
    refine Prod.ext ?_ (funext fun _ => ?_)
    · show chg 2 hWin (mulChart ((a⁻¹ : ℝ) : ℂ)) (chg 2 hWin (mulChart (a : ℂ)) h) = h
      have := P291.dil_inv ha h
      simpa using this
    · show c.map (mul (((a⁻¹ : ℝ) : ℂ)⁻¹)) = c.map (mul (a : ℂ))
      rw [hb]
  obtain ⟨τl, hl⟩ := moved_ray .left ha
  obtain ⟨τr, hr⟩ := moved_ray .right ha
  obtain ⟨τ, hτ⟩ := exists_time ha0 c
  let T : Side → Side → ℝ ≃o ℝ := fun s => s.select (fun s' => s'.select τl τ) (fun s' => s'.select τ τr)
  have hm : ∀ s s', Moved ((((a⁻¹ : ℝ) : ℂ))⁻¹) (T s s') (walls (sideOf s) (fun _ : Fin 1 => c) s')
      (walls (sideOf s) (mulDec 2 ((a⁻¹ : ℝ) : ℂ) ((chg 2 hWin (mulChart (a : ℂ)) h, fun _ => c) : Dec hWin 1)).2 s') := by
    rw [e, hb]
    intro s s'
    cases s <;> cases s'
    · simpa [walls, Side.select, sideOf, T] using hl
    · simpa [walls, Side.select, sideOf, T] using hτ
    · simpa [walls, Side.select, sideOf, T] using hτ
    · simpa [walls, Side.select, sideOf, T] using hr
  refine ⟨τ, fun s => moveList ((((a⁻¹ : ℝ) : ℂ))⁻¹) (T s) (d s), fun s => ?_, fun s => ⟨rfl, rfl⟩, fun m x => rfl, fun m x => rfl⟩
  have := of_move (γ := 2) hai (hm s) (hd s)
  rw [e] at this
  exact this

theorem dil_sides {a : ℝ} (ha : 0 < a) (h : HField) {c : Curve} (hc : Good c) (hc' : Good (c.map (mul (a : ℂ))))
    (hex : ∃ d, IsCut 2 (S41.Cut.raw (chg 2 hWin (mulChart (a : ℂ)) h, c)) d) :
    S41.Cut.sides 2 (chg 2 hWin (mulChart (a : ℂ)) h, c) = S41.Cut.sides 2 (h, c.map (mul (a : ℂ))) := by
  obtain ⟨d, hd⟩ := hex
  obtain ⟨-, d', hd', e, -⟩ := dil_cut ha h c hd
  have k : ∀ s, S41.Cut.side 2 s (chg 2 hWin (mulChart (a : ℂ)) h, c) = S41.Cut.side 2 s (h, c.map (mul (a : ℂ))) := fun s => by
    rw [P291.side_eq (p := (chg 2 hWin (mulChart (a : ℂ)) h, c)) hc hd s, P291.side_eq (p := (h, c.map (mul (a : ℂ)))) hc' hd' s, (e s).1]
  exact Prod.ext (k .left) (k .right)

theorem real_map {a : ℝ} (ha : 0 < a) (c : Curve) : (c.map (mul (a : ℂ))).realTrace = (fun x => a * x) '' c.realTrace := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  ext x
  have e : ∀ y : ℝ, mul (a : ℂ) (realPt y) = realPt (a * y) := fun y => by
    show mul (a : ℂ) (pt _) = pt _
    show pt _ = pt _
    push_cast; rfl
  have ht : (c.map (mul (a : ℂ))).trace = mul (a : ℂ) '' c.trace := (exists_time ha0 c).choose_spec.trace
  show realPt x ∈ (c.map (mul (a : ℂ))).trace ↔ _
  rw [ht]
  constructor
  · rintro ⟨w, hw, hwx⟩
    have h1 : w = realPt (a⁻¹ * x) := by
      refine S16RB.mul_inj ha0 ?_
      show mul (a : ℂ) w = mul (a : ℂ) (realPt (a⁻¹ * x))
      rw [hwx, e, mul_inv_cancel_left₀ ha.ne']
    have h2 : realPt (a⁻¹ * x) ∈ c.trace := by rw [← h1]; exact hw
    exact ⟨a⁻¹ * x, h2, mul_inv_cancel_left₀ ha.ne' x⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨realPt y, hy, e y⟩

variable {G : Set HField}

/-- **`Fit` in another chart.** -/
theorem Fit.dil (hG : P291.Inv G) {a : ℝ} (ha : 0 < a) {h : HField} {c : Curve} (hc : Good c) (H : Fit G h (c.map (mul (a : ℂ)))) :
    Fit G (chg 2 hWin (mulChart (a : ℂ)) h) c := by
  have hh := H.inG
  have hn : volume c.realTrace = 0 := by
    have h1 := H.null
    rw [real_map ha] at h1
    have h2 := Real.volume_preimage_mul_left ha.ne' ((fun x => a * x) '' c.realTrace)
    rw [h1, mul_zero, preimage_image_eq _ (mul_right_injective₀ ha.ne')] at h2
    exact h2
  have key : ∀ d, IsCut 2 (S41.Cut.raw (chg 2 hWin (mulChart (a : ℂ)) h, c)) d → (∀ s m q, (d s).out m = some q → q.2 ∈ G) ∧
      SeamMatched 2 (d .left) .right (d .right) .left := fun d hd => by
    obtain ⟨τ, d', hd', e, u1, u2⟩ := dil_cut ha h c hd
    refine ⟨fun s m q hq => H.even d' hd' s m q ((e s).1 ▸ hq), ?_⟩
    obtain ⟨s1, s2, s3⟩ := H.seam d' hd'
    rw [(e .left).1] at s1
    rw [(e .right).1] at s2
    refine ⟨s1, s2, fun m m' x y hm hm' hx hy => ?_⟩
    have h3 := s3 m m' x y (by rw [(e .left).1]; exact hm) (by rw [(e .right).1]; exact hm') hx hy
    rw [(e .left).1, (e .right).1, (e .left).2, (e .right).2, u1, u2, τ.injective.eq_iff] at h3
    exact h3
  refine ⟨hc, hn, (hG.dil a ha h).2 hh, ?_, ?_, fun d hd => (key d hd).1, fun d hd => (key d hd).2⟩
  · have m1 : MeasurableSet c.realTrace := by
      have : IsClosed c.realTrace := by
        exact (N9_8.isClosed_trace c).preimage N8_1Fin.continuous_realPt
      exact this.measurableSet
    have h1 := H.con
    rw [real_map ha] at h1
    have h2 := ((P291.cr_dil (hG.nice h hh).cg ha).2 (c.realTrace \ {0}) (fun x hx => hx.2) (m1.diff (measurableSet_singleton _)))
    have h3 : cr (chg 2 hWin (mulChart (a : ℂ)) h) (c.realTrace \ {0}) = 0 := by
      rw [h2]; exact measure_mono_null (image_mono sdiff_subset) h1
    refine measure_mono_null (t := (c.realTrace \ {0}) ∪ {0}) (fun x hx => ?_) (measure_union_null h3 (P291.cr_off _))
    by_cases h0 : x = 0
    · exact Or.inr h0
    · exact Or.inl ⟨hx, h0⟩
  · obtain ⟨d, hd⟩ := H.list
    have e1 : c = (c.map (mul (a : ℂ))).map (mul (((a⁻¹ : ℝ) : ℂ))) := by
      have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
      push_cast
      rw [N73_1Fin.map_map_univ _ (continuous_mulSph ha0) (continuous_mulSph (inv_ne_zero ha0))]
      show c = c.map (mul ((a : ℂ)⁻¹) ∘ mul (a : ℂ))
      rw [mulSph_comp, inv_mul_cancel₀ ha0, mulSph_one]
      exact (N1_1.map_id _).symm
    have hd2 : IsCut 2 (S41.Cut.raw (chg 2 hWin (mulChart ((a⁻¹ : ℝ) : ℂ)) (chg 2 hWin (mulChart (a : ℂ)) h), c.map (mul (a : ℂ)))) d := by
      have := P291.dil_inv ha h
      rw [this]; exact hd
    obtain ⟨-, d', hd', -⟩ := dil_cut (inv_pos.2 ha) _ _ hd2
    rw [← e1] at hd'
    exact ⟨d', hd'⟩

end CriticalFK.P432
