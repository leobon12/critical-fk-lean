import CriticalFK.P1645Defs
import CriticalFK.P1644

/-! P1645: `EqualLows` follows from `LowsConverge` by the comparison of two windows in P1644; the image map in `ChainLaw` is measurable. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1645
open I01 S08 P965 P1153 P1374 P1644

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n a : S12.Address} {v : S12.PrimaryNode} {h : ℕ}

/-- A side minimum is 0 from some size on, or the least length over a window between two cuts. -/
theorem window_or (S : Set3 p ω m) (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a) (hadm : eventuallyAdmissible p ω h m)
    {t u : MosaicTime} (ht : IsCut h n t) (hu : IsCut h n u) (s : F14.Side) :
    (∀ᶠ j in atTop, lowAt (fun j => p.finite j ω) p.scale h m n t u s j = 0) ∨
    ∃ f f' x y, Win p ω a v f f' x y ∧ ∀ᶠ j in atTop, lowAt (fun j => p.finite j ω) p.scale h m n t u s j = mn p ω a f f' (num s) j := by
  have g := S.ready.base
  have hc : ∀ᶠ j in atTop, ∃ c, mosaicCaller (p.finite j ω) n = some c := by
    filter_upwards [hf, call_ev g hv] with j h1 ⟨c, hc⟩ using ⟨c, h1.trans hc⟩
  have hV := hadm.mono fun j hj => hj.2.1
  obtain ⟨f, x, C, e⟩ := cut_all S hv hf hc hV ht
  obtain ⟨f', y, C', e'⟩ := cut_all S hv hf hc hV hu
  have ev : ∀ᶠ j in atTop, lowAt (fun j => p.finite j ω) p.scale h m n t u s j = mn p ω a f f' (num s) j := by
    filter_upwards [hc, hf, e, e'] with j ⟨c, r0⟩ r r1 r2
    simp only [lowAt, r1.1, r2.1]
    rw [low_mn r0 r r2.2 s]
  by_cases hlt : ∃ᶠ j in atTop, f' j < f j
  · left
    filter_upwards [ev, P1513.order_persist g hv C'.fin C.fin hlt] with j h1 h2
    rw [h1]
    refine Int.natCast_eq_zero.2 (Nat.sInf_eq_zero.2 (.inr (eq_empty_of_forall_notMem ?_)))
    rintro k ⟨i, h3, h4, -⟩
    omega
  · exact .inr ⟨f, f', x, y, ⟨C, C', (not_frequently.1 hlt).mono fun j hj => not_lt.1 hj⟩, ev⟩

/-- **`EqualLows` from the limits.** -/
theorem equal_of (hT : S48.TreeExists) (hF : S48.FanTheorem) (hL : LowsConverge) : EqualLows := by
  intro Ω _ p hp hm h
  filter_upwards [set3_ae hT hF hp hm, hL Ω p hp hm h] with z S hz hadm n a v hv hf s t u ht hu
  have g := S.ready.base
  have hlim := (hz hadm n a v hv hf).2 s
  have F := S.fine a v hv
  -- a window has a positive limit
  have pos : ∀ {t u f f' x y}, IsCut h n t → IsCut h n u → Win p z.1 a v f f' x y →
      (∀ᶠ j in atTop, lowAt (fun j => p.finite j z.1) p.scale h z.2 n t u s j = mn p z.1 a f f' (num s) j) →
      0 < limLow h z.2 (path v) s t u ∧ Tendsto (fun j => (mn p z.1 a f f' (num s) j : ℝ) / p.scale j) atTop (𝓝 (limLow h z.2 (path v) s t u)) := by
    intro t u f f' x y ht hu W ev
    have h1 : Tendsto (fun j => (mn p z.1 a f f' (num s) j : ℝ) / p.scale j) atTop (𝓝 (limLow h z.2 (path v) s t u)) :=
      (hlim t u ht hu).congr' (ev.mono fun j hj => by simp only [hj, Int.cast_natCast])
    obtain ⟨m, hm, h2⟩ := mn_limit g hv F W (num s)
    exact ⟨tendsto_nhds_unique h2 h1 ▸ hm, h1⟩
  have zero : ∀ {t u}, IsCut h n t → IsCut h n u → (∀ᶠ j in atTop, lowAt (fun j => p.finite j z.1) p.scale h z.2 n t u s j = 0) →
      limLow h z.2 (path v) s t u = 0 := fun ht hu ev =>
    tendsto_nhds_unique (hlim _ _ ht hu) (tendsto_const_nhds.congr' (ev.mono fun j hj => by simp [hj]))
  refine ⟨fun h0 => ?_, fun t' u' ht' hu' he => ?_⟩
  · rcases window_or S hv hf hadm ht hu s with ev | ⟨f, f', x, y, W, ev⟩
    · exact ⟨0, ev⟩
    · exact absurd h0 (pos ht hu W ev).1.ne'
  · rcases window_or S hv hf hadm ht hu s with ev | ⟨f, f', x, y, W, ev⟩ <;>
      rcases window_or S hv hf hadm ht' hu' s with ev' | ⟨f₂, f₂', x₂, y₂, W₂, ev'⟩
    · exact ⟨0, by filter_upwards [ev, ev'] with j q1 q2; simp only [q1, q2, sub_self]⟩
    · exact absurd (he ▸ zero ht hu ev) (pos ht' hu' W₂ ev').1.ne'
    · exact absurd (he ▸ zero ht' hu' ev') (pos ht hu W ev).1.ne'
    · have l1 := (pos ht hu W ev).2
      have l2 := (pos ht' hu' W₂ ev').2
      rw [← he] at l2
      refine ⟨0, ?_⟩
      filter_upwards [ev, ev', not_frequently.1 (no_less g hv F W W₂ (num s) l1 l2), not_frequently.1 (no_less g hv F W₂ W (num s) l2 l1)]
        with j q1 q2 q3 q4
      simp only [q1, q2]
      omega

/-- The path of a corner path and a length is a measurable reading: the image in `ChainLaw` is no junk value. -/
theorem limPath_measurable : Measurable fun q : S07.CornerPath × ℝ => P661.limPath q.1 q.2 := by
  apply GMCTilings.CadlagPath.measurable_of_forall_eval
  intro t
  have ht : Measurable fun q : S07.CornerPath × ℝ => (q.1, Real.toNNReal q.2⁻¹ * t) :=
    measurable_fst.prodMk ((measurable_real_toNNReal.comp measurable_snd.inv).mul_const t)
  have h1 := P145.measurable_path_joint.comp ht
  have h2 : Measurable fun q : S07.CornerPath × ℝ => (![q.2 * (q.1.2.val (Real.toNNReal q.2⁻¹ * t)).1, q.2 * (q.1.2.val (Real.toNNReal q.2⁻¹ * t)).2] : Fin 2 → ℝ) := by
    refine Measurable.of_eval fun i => ?_
    fin_cases i
    · exact measurable_snd.mul h1.fst
    · exact measurable_snd.mul h1.snd
  exact (WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp h2

end CriticalFK.P1645
#print axioms CriticalFK.P1645.equal_of
