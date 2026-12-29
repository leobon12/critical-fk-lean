import CriticalFK.P1178Defs

/-! P1178: change the unit of a request while keeping exactly the same jump list. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1178
open S48 I01

theorem jumpIndices_eq {x : PalmSample} {a : S12.Address} {P B : ℝ} {ε ε' : ℚ}
    (h : ∀ e ∈ requestTrace x a,
      (ε : ℝ) * P < stepSize e.step ↔ (ε' : ℝ) * B < stepSize e.step) (f : Bool) :
    jumpIndices x a P ε f = jumpIndices x a B ε' f := by
  unfold jumpIndices
  congr 1
  funext i
  cases he : (requestTrace x a)[i]? with
  | none => rfl
  | some e =>
    have hh := h e (List.mem_of_getElem? he)
    cases hs : e.step <;> simp only [hs, stepSize, Nat.cast_max] at hh <;>
      simp only [Option.map_some, hs, Nat.cast_max, hh]

/-- A positive margin makes the second rational cutoff a change of units only. -/
theorem two_units {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}
    {a b : S12.Address} {Λ r : ℝ} (hP : Tendsto p.scale atTop atTop) (hr : 0 < r)
    (hB : Tendsto (fun j => (palmBlue (p.finite j ω) : ℝ) / p.scale j) atTop (𝓝 r))
    (hreq : ScaleRequestAt p ω a b Λ) : RequestAt p ω a b Λ := by
  obtain ⟨f, ε, rank, t, η, hε, hη, ht0, ht, hev⟩ := hreq
  have hεR : (0 : ℝ) < ε := by exact_mod_cast hε
  obtain ⟨ε', h1, h2⟩ := exists_rat_btwn
    (show (ε : ℝ) / r < (ε + η / 2) / r from
      (div_lt_div_iff_of_pos_right hr).mpr (by linarith))
  have hε' : 0 < ε' := by
    have : (0 : ℝ) < ε' := (div_pos hεR hr).trans h1
    exact_mod_cast this
  have h3 : (ε : ℝ) < ε' * r := (div_lt_iff₀ hr).mp h1
  have h4 : (ε' : ℝ) * r < ε + η / 2 := (lt_div_iff₀ hr).mp h2
  have hlim := ((hB.const_mul (ε' : ℝ)).sub_const (ε : ℝ)).abs
  have hclose : ∀ᶠ j in atTop,
      |(ε' : ℝ) * ((palmBlue (p.finite j ω) : ℝ) / p.scale j) - ε| < η := by
    apply hlim.eventually_lt_const
    rw [abs_of_pos (sub_pos.mpr h3)]
    linarith
  refine ⟨f, ε, ε', rank, rank, t, η, hε, hε', hη, ht0, ht, ?_⟩
  filter_upwards [hev, hclose, hP.eventually_gt_atTop 0]
    with j ⟨hgap, s, e, c, hsel, hs, hst, hc, hd⟩ hclose hPj
  have hb : |(ε' : ℝ) * (palmBlue (p.finite j ω) : ℝ) - ε * p.scale j| < η * p.scale j := by
    have hh : (ε' : ℝ) * (palmBlue (p.finite j ω) : ℝ) - ε * p.scale j =
        ((ε' : ℝ) * ((palmBlue (p.finite j ω) : ℝ) / p.scale j) - ε) * p.scale j := by
      field_simp
    rw [hh, abs_mul, abs_of_pos hPj]
    exact mul_lt_mul_of_pos_right hclose hPj
  have heq : jumpIndices (p.finite j ω) a (p.scale j) ε f =
      jumpIndices (p.finite j ω) a (palmBlue (p.finite j ω)) ε' f := by
    apply jumpIndices_eq
    intro d hd
    have hg := hgap d hd
    have hb' := abs_lt.mp hb
    by_cases hbig : (ε : ℝ) * p.scale j < stepSize d.step
    · rw [abs_of_pos (sub_pos.mpr hbig)] at hg
      exact iff_of_true hbig (by linarith)
    · have hn := not_lt.mp hbig
      rw [abs_of_nonpos (sub_nonpos.mpr hn)] at hg
      exact iff_of_false hbig (by linarith)
  refine ⟨hgap, s, e, c, hsel, ?_, hs, hst, hc, hd⟩
  simpa only [requestJump, heq] using hsel

/-- A present blue root has the perimeter read by `palmBlue`. -/
theorem blue_perimeter {x : PalmSample} {c} (hc : finiteCaller x [] = some c) :
    c.disk.filling.1 = palmBlue x := by
  unfold finiteCaller at hc
  obtain ⟨pair, hp, hc⟩ := Option.bind_eq_some_iff.mp hc
  cases Option.some.inj hc
  unfold embeddedCut at hp
  obtain ⟨q, hq, hp⟩ := Option.bind_eq_some_iff.mp hp
  split_ifs at hp with h
  cases Option.some.inj hp
  rfl

theorem blue_tendsto {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z]
    {T : TreeSpace Ω} {Φ : FanSpace T Z} {P : ℕ → ℝ} {x : ℕ → PalmSample}
    {q : ℝ × (Bool → Z)} {e : Bool → S08.SphereClosureMap}
    {H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere}
    (hp : P660.PlacedAt Φ P x q e H) :
    Tendsto (fun j => (palmBlue (x j) : ℝ) / P j) atTop (𝓝 q.1) := by
  have h := P660.perAt_tendsto hp false []
  have hh : q.1 * Φ.size (q.2 false) [] = q.1 := by simp [FanSpace.size, FanSpace.sizeFrom]
  rw [hh] at h
  refine h.congr' ?_
  filter_upwards [(hp 1 one_pos).2 false []] with j ⟨c, hc, _⟩
  rw [P660.perAt_eq hc, blue_perimeter hc]

end CriticalFK.P1178
#print axioms CriticalFK.P1178.two_units
#print axioms CriticalFK.P1178.blue_tendsto
