import CriticalFK.P1648
import CriticalFK.P1645Final

/-! P1338: two least lengths of one side of one caller are equal from some size on, or their difference tends to infinity (`Sp`).
What is used of one typical sample is collected in `Good`. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1338
open I01 S08 P965 P1153 P1374 P1644 P1645

/-- Equal from some size on, or infinitely far apart. -/
def Sp (x y : ℕ → ℤ) : Prop :=
  (∀ᶠ j in atTop, x j = y j) ∨ Tendsto (fun j => x j - y j) atTop atTop ∨ Tendsto (fun j => y j - x j) atTop atTop

section sp
variable {x y x' y' u : ℕ → ℤ}

theorem Sp.refl (x : ℕ → ℤ) : Sp x x := .inl (.of_forall fun _ => rfl)

theorem Sp.symm (h : Sp x y) : Sp y x := by
  rcases h with h | h | h
  · exact .inl (h.mono fun _ h => h.symm)
  · exact .inr (.inr h)
  · exact .inr (.inl h)

theorem Sp.congr (h : Sp x y) (e : ∀ᶠ j in atTop, x j = x' j) (e' : ∀ᶠ j in atTop, y j = y' j) : Sp x' y' := by
  rcases h with h | h | h
  · exact .inl (by filter_upwards [h, e, e'] with j a b c; omega)
  · exact .inr (.inl (h.congr' (by filter_upwards [e, e'] with j b c; rw [b, c])))
  · exact .inr (.inr (h.congr' (by filter_upwards [e, e'] with j b c; rw [b, c])))

/-- Only the difference counts. -/
theorem Sp.of_sub (h : Sp x y) (e : ∀ᶠ j in atTop, x' j - y' j = x j - y j) : Sp x' y' := by
  rcases h with h | h | h
  · exact .inl (by filter_upwards [h, e] with j a b; omega)
  · exact .inr (.inl (h.congr' (by filter_upwards [e] with j b; omega)))
  · exact .inr (.inr (h.congr' (by filter_upwards [e] with j b; omega)))

/-- The difference with the other sign. -/
theorem Sp.of_neg (h : Sp x y) (e : ∀ᶠ j in atTop, x' j - y' j = y j - x j) : Sp x' y' := h.symm.of_sub e

/-- Order of two such sequences. -/
theorem Sp.cases (h : Sp x y) : (∀ᶠ j in atTop, x j = y j) ∨ (∀ N : ℤ, ∀ᶠ j in atTop, y j + N ≤ x j) ∨ ∀ N : ℤ, ∀ᶠ j in atTop, x j + N ≤ y j := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl fun N => (h.eventually_ge_atTop N).mono fun j hj => by omega)
  · exact .inr (.inr fun N => (h.eventually_ge_atTop N).mono fun j hj => by omega)

/-- A sharp difference is good, if it is 0 as soon as it is constant. -/
theorem sp_of_sharp (h : Sharp fun j => x j - y j) (h0 : Fixed (fun j => x j - y j) → ∀ᶠ j in atTop, x j = y j) : Sp x y := by
  rcases h with h | h | h
  · exact .inl (h0 h)
  · exact .inr (.inl h)
  · exact .inr (.inr ((tendsto_neg_atBot_atTop.comp h).congr fun j => by simp))
end sp

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n a : S12.Address} {v : S12.PrimaryNode} {h : ℕ}

/-- What is used of one typical sample and choice of marks. -/
structure Good (p : PrimaryData Ω) (ω : Ω) (h : ℕ) (m : MosaicMarks) : Prop where
  env : P1647.Env p ω h m
  line : P1680.Site p ω h m
  ring : P1681.Site p ω h m
  three : Set3 p ω m

/-- **Almost every sample is good.** -/
theorem good_ae (hT : S48.TreeExists) (hF : S48.FanTheorem) (hp : Extraction p) (hm : HasMosaicLimits p) (h : ℕ) :
    ∀ᵐ z ∂(p.law.prod mosaicMarkLaw), eventuallyAdmissible p z.1 h z.2 → Good p z.1 h z.2 := by
  have h1 := P1674.Gap1_of hT hF
  have h2 := P1675.Gap2_of
  have h0 := P1648.tame_false hT hF
  have hS : SeenTame true := P1681.Gap8_of hT hF h0
  have X : P964.Ext p := by
    rcases hp with hp | ⟨n, hp⟩
    · exact P964.ext_raw hT hF ⟨hp, hm⟩
    · exact P964.ext_exact hT hF hp
  have := X.prob
  have := P657.seeds_probability
  have : SFinite mosaicMarkLaw := by unfold mosaicMarkLaw; infer_instance
  have hb : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, SliceBalance p z.1 := Measure.quasiMeasurePreserving_fst.ae (X.mesh.mono fun ω h => h.2.2.2.2)
  filter_upwards [set3_ae hT hF hp hm, hb, h0 Ω p hp hm h, P1681.generic_ae p X.finite h, setting_ae hT hF hS hp hm h, P1648.tops_fixed hT hF Ω p hp hm h,
    P1680.site_ae hT hF h1 (P1645.equal_of hT hF h1) (P1677.Gap4_of P1676.Gap3_of h2) (P1679.Gap6_of hT hF P1678.Gap5_of) h2 hp hm h]
    with z g1 g2 g3 g4 g5 g6 g7 ha
  exact ⟨⟨g5 ha, ha, fun n t u s => g6 ha n t u s⟩, g7 ha, ⟨g1.ready, g2, ha, g3 ha, g4⟩, g1⟩

section lows
variable (G : Good p ω h m)
include G

theorem Good.node (hn : Here p ω n) : ∃ a v, (p.limit ω).tree a = .inr v ∧ P873.Follows p ω n a := by
  obtain ⟨a, v, h1, h2⟩ := follow G.line.ready.base n hn
  exact ⟨a, v, h1, h2⟩

variable (hv : (p.limit ω).tree a = .inr v) (hf : P873.Follows p ω n a)
include hv hf

/-- A window has a positive limit; without a window the least length is 0. -/
theorem Good.window {t u : MosaicTime} (ht : IsCut h n t) (hu : IsCut h n u) (s : F14.Side) :
    ((∀ᶠ j in atTop, lowAt (fun j => p.finite j ω) p.scale h m n t u s j = 0) ∧ limLow h m (path v) s t u = 0) ∨
    (0 < limLow h m (path v) s t u ∧ ∃ f f' x y, Win p ω a v f f' x y ∧
      ∀ᶠ j in atTop, lowAt (fun j => p.finite j ω) p.scale h m n t u s j = mn p ω a f f' (num s) j) := by
  have hlim := (G.line.lows n a v hv hf).2 s t u ht hu
  rcases window_or G.three hv hf G.env.adm ht hu s with ev | ⟨f, f', x, y, W, ev⟩
  · exact .inl ⟨ev, tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (ev.mono fun j hj => by simp [hj]))⟩
  · obtain ⟨m', hm, h2⟩ := mn_limit G.three.ready.base hv (G.three.fine a v hv) W (num s)
    refine .inr ⟨?_, f, f', x, y, W, ev⟩
    rw [tendsto_nhds_unique hlim (h2.congr' (ev.mono fun j hj => by simp only [hj, Int.cast_natCast]))]
    exact hm

theorem Good.low_nonneg {t u : MosaicTime} (ht : IsCut h n t) (hu : IsCut h n u) (s : F14.Side) : 0 ≤ limLow h m (path v) s t u := by
  rcases G.window hv hf ht hu s with ⟨-, h⟩ | ⟨h, -⟩
  · exact h.ge
  · exact h.le

/-- Equal limits, equal least lengths. -/
theorem Good.low_eq {t u t' u' : MosaicTime} (ht : IsCut h n t) (hu : IsCut h n u) (ht' : IsCut h n t') (hu' : IsCut h n u') (s : F14.Side)
    (he : limLow h m (path v) s t u = limLow h m (path v) s t' u') :
    ∀ᶠ j in atTop, lowAt (fun j => p.finite j ω) p.scale h m n t u s j = lowAt (fun j => p.finite j ω) p.scale h m n t' u' s j := by
  have hlim := (G.line.lows n a v hv hf).2 s t u ht hu
  have hlim' := (G.line.lows n a v hv hf).2 s t' u' ht' hu'
  rcases G.window hv hf ht hu s with ⟨e, l⟩ | ⟨l, f, f', x, y, W, e⟩ <;> rcases G.window hv hf ht' hu' s with ⟨e', l'⟩ | ⟨l', g, g', x', y', W', e'⟩
  · filter_upwards [e, e'] with j r1 r2; rw [r1, r2]
  · exact absurd (l ▸ he) l'.ne
  · exact absurd (l' ▸ he) l.ne'
  · have l1 : Tendsto (fun j => (mn p ω a f f' (num s) j : ℝ) / p.scale j) atTop (𝓝 (limLow h m (path v) s t u)) :=
      hlim.congr' (e.mono fun j hj => by simp only [hj, Int.cast_natCast])
    have l2 : Tendsto (fun j => (mn p ω a g g' (num s) j : ℝ) / p.scale j) atTop (𝓝 (limLow h m (path v) s t' u')) :=
      hlim'.congr' (e'.mono fun j hj => by simp only [hj, Int.cast_natCast])
    rw [← he] at l2
    have F := G.three.fine a v hv
    have g := G.three.ready.base
    filter_upwards [e, e', not_frequently.1 (no_less g hv F W W' (num s) l1 l2), not_frequently.1 (no_less g hv F W' W (num s) l2 l1)] with j q1 q2 q3 q4
    rw [q1, q2]; omega

omit hf in
/-- The sides at the start have positive limits. -/
theorem Good.start_pos (hf : P873.Follows p ω n a) (s : F14.Side) : 0 < limLow h m (path v) s .start .start := by
  rcases window_or G.three hv hf G.env.adm (.start : IsCut h n .start) .start s with ev | ⟨f, f', x, y, W, ev⟩
  · -- the length itself, seen as a window of one step
    have hc := P1680.here_of G.line hf
    obtain ⟨f, x, C, e⟩ := cut_all G.three hv hf hc (G.env.adm.mono fun j hj => hj.2.1) (.start : IsCut h n .start)
    have W : Win p ω a v f f x x := ⟨C, C, .of_forall fun _ => le_rfl⟩
    obtain ⟨m', hm, h2⟩ := mn_limit G.three.ready.base hv (G.three.fine a v hv) W (num s)
    have hlim := (G.line.lows n a v hv hf).2 s .start .start .start .start
    rw [tendsto_nhds_unique hlim (h2.congr' ?_)]
    · exact hm
    · filter_upwards [hc, hf, e] with j ⟨c, r0⟩ r r1
      simp only [lowAt, r1.1]
      rw [low_mn r0 r r1.2 s]; simp
  · rcases G.window hv hf (.start : IsCut h n .start) .start s with ⟨e', -⟩ | ⟨l, -⟩
    · exfalso
      obtain ⟨m', hm, h2⟩ := mn_limit G.three.ready.base hv (G.three.fine a v hv) W (num s)
      have h3 : Tendsto (fun j => (mn p ω a f f' (num s) j : ℝ) / p.scale j) atTop (𝓝 0) :=
        tendsto_const_nhds.congr' (by filter_upwards [ev, e'] with j r1 r2; have : (mn p ω a f f' (num s) j : ℤ) = 0 := r1.symm.trans r2
                                      have : mn p ω a f f' (num s) j = 0 := by exact_mod_cast this
                                      simp [this])
      exact hm.ne (tendsto_nhds_unique h3 h2)
    · exact l
end lows

/-- A tame sequence is sharp. -/
theorem Good.sharp (G : Good p ω h m) {y : ℕ → ℤ} (hy : P1647.KK p ω h m n y) : Sharp y := (P1647.cls G.env.set n).sharp hy

/-- **Two least lengths.** -/
theorem Good.lows_sp (G : Good p ω h m) (hn : Here p ω n) {t u t' u' : MosaicTime} (ht : IsCut h n t) (hu : IsCut h n u) (ht' : IsCut h n t')
    (hu' : IsCut h n u') (s : F14.Side) : Sp (lowAt (fun j => p.finite j ω) p.scale h m n t u s) (lowAt (fun j => p.finite j ω) p.scale h m n t' u' s) := by
  obtain ⟨a, v, hv, hf⟩ := G.node hn
  refine sp_of_sharp (G.sharp (n := n) (.sub (.low ht hu) (.low ht' hu'))) fun hx => G.low_eq hv hf ht hu ht' hu' s ?_
  have h1 := (G.line.lows n a v hv hf).2 s t u ht hu
  have h2 := (G.line.lows n a v hv hf).2 s t' u' ht' hu'
  have h3 := fixed_limit G.line.ready.base.scale hx
  refine sub_eq_zero.1 (tendsto_nhds_unique ((h1.sub h2).congr fun j => ?_) h3)
  push_cast; ring

/-- A least length and 0. -/
theorem Good.low_zero (G : Good p ω h m) (hn : Here p ω n) {t u : MosaicTime} (ht : IsCut h n t) (hu : IsCut h n u) (s : F14.Side) :
    Sp (lowAt (fun j => p.finite j ω) p.scale h m n t u s) fun _ => 0 := by
  obtain ⟨a, v, hv, hf⟩ := G.node hn
  refine sp_of_sharp (G.sharp (n := n) (.sub (.low ht hu) (.const n 0))) fun hx => ?_
  have h1 := (G.line.lows n a v hv hf).2 s t u ht hu
  have h3 := fixed_limit G.line.ready.base.scale hx
  have h4 : limLow h m (path v) s t u = 0 := tendsto_nhds_unique (h1.congr fun j => by simp) h3
  rcases G.window hv hf ht hu s with ⟨e, -⟩ | ⟨l, -⟩
  · exact e
  · exact absurd h4 l.ne'

end CriticalFK.P1338
#print axioms CriticalFK.P1338.good_ae
