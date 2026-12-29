import CriticalFK.P1894Moves
import CriticalFK.P1894Draw
import CriticalFK.P1895Copies
import CriticalFK.P598Glue

/-! P1894: the pool of a spot, and what it shows: copies of a frame with the same fields in the window and the same pool have the same directions there. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1894
open I01 P557 P701 P1602 P1759
open S10 (Occurs walls ValidSystem AuxiliaryField WallSystem)
open P1018 (mapSystem mapWall)

/-- Keys of seeds and numbers of loops. -/
def num : SeedKey ≃ ℕ := Classical.choice inferInstance

/-- Loop with key k has infinity on its left (right) in the signed field. -/
def Lft (a : Spot) (k : SeedKey) (u : P1759.Frame) : Prop := Up (view a) (sys a u.2.1) (num k)
def Rgt (a : Spot) (k : SeedKey) (u : P1759.Frame) : Prop := Dn (view a) (sys a u.2.1) (num k)

theorem sys_measurable (mw : Measurable (walls false)) (a : Spot) : Measurable (sys a) := (P1063.measurable_mapSystem (seen a)).comp mw

theorem lft_set (mw : Measurable (walls false)) (a : Spot) (k : SeedKey) : MeasurableSet {u | Lft a k u} :=
  ((sys_measurable mw a).comp measurable_snd.fst) (up_set (view a) (num k))
theorem rgt_set (mw : Measurable (walls false)) (a : Spot) (k : SeedKey) : MeasurableSet {u | Rgt a k u} :=
  ((sys_measurable mw a).comp measurable_snd.fst) (dn_set (view a) (num k))

/-- **The pool of the directions at a spot.** -/
def pool (mw : Measurable (walls false)) (a : Spot) : Kernel P1759.Frame Seeds := draw (lft_set mw a) (rgt_set mw a)

instance pool_markov (mw : Measurable (walls false)) (a : Spot) : IsMarkovKernel (pool mw a) := draw_markov _ _

/-- The seeds show the directions. -/
def Tells (a : Spot) (s : Seeds) (u : P1759.Frame) : Prop := ∀ k, (Lft a k u → s k < 1/2) ∧ (Rgt a k u → 1/2 ≤ s k)

theorem tells_ae (mw : Measurable (walls false)) (a : Spot) (u : P1759.Frame) : ∀ᵐ s ∂pool mw a u, Tells a s u :=
  draw_shows _ _ fun _ h h' => up_dn h h'

theorem tells_set (mw : Measurable (walls false)) (a : Spot) : MeasurableSet {r : Seeds × P1759.Frame | Tells a r.1 r.2} := by
  simp only [Tells, ofPred_forall]
  refine .iInter fun k => ?_
  have h : Measurable fun r : Seeds × P1759.Frame => r.1 k := (measurable_pi_apply k).comp measurable_fst
  exact ((measurable_snd (lft_set mw a k)).imp (measurableSet_lt h measurable_const)).inter
    ((measurable_snd (rgt_set mw a k)).imp (measurableSet_le measurable_const h))

/-- **Two frames with the same loops of J in the window and the same seeds have the same directions there.** -/
theorem same_directions {a : Spot} {u u' : P1759.Frame} (g : Good u) (g' : Good u') (h : P209.SameIn (onSphere a.win) (walls false u.1.1.2) (walls false u'.1.1.2))
    {s : Seeds} (t : Tells a s u) (t' : Tells a s u') : SameDirections a.win u u' := by
  have key : ∀ {u u' : P1759.Frame}, Good u → Good u' →
      (∀ W, Occurs (walls false u.1.1.2) W → W.loop.trace ⊆ onSphere a.win → ∃ V, Occurs (walls false u'.1.1.2) V ∧ V.loop.trace = W.loop.trace) →
      ∀ W, Occurs (walls false u.2.1) W → W.loop.trace ⊆ onSphere a.win → ∃ X, Occurs (walls false u'.2.1) X ∧ X.loop.trace = W.loop.trace := by
    intro u u' g g' h W hW hU
    obtain ⟨Y, hY, e⟩ := g.back W hW
    obtain ⟨V, hV, e2⟩ := h Y hY (e ▸ hU)
    obtain ⟨X, hX, e3⟩ := g'.fwd V hV
    exact ⟨X, hX, e3.trans (e2.trans e.symm)⟩
  have hm : Match a.win (walls false u.2.1) (walls false u'.2.1) :=
    ⟨key g g' fun W hW hU => (h.1 W hW hU).imp fun V hV => ⟨hV.1, (congrArg ST3.Loop.trace hV.2.1).symm⟩,
      key g' g fun W hW hU => (h.2 W hW hU).imp fun V hV => ⟨hV.1, congrArg ST3.Loop.trace hV.2.1⟩⟩
  intro W W' hW hW' e hU
  have vW := (g.signed.1 W hW).1
  have vW' := (g'.signed.1 W' hW').1
  obtain ⟨n, hn⟩ := hW
  obtain ⟨m, hm'⟩ := hW'
  have hX : sys a u.2.1 n = some (mapWall (seen a) W) := (P1063.mapSystem_eq_some (seen a)).2 ⟨W, hn, rfl⟩
  have hX' : sys a u'.2.1 m = some (mapWall (seen a) W') := (P1063.mapSystem_eq_some (seen a)).2 ⟨W', hm', rfl⟩
  have v := P1063.mapSystem_valid (seen a) g.signed
  have v' := P1063.mapSystem_valid (seen a) g'.signed
  obtain ⟨k, hk⟩ := has_number v hX (V := view a) (by rw [map_trace]; exact (seen_inside a _).2 hU)
  have hk' := has_move v v' (match_seen a hm) hX hX' (by rw [map_trace, map_trace, e]) hk
  rw [← num.apply_symm_apply k] at hk hk'
  have t1 := t (num.symm k)
  have t2 := t' (num.symm k)
  rw [left_iff vW vW' e (pole_off hU)]
  constructor
  · intro hp
    by_contra hq
    exact absurd (t1.1 ⟨n, hk, _, hX, (map_left a vW).2 hp⟩) (not_lt.2 (t2.2 ⟨m, hk', _, hX', fun h => hq ((map_left a vW').1 h)⟩))
  · intro hp
    by_contra hq
    exact absurd (t2.1 ⟨m, hk', _, hX', (map_left a vW').2 hp⟩) (not_lt.2 (t1.2 ⟨n, hk, _, hX, fun h => hq ((map_left a vW).1 h)⟩))

/-- Clause `shows`. -/
theorem pool_shows {μ : Measure P1759.Frame} (mw : Measurable (walls false)) (a : Spot) {G : Set AuxiliaryField}
    (hG : ∀ᵐ u ∂μ, Good u ∧ u.1.1.2 ∈ G)
    (hs : ∀ J ∈ G, ∀ J' ∈ G, S10.localField a.win J = S10.localField a.win J' → P209.SameIn (onSphere a.win) (walls false J) (walls false J'))
    {P : Type} [MeasurableSpace P] [StandardBorelSpace P] (κ : Kernel P1759.Frame P) [IsMarkovKernel κ] :
    OnCopies μ a.win (κ ×ₖ pool mw a) fun ω => ∀ s t, SameDirections a.win (ω s) (ω t) := by
  intro hfin b
  have mf : Measurable (frameData a.win) := (P589.localFields_measurable a.win).comp measurable_fst.fst
  have mb : Measurable b := (mf.comp measurable_fst).prodMk measurable_snd
  have h1 : ∀ᵐ q ∂(μ ⊗ₘ (κ ×ₖ pool mw a)), Tells a (b q).2.2 q.1 := by
    have hset : MeasurableSet {q : P1759.Frame × (P × Seeds) | Tells a q.2.2 q.1} := (measurable_snd.snd.prodMk measurable_fst) (tells_set mw a)
    by_cases hsf : SFinite μ
    · refine Measure.ae_compProd_of_ae_ae hset (ae_of_all _ fun u => ?_)
      rw [Kernel.prod_apply]
      exact Measure.quasiMeasurePreserving_snd.ae (tells_ae mw a u)
    · rw [Measure.compProd_of_not_sfinite _ _ hsf]; simp
  have hm : MeasurableSet {r : (S15.LocalPair a.win × (P × Seeds)) × P1759.Frame | Tells a r.1.2.2 r.2} :=
    (measurable_fst.snd.snd.prodMk measurable_snd) (tells_set mw a)
  filter_upwards [P598.copies_typical (μ ⊗ₘ (κ ×ₖ pool mw a)) mb (p := fun l u => Tells a l.2.2 u) h1 hm,
    P1895.copies_good (κ ×ₖ pool mw a) hG] with l h2 h3
  filter_upwards [h2, h3] with ω h4 h5 s t
  exact same_directions (h5 s t).1.1 (h5 t s).1.1 (hs _ (h5 s t).1.2 _ (h5 t s).1.2 (h5 s t).2) (h4 s) (h4 t)

end CriticalFK.P1894
