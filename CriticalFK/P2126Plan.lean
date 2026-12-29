import CriticalFK.P2126Births
import CriticalFK.P1192Plan

/-! PLAN of P2126: `P1192.Gap8` (labels and coins) from five independent facts, and from Gap1, Gap3, Gap4, Gap5 of the plan of
P1192, which give the convergence of the states at all births. Proved here: which seeds a free label may have in the limit
(`Close.seeds`), that these sets have positive mass and that marked labels of one pool have different limits for typical s
(`rare_null`, `holes_mass`, `places_apart`), the joint limit law (`label_limit`), density and all bookkeeping (`pool_law`).
One point differs from the comment at `P1192.Gap8`: the key contains the side of every exposed ring, and the side is the
direction of the loop of the ring; so only the coin of the central loop is random given one key. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped Classical ENNReal BoundedContinuousFunction
namespace CriticalFK.P2126
open I01 P564 P1192

/-- **FALSE AS TYPED**: the code c may restrict labels which are not in the key, through the target of a disk
which is kept whole and inherits its list. Replaced by `P2164.Gap1` (proved: `P2164.Gap1_repaired`); `P1192.Gap8` is proved without this text
in `P2126Final.lean`. The old description: EXACT LAW AT EVERY SIZE. Draw again the seeds `(2,K,k)` of labels which are not in the key, and the coin of the central
loop. A new value of label k of the pool K keeps code and key iff it is no slot of `Barred` (else the first caller which
finds it eligible gets the target k, which would then be in `c.key.marks`); the coin is read by no step, since the loops of
all exposed rings lie inside of the two disks. So these seeds are independent given the rest, each with its law
conditioned to `freeSeeds`. Best tool: `P1982Tape.lean` (`Retape`: whole charts with
equal seeds outside of kind 2, whose readers have the same targets, have equal callers, traces, states, marks: `caller_eq`,
`trace_eq`, `index_eq`, `marks_eq`). Others: `P1688.redraw`, `P1688.fair_pair`, `P1688.hit_le` (`P1688Law.lean`), `P1688Keep.lean`
(`caller_keep`, `data_keep`, `birth_keep`; here a caller of the SAME pool is kept too if its target is), `P564KeyCongr.lean`,
`P564KeyBorel.lean` (`rawChartKey_measurable`), `P1115.event_measurable`; for the coin `P659RootCoin.lean`, `P659FaceCoins.lean`.
Different births have different keys by the last clause of `finiteMosaicAdmissible`; `freeMean` has countably many values
(map, callers, target numbers), so it is Borel. -/
def Gap1 : Prop := OnBlockCharts fun p _ _ c => Started c → ∀ (bound j : ℕ) (κ : RawChartKey c) (S : Finset (S12.Address × ℕ)),
  (∀ e ∈ S, Free c e) → ∀ f : (S → ℝ) × Bool → ℝ, Measurable f → (∀ y, |f y| ≤ 1) →
    Measurable (freeMean c S f) ∧
    |∫ z, f (fun e => poolLabel (p.finite j z.1) e.1.1 e.1.2,centralCoin (p.finite j z.1)) ∂givenKey p c bound j κ -
      ∫ z, freeMean c S f (p.finite j z.1) ∂givenKey p c bound j κ| ≤
        2 * (givenKey p c bound j κ {z | ¬ ∀ e ∈ S, Born (p.finite j z.1) e.1}).toReal

/-- FEW FREE SEEDS ARE RARE. If z lies in the chart event and label k of a is not in the key, then the seed of this label
lies in `freeSeeds`; a new value of the seed for which the sample stays in the event lies in the same set. So the event that the set has mass below ε costs at most ε times the mass of the marks:
`P1688.hit_le` for every list of ranks, `P1302.boundedMarks_finite`, `P1192.box_finite`. -/
def Gap2 : Prop := OnBlockCharts fun p _ _ c => Started c → ∀ bound : ℕ, ∃ C : ℝ≥0∞, C < ∞ ∧ ∀ (j : ℕ) (e : S12.Address × ℕ) (ε : ℝ),
  Free c e → 0 < ε → finiteChartMeasure p c bound j {z | Born (p.finite j z.1) e.1 ∧
    seedLaw (freeSeeds c (p.finite j z.1) e.1 e.2) < ENNReal.ofReal ε} ≤ C * ENNReal.ofReal ε

/-- EVERY CALLER STARTS WITH A SWEEP. The pieces cover the sphere. A caller of the chart has perimeter of order P (it is a root,
or born at a jump above a positive cutoff), so for every small time δ it exposes, before δ, rings smaller than all cutoffs of the
chart. Their triangles lie in no jump piece and in no piece of a child, so a sweep of the same caller covers them; a sweep
which starts at a neutral mark or behind a designated jump starts later than some δ, with probability close to 1. Hence a
code without a sweep from `.start` has no mass in the limit, unless the caller is stopped by `.terminal a .start`; then
all triangles of its disk belong to this piece, and `PiecesDisjoint` excludes requests below it (they have triangles or a disk of
positive perimeter). Cover and location: `P1514*.lean`, `P1983Cover.lean`, `P1996Locate.lean`; chains `P1302Chain.lean`,
`P865*.lean`; small rings at the start: `S08.P5_11`, `P1160*.lean`. `P2121Good.lean` (`fine_exists`: a code with
limit mass has a good chart) and `P2121Prev.lean` (`prev`: what stands in front of a piece). No key and no limit law occurs. -/
def Gap3 : Prop := OnBlockCharts fun p _ _ c => ∀ bound, limitChartMeasure p c bound ≠ 0 → Started c

/-- COINS OF THE TERMINALS. The entry shows sign and direction of its caller at the birth (`terminalSign`). A root shows the central
loop. A caller born at a bridge is not positive: false. A caller born at a ring shows the direction of the loop of this ring, which
is the side of the step (`EmbeddedFace`: right iff the direction is true; `P659FaceCoins.lean`). The side is the same on all
realizations of the code, as `P1192.side_eq` for bridges (`P1192Side.lean`): the new active slot is the first or the last new outer slot of the
ring according to the side; the next piece of the mother consumes it, so it is the head of both of its input ports, and
`portSignature` shows whether it is the head or the last entry of the output port of the ring (or of its first and last
chunk). `Chained` gives the mother of the caller (`BornAt`) and which piece continues; a ring which no piece continues has no
mass in the limit. `ring_child` in `P2121Ring.lean`: a child born at a
ring has one mother in all charts. The same fact is needed in `P1192.Gap4` for the arc behind a ring. -/
def Gap4 : Prop := OnScales fun p c bound s => Chained p c bound s → ∀ t a u, requestAt c t = some (.terminal a u) →
  ∃ v, CoinFixed p c bound s (terminalRead c t) v

/-- COINS OF THE RANKED DISKS. The key contains the words of all sweeps with their sides (`keyWord`), in the blocks also the inner
sides. Entry number i belongs to one jump; the disk of a bridge shows false, the disk behind a ring the side of the ring. The
jumps of the limit paths have different sizes and there are infinitely many, so the jump with rank i has in the limit a fixed time, side and
sign; outside of the blocks the ranking by inner sides is the one by outer sides because the rings are balanced. Ranks:
`S09.P5_17`, `P656Frame.lean`, `P1590.lean` (`Sample.rank`), `P660.RankSet`; the same path argument as in `P1192.Gap6` and `Gap7`
(P2124), but nothing on states or labels is needed. -/
def Gap5 : Prop := OnScales fun p c bound s => (Surely p c bound s fun j z => SweepsBalanced c (p.finite j z.1) (p.scale j) z.2) →
  (∀ (b : Fin c.blocks) i, (compiledLayout c b).terminals.length ≤ i → ∃ v, CoinFixed p c bound s (cutRead c (some b) i) v) ∧
  ∀ i a u v, requestAt c i.unpair.1 = some (.sweep a u v) → (¬ ∃ g ∈ c.groups, i.unpair.1 ∈ g) →
    ∃ v, CoinFixed p c bound s (cutRead c none i) v

/-- THE OLD PLAN. Its hypothesis `Gap1` is false, so this theorem is of no use; use `P2126.Gap8_of` (`P2126Final.lean`). -/
theorem Gap8_plan (hr : CriticalFK.I01.BlockReadoutBorel) (hcb : CriticalFK.I01.ChartCutBorel) (hmf : CriticalFK.I01.ChartMarkingFinite)
    (k1 : CriticalFK.P1192.Gap1) (k3 : CriticalFK.P1192.Gap3) (k4 : CriticalFK.P1192.Gap4) (k5 : CriticalFK.P1192.Gap5)
    (h1 : CriticalFK.P2126.Gap1) (h2 : CriticalFK.P2126.Gap2) (h3 : CriticalFK.P2126.Gap3) (h4 : CriticalFK.P2126.Gap4)
    (h5 : CriticalFK.P2126.Gap5) : CriticalFK.P1192.Gap8 := by
  have B : BorelReads := ⟨hr,hcb,hmf⟩
  intro Ω _ p F L h c hc bound
  by_cases h0 : limitChartMeasure p c bound = 0
  · exact ⟨∅,by rw [h0, Measure.map_zero]; exact ae_zero.symm ▸ mem_bot,fun s hs => absurd hs (notMem_empty s)⟩
  have hS : Started c := h3 Ω p F L h c hc bound h0
  have g1 := h1 Ω p F L h c hc hS
  have g2 := h2 Ω p F L h c hc hS bound
  obtain ⟨s1,a1,b1⟩ := k1 Ω p F L h c hc bound
  obtain ⟨s2,a2,b2⟩ := roots_converge B Ω p F L h c hc bound
  obtain ⟨s3,a3,b3⟩ := k3 Ω p F L h c hc bound
  obtain ⟨s4,a4,b4⟩ := k4 Ω p F L h c hc bound
  obtain ⟨s5,a5,b5⟩ := k5 Ω p F L h c hc bound
  obtain ⟨s6,a6,b6⟩ := h4 Ω p F L h c hc bound
  obtain ⟨s7,a7,b7⟩ := h5 Ω p F L h c hc bound
  have a8 := holes_mass g2 h hc B
  have a9 := places_apart h hc B bound
  let s8 : Set ChartScales := {s | ∀ g : S12.Address → EntryFrame, (∀ a ∈ chartCallers c, PointLimit p c bound s (birthPoint a) (g a)) →
      ∀ a, PoolLives p c bound s a → ∀ k, (a,k+1) ∉ c.key.marks → seedLaw (holes c s g a k)ᶜ ≠ 0}
  let s9 : Set ChartScales := {s | ∀ g : S12.Address → EntryFrame, (∀ a ∈ chartCallers c, PointLimit p c bound s (birthPoint a) (g a)) →
      ∀ a ∈ chartCallers c, ∀ k l, (a,k+1) ∈ c.key.marks → (a,l+1) ∈ c.key.marks → place c s g a k = place c s g a l → k = l}
  refine ⟨{s | s ∈ s1 ∧ s ∈ s2 ∧ s ∈ s3 ∧ s ∈ s4 ∧ s ∈ s5 ∧ s ∈ s6 ∧ s ∈ s7 ∧ s ∈ s8 ∧ s ∈ s9},?_,?_⟩
  · filter_upwards [a1, a2, a3, a4, a5, a6, a7, a8, a9] with s c1 c2 c3 c4 c5 c6 c7 c8 c9
    exact ⟨c1,c2,c3,c4,c5,c6,c7,c8,c9⟩
  rintro s ⟨c1,c2,c3,c4,c5,c6,c7,c8,c9⟩
  by_cases hk : ∃ κ, AlongKeys p c bound s κ
  swap
  · exact pool_law_empty h hcb hk
  obtain ⟨κ,hκ⟩ := hk
  have hreal := realized_of_keys (fun j => (hmf Ω p h.1 c bound j).1) hκ
  have hst := starts_converge (b2 s c2 [] (.inl rfl)) (b2 s c2 [0] (.inr rfl)) (b3 s c3) (b4 s c4) (b5 s c5).1
  have hbirth : BirthsConverge p c bound s := births_converge hS hst
  have hall : ∀ a, ∃ g, a ∈ chartCallers c → PointLimit p c bound s (birthPoint a) g := fun a => by
    by_cases ha : a ∈ chartCallers c
    · obtain ⟨g,hg⟩ := hbirth a ha; exact ⟨g,fun _ => hg⟩
    · exact ⟨noFrame,fun h => absurd h ha⟩
  choose g hg using hall
  obtain ⟨d1,d2⟩ := b7 s c7 (b1 s c1)
  choose shape hshape using coins_fixed hreal (b6 s c6 (b3 s c3)) d1 d2
  exact ⟨_,pool_law h hcb (label_limit B h hc g1 hg (c8 g hg) (c9 g hg)) hshape⟩

#print axioms Gap8_plan
end CriticalFK.P2126
