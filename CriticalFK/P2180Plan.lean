import CriticalFK.P2180Join

/-! PLAN of P2180 for `P2153.Gap5` (branches out of passages). Proved: the common slots of a passage and any later piece are finitely many arcs with tame data (`all_runny`, `shape_of`); from three statements about ONE chart (`Gap1`, `Gap2`, `Gap3`)
the drawing of two interfaces: long arcs and at most the active slot (`run_drawn`); equal drawings have equal branches (`Drawn.branches`); `SameCommon` gives equal long arcs (`arcs_same`); the assembly. Words: `P2180Defs`, `P2180Shape`.
Open: seven statements. `Gap1` to `Gap4` speak of one chart and one sample, `Gap5` to `Gap7` of two charts, but only of names, sides and single slots, never of arcs. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2180
open I01 S08 P1548 P2153 P1645 P1647
open K13 (Data IsExploration)
open P598 (Good Inside)

/-- No short arcs. If a slot which a passage P creates is consumed by a later passage or terminal Q with a number b > 0, then it lies in a long arc of common slots. ONE chart.
Start: `all_runny` / `shape_of` (`P2180All`, `P2180Shape`): the contacts are finitely many arcs with tame ends, so an arc has bounded length or a length of the order of the scale. Show: an arc of bounded length has only the number 0.
Idea: follow the caller chain as `P1647.seen_by` does (`sweep_anch`, `Anch.move`, `Anch.child`, `RimOK.anch`), with a stronger invariant: on each side the labels of P are runs of heights [lo,hi), each long; the lowest starts at 0 or far above 0, and hi is the length of the side or far from it.
At the end of P: heights from the minimum over P to the length (`newLabels_eq`, `sweep_side`); both ends are far apart, since at a neutral time or just before a jump the path is not at a running minimum (`P1647.rec_jump`, `P1644.Fine`). Later cut: heights below the new minimum stay (`side_old`); a minimum is
not near a number which was fixed before (`rec_settle`, `P1645.PathGeneric`, `P1645.EqualLows`). Child of a negative jump: size of the jump (`bridge_eats`), new source and target (`ChainLaw`) are not near a fixed number, so they cut runs in the interior. The target of a terminal left list prolongs its run by one. -/
def Gap1 : Prop := OnBlocks fun y b => ∀ p i P s j Q, b.Spot p i P → b.Spot s j Q → IsSweep P → Runs Q → ∀ k < 2, ∀ l < 2, ∀ σ,
  Shape y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) σ → NoShort y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) σ

/-- Different long arcs have different offsets. If two long arcs of common slots of the created side k of P and the consumed list l of Q have offsets with the same limit, they are parts of one arc without a gap. ONE chart.
Idea: on a side of the caller of P the labels of P are ONE run of heights (`P1647.sweep_side`, `newLabels_eq`). The rim of a child of a negative jump is a segment of one side of its mother (`bridge_eats`, `Anch.child`), and only a new source inside of a run cuts it into two (`RimOK.anch`: the rim is
read from the source); then the offsets of the two parts differ by the length of the whole rim. So the number of runs grows only at new sources, by one each time, and all offsets differ by lengths of rims of callers in the chain, up to O(1). Such a length is the size of a macroscopic jump, or of one minus the
place of a source: it is positive in the limit, and differences of two of them are not near 0 since a jump size (a source) has no atom given what happened before (`P1645.PathGeneric`, `ChainLaw`, `P1644.Fine`, `P1674` to `P1681`). Both runs keep their direction. Use the tame readings `P1647.tame_of`: a difference is constant or
of the order of the scale, so it is enough that it is not constant. The slot between two parts: every slot between two labels of P in the list of P is a label of P. -/
def Gap2 : Prop := OnBlocks fun y b => ∀ p i P s j Q, b.Spot p i P → b.Spot s j Q → IsSweep P → Runs Q → ∀ k < 2, ∀ l < 2, ∀ σ,
  Shape y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) σ → Straight y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) σ

/-- The active slot. `Tip` for a passage P and a later passage or terminal Q: the slot of Q with the number 0, if P created it, lies in a long arc of the same list, or of the other list if that side is continued by the active slot (`Lead`: the left one at the start of a caller, the side of the jump after a jump, both at a mark);
a long arc near the number 0 on such a side reaches the active slot; a single contact is neither a continuation of an arc of its own list nor next to one. ONE chart.
Idea: both lists of a passage or terminal begin with the active slot (`P1647.interface_eq`, `sideLabels`; one list for a fresh terminal at the start), so (b) is the question whether the active slot is old: `P1647.top_low`, `low_top`, `rec_settle` (after a jump: it is the slot at the height len on the side of the jump), at the start
`RimOK.anch` (rim number 0), at a mark: only if P ends there, by `rec_jump`, and then it has the number 0 in both. (a): the active slot is then the end of the run on that side. (c): both sides carry labels of the same list of P only after a new source inside of a run, and there both arcs reach the active slot; after a positive time a record on both
sides at once has probability 0 (`P1644.Fine`, `EqualLows`). -/
def Gap3 : Prop := OnBlocks fun y b => ∀ p i P s j Q, b.Spot p i P → b.Spot s j Q → IsSweep P → Runs Q → ∀ k < 2, ∀ σ : ℕ → Bool,
  (∀ l < 2, Shape y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) (σ l)) → Tip y.primary.scale (b.face y (i,true,k)) (fun l => b.face y (j,false,l)) σ (Lead b.r.1.1 Q)

/-- Jumps consume single slots. The common slots of a passage P and a negative jump or a slice Q are finitely many single ones, all with the number 0 at Q, each at a place which converges, and different ones at different places. ONE chart.
Idea: `P1647.use_jump` and `use_all_jump` list what a jump consumes: the active slot before the jump (a slice only if it holds the root, `holds_fixed`), and for a bridge the paired slot, at the height len + 1 of the side after the jump (`bridge_eats`), all with the number 0 (`P2176.jump_few`). `P2180.all_runny` gives finitely
many arcs with tame data: with b = 0 each arc is one slot, its number in P converges (`Tame.lim`). Two different ones: the active slot before a jump is a slot of P only if P ends there (otherwise it is new: `top_low`, `rec_jump`), then its number is 0, and the paired slot has the size of the jump as number, of the order of the scale
(`P1514`, `ring_big` for rings, `P965.BornAt`). -/
def Gap4 : Prop := OnBlocks fun y b => ∀ p i P s j Q, b.Spot p i P → b.Spot s j Q → IsSweep P → Jumps Q → JumpDrawn y b i j

/-- Partners begin on the same side: the side which the active slot continues at the begin of a passage or remaining cell is the same for its partner. Input only, no finite maps.
Idea: `SameStop` gives equal kinds of begins. Start: nothing for passages; for a remaining cell `SameEnd` has equal `sourceOf`. Mark: both sides for both. Jump i of a at the time s: the point of a at s lies in the part (`P2176.turn_point`, `P2148.Fine`), so in the open set W, and with it a short piece of the trunk before s; hence
the two callers are near each other at s, not only after s: `Near` as in `P2176.near_bridge`, `work_sweep`, `work_rest` (`P2176Hue`, `P2176Pair`), and `Near.only` compares with the later times s + u of `SamePassage`, `SameEnd`. Then `Near.born` gives the birth of a child of a' on the same side k at s', and `BornAt` at one time has one
side (`P2148.Unique`, facts about births in `P2066`, `P2137`). Quantifiers: `P2176.Gap1_of` shows how `Link` is obtained for almost all pairs. -/
def Gap5 : Prop := OnPairs fun y b b' => ∀ s j j' Q Q', b.Spot s j Q → b'.Spot s j' Q' → Runs Q → ∀ ℓ < 2, (Lead b.r.1.1 Q ℓ ↔ Lead b'.r.1.1 Q' ℓ)

/-- The active slot at a jump: a negative jump or slice Q consumes a slot of the passage P at the place 0 of P if and only if this is so for the partners.
Idea: this happens exactly if P works on the caller of Q and stops at the jump of Q, and Q is a bridge or a slice which holds the root of the ring (`P1647.holds_fixed`: a slice from the start of the ring for one side of the jump, up to its stop for the other). Finite part, one chart: before a jump at which P does not stop the active slot
and the slots near it are newer than P, and the paired slot is at a place > 0 (`P1647.top_low`, `rec_jump`, `rec_settle`, `use_jump`). Input part: P stops at the birth of the child i of Q; `SamePart` for Q has `SameBirth` (also for a slice with an end at start or stop), so the birth of i' is on the same side; `P2176.near_bridge`,
`work_sweep` and `Near.only`, `Near.born` (`P2148Clock`) show that the end of P' is the time of the birth of i'. Names: `Reads`, `ReadsTo`, `Picks` (`P1548Parts`), one name for each caller (`Fits`, `P1548.Tidy`). -/
def Gap6 : Prop := OnPairs fun y b b' => ∀ p i i' P P' s j j' Q Q', b.Spot p i P → b'.Spot p i' P' → b.Spot s j Q → b'.Spot s j' Q' → IsSweep P → Jumps Q → ∀ k < 2, ∀ l < 2,
  (Meets y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) 0 ↔ Meets y.primary.scale (b'.face y (i',true,k)) (b'.face y (j',false,l)) 0)

/-- The paired slot. A jump Q consumes a slot of the passage P at a place x ≠ 0 of P if and only if this is so, at the same place x, for the partners.
Idea: the slot is the one with which the negative jump Q is paired (`P1647.use_jump`, `bridge_eats`): on the side of the jump, at the depth of the jump. In the input: the trunk of the caller of Q touches at the jump its own past or the rim, at the point of the bridge, `body r (.bridge a i)`, which is the same for r' by `SamePart`; W is a
neighbourhood of it. The slot was created by P at the last time before the end of P at which the side was at this height (`P1772`, `P1819.axes_limit`), so at the place x = side at the end minus that height, and at this time the trunk of P is at the same point: x is read from the passage, which both have in common (`SamePassage`, same increments of
the sides and same children, `P2148Mate`). For a caller below that of P: carry the place through the rims of the children, where depth on a side becomes depth on the rim (`P2178.Gap1`, `Track`, `names_eq`, `P2178Defs`, `P2178Twin`: partners have the same names of slots by negative children which swallow them). That P' meets Q' at all: the point
and the names (`P2148.Near.born`, `P2176.near_bridge`). Slices consume only the active slot, for them both sides are false. -/
def Gap7 : Prop := OnPairs fun y b b' => ∀ p i i' P P' s j j' Q Q', b.Spot p i P → b'.Spot p i' P' → b.Spot s j Q → b'.Spot s j' Q' → IsSweep P → Jumps Q → ∀ k < 2, ∀ l < 2, ∀ x : ℝ, x ≠ 0 →
  (Meets y.primary.scale (b.face y (i,true,k)) (b.face y (j,false,l)) x ↔ Meets y.primary.scale (b'.face y (i',true,k)) (b'.face y (j',false,l)) x)

/-- **`P2153.Gap5` from the seven pieces.** -/
theorem Gap5_plan (h1 : CriticalFK.P2180.Gap1) (h2 : CriticalFK.P2180.Gap2) (h3 : CriticalFK.P2180.Gap3) (h4 : CriticalFK.P2180.Gap4) (h5 : CriticalFK.P2180.Gap5) (h6 : CriticalFK.P2180.Gap6) (h7 : CriticalFK.P2180.Gap7)
    (hT : CriticalFK.S48.TreeExists) (hF : CriticalFK.S48.FanTheorem) : CriticalFK.P2153.Gap5 := by
  intro Ω _ _ y hy q hq K U W hK hKW hWU
  have hp : IsMarkedPrimaryExtraction y.primary := P591.marked_of_surface .free y hy
  have hE := envs hT hF (.inl hp.1) hp.2
  have H := both_and (both_and (both_and (both_of_pairs (h1 Ω y hy q hq K W hK hKW)) (both_of_pairs (h2 Ω y hy q hq K W hK hKW))) (both_and (both_of_pairs (h3 Ω y hy q hq K W hK hKW)) (both_of_pairs (h4 Ω y hy q hq K W hK hKW))))
    (both_and (h5 Ω y hy q hq K U W hK hKW hWU) (both_and (both_and (h6 Ω y hy q hq K U W hK hKW hWU) (h7 Ω y hy q hq K U W hK hKW hWU))
      (both_of_pairs (Ψ := fun ω _ u => ∀ h, eventuallyAdmissible y.primary ω h u → Env y.primary ω h u) ⟨_,univ,hE,.of_forall fun _ => trivial,fun _ h _ _ _ => h⟩)))
  refine both_mono H ?_
  rintro ω r u ω' r' u' ⟨⟨⟨⟨k1,k1'⟩,k2,k2'⟩,⟨k3,k3'⟩,k4,k4'⟩,k5,⟨k6,k7⟩,k8,k8'⟩ e e' J J' π π' ok a5 ok' hS hc p i i' P P' s j j' Q Q' s1 s1' t1 t1' hi
  have E : Env y.primary ω e.1.key.requests u := k8 _ (P2176.ok_admitted ok)
  have E' : Env y.primary ω' e'.1.key.requests u' := k8' _ (P2176.ok_admitted ok')
  have rd := fun p i P => P2176.spot_reads (p := p) (i := i) (P := P) ok
  have rd' := fun p i P => P2176.spot_reads (p := p) (i := i) (P := P) ok'
  refine branches_same E.set.ready.base.scale (fun k hk l hl σ o φ => hc p i i' P P' s j j' Q Q' s1 s1' t1 t1' k hk l hl σ o φ) (rd _ _ _ s1) (rd' _ _ _ s1') (rd _ _ _ t1) (rd' _ _ _ t1') (P2176.spot_same hS s1 s1') (P2176.spot_same hS t1 t1') hi
    (sourced_of (fun _ => E.set) E.adm rd p i P s1) (sourced_of (fun _ => E'.set) E'.adm rd' p i' P' s1') ?_ ?_ ?_ ?_ (k5 e e' J J' π π' ok a5 ok' hS s j j' Q Q' t1 t1') ?_
  · exact fun g g' => run_drawn E (rd _ _ _ s1) (rd _ _ _ t1) g g' (k1 e J π ok p i P s j Q s1 t1 g g') (k2 e J π ok p i P s j Q s1 t1 g g') (k3 e J π ok p i P s j Q s1 t1 g g')
  · exact fun g g' => run_drawn E' (rd' _ _ _ s1') (rd' _ _ _ t1') g g' (k1' e' J' π' ok' p i' P' s j' Q' s1' t1' g g') (k2' e' J' π' ok' p i' P' s j' Q' s1' t1' g g') (k3' e' J' π' ok' p i' P' s j' Q' s1' t1' g g')
  · exact k4 e J π ok p i P s j Q s1 t1
  · exact k4' e' J' π' ok' p i' P' s j' Q' s1' t1'
  · intro g g' k hk l hl x
    by_cases hx : x = 0
    · subst hx; exact k6 e e' J J' π π' ok a5 ok' hS p i i' P P' s j j' Q Q' s1 s1' t1 t1' g g' k hk l hl
    · exact k7 e e' J J' π π' ok a5 ok' hS p i i' P P' s j j' Q Q' s1 s1' t1 t1' g g' k hk l hl x hx

end CriticalFK.P2180
