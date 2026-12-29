import CriticalFK.P1158Swap
import CriticalFK.P1158Read

/-! P1158: the eight pieces from which `P1158.FreshHole`, the repaired `P594.Gap2`, follows. Notation
(`P1158Lift.lean`): `Outside x x' D D' ρ` says that the map of x' is the map of x with the disk D
replaced by D', ρ relates the Tutte darts of the triangles outside; `Tape`: the tapes agree outside. -/
noncomputable section
open Set MeasureTheory
open scoped Classical ENNReal
namespace CriticalFK.P1158
open I01 P594 S03

/-- The map with a new filling exists and has the right weight. Induct along l: `finiteCaller` descends by
steps `EmbeddedBridge`, `EmbeddedFace` (P505Incidence `peelTrace_certificate`), each is an attachment of the
filling (P480 `FAttach`, `fatt_exists`); put the new filling into the last one and build the larger ones
back, at the end the ring (S03 `RingAssembly`, P85 `selected_exists`, P659 `chosen_cut`). Weights:
`FAttach.weight`, at the ring `P659.codeIntensity_atom`; `weight_support`, `volume_mod_two` (even number of
triangles) give a sample x' with `palmWeight ≠ 0`. Survivors of routes are pieces of the same chain. -/
def Gap1 : Prop :=
  ∀ (P : ℝ) (l : S12.Address) (x : PalmSample) (u : Seeds) (D : ED x), 1 < P → palmWeight P x ≠ 0 →
    HoleDisk l (withTape x u) D → 0 < D.filling.1 → ∀ F : Disk D.filling.1,
      ∃ (x' : PalmSample) (D' : ED x') (ρ : Sd x → Sd x' → Prop), palmWeight P x' ≠ 0 ∧
        Outside x x' D D' ρ ∧ D'.filling = ⟨D.filling.1,F⟩ ∧
        S48.mixedCode P {P659.readCode x'} * P480.fWeight D.filling =
          S48.mixedCode P {P659.readCode x} * P480.fWeight ⟨D.filling.1,F⟩

/-- Rigidity. (a) Two samples with one cut code have isomorphic maps, start flag to start flag
(P659 `chosen_cut`, `side_fans`; compose the two ring identifications); carry D over. (b) If the
outsides agree and the fillings agree, ρ together with D.dart ↦ D'.dart is an isomorphism of the Tutte darts
which keeps the start, so the codes agree (`readCode` reads the class of the marked loop, P85
`selected_spec`, S03.U3_ring = `P505.ring_law`). (c) For one map this isomorphism fixes the start flag, so it
is the identity (the sphere is connected) and D = D'. -/
def Gap2 : Prop :=
  (∀ (P : ℝ) (l : S12.Address) (x y : PalmSample) (u : Seeds) (D : ED x), palmWeight P x ≠ 0 →
    palmWeight P y ≠ 0 → P659.readCode x = P659.readCode y → HoleDisk l (withTape x u) D →
      0 < D.filling.1 → ∃ (D' : ED y) (ρ : Sd x → Sd y → Prop), Outside x y D D' ρ ∧ D'.filling = D.filling) ∧
  (∀ (P : ℝ) (x y : PalmSample) (D : ED x) (D' : ED y) (ρ : Sd x → Sd y → Prop), palmWeight P x ≠ 0 →
    palmWeight P y ≠ 0 → Outside x y D D' ρ → D.filling = D'.filling → P659.readCode x = P659.readCode y) ∧
  ∀ (x : PalmSample) (D D' : ED x) (ρ : Sd x → Sd x → Prop), Outside x x D D' ρ → D.filling = D'.filling →
    core D = core D'

/-- The change of the tape. The keys named in `Tape` for x and for x' are in bijection: loops outside
(the rim of D has one colour, so no loop crosses it: `Located.rim`, S03 `tutteFlip`, `tutteNext`), sorted lists
of outer side numbers (`P656.sideNumber_injective`, `Outside.one`), lists of length 3 from them. Both sets of
keys leave infinitely many keys over (supplies 3 and 4), so the bijection extends to a
permutation of `Fin 6 × List ℕ × ℕ`; `seedsLaw` is a product of equal laws, so permuting the
coordinates keeps it (`P659.groupSeeds_law`, `MeasurableEquiv.piCongrLeft`). -/
def Gap3 : Prop :=
  ∀ (x x' : PalmSample) (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop), Outside x x' D D' ρ →
    ∃ σ : Seeds ≃ᵐ Seeds, MeasurePreserving σ seedsLaw seedsLaw ∧
      ∀ u, Tape (withTape x u) (withTape x' (σ u)) ρ

/-- One route in two maps with the same outside (`TraceLift`). Induct on the fuel as in P659 `events_related`,
`traces_related`, `CallerRel.trace`, there for equal fillings: a step which cuts D off, or leaves
D in the child or in the survivor, is transported by gluing D' in place of D (`EmbeddedBridge`,
`EmbeddedFace` are equations between darts); `Raw.unique` (P659), `FAttach.unique` (P480) show that the
chosen step is the transported one. The target corresponds by `CallerLift.target` (P1158Tree).
The fuel is enough in both maps (`P70.tutteSide_card`). -/
def Gap4 : Prop := TraceLift

/-- Both fans outside of l, from the routes. Along the address: children correspond (`detachedCaller`: source and
rim from `Tape.births`, eligible lists by filtering with related names; `terminalCaller` the
same), they are sorted by perimeters only and the sort is stable, so equal places correspond; model: P659Children,
P659Descend. `Cut` is read from the trace. Mosaic addresses use thresholds of steps and `palmBlue`, which agree.
A mosaic caller which is not inside of D is disjoint from D or cuts D off below (P913 `descend_apart`).
Direction: `Tape.loops` at the outer flag. -/
def Gap5 : Prop :=
  TraceLift → ∀ (l : S12.Address) (x x' : PalmSample) (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop),
    Outside x x' D D' ρ → Tape x x' ρ → HoleDisk l x D → Cut x l → FanLift l x x' D D' ρ

/-- The chart stays admissible. By `FanLift.mosaic` the pieces of the requests correspond one by one: same
steps, states, slices, related frames. Clause by clause through `finiteMosaicAdmissible`: times and orders are numbers;
keys of states agree exactly when the related ones do; the cells still cover the sphere, since D and D' lie in
the piece of `IsHole` and the triangles outside are the same; pieces stay disjoint, as owned darts
either contain D or miss it (P874Own, P1118Pieces). The central ring lies outside. -/
def Gap6 : Prop :=
  ∀ (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (l : S12.Address) (m : MosaicMarks) (x x' : PalmSample)
    (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop), 1 < P → Outside x x' D D' ρ → Tape x x' ρ →
    HoleDisk l x D → FanLift l x x' D D' ρ → (x,m) ∈ holeEvent c bound P l →
      finiteMosaicAdmissible x' P c.key.requests m

/-- The chart code and the holes stay the same. The code lists requests, birth addresses of the pools
(`poolBirth`: equal keys), equalities between names of interfaces and rows: all from related names of outer darts
(`Outside.names` in P1158Tree gives one permutation of the numbers). Holes: at an address
which is not below l the disk contains D or misses it, so inclusions of darts between it, the request callers
and the owned darts of the pieces are read on outer darts (`DiskLift.mem`). -/
def Gap7 : Prop :=
  ∀ (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (l : S12.Address) (m : MosaicMarks) (x x' : PalmSample)
    (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop), 1 < P → Outside x x' D D' ρ → Tape x x' ρ →
    HoleDisk l x D → FanLift l x x' D D' ρ → (x,m) ∈ holeEvent c bound P l →
    finiteMosaicAdmissible x' P c.key.requests m →
      finiteChartCode x' P c.key.requests m c.groups = c ∧ IsHole c P l (x',m) ∧
        ∀ a, ¬ l <+: a → IsHole c P a (x,m) → IsHole c P a (x',m)

/-- What the blocks read does not change. The pieces of the blocks miss D (`PiecesDisjoint` and the piece of
`IsHole` in no block), so their fillings are equal at related darts (`DiskLift.cases`, first case) and their steps, axes,
entry modes and continuations agree; the local tapes are those of `Tape.localTape`, `Tape.fixed`, since
their keys name disks outside of D. Tools: P1291 (`rerootAt_located`), P1118Keys, P563TapeCheck,
P564Tapes; `finiteChartCut`, `actualBlockPair`. -/
def Gap8 : Prop :=
  ∀ (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (l : S12.Address) (r : ∀ b, LocalReading c b)
    (m : MosaicMarks) (x x' : PalmSample) (D : ED x) (D' : ED x') (ρ : Sd x → Sd x' → Prop), 1 < P →
    Outside x x' D D' ρ → Tape x x' ρ → HoleDisk l x D → FanLift l x x' D D' ρ →
    (x,m) ∈ holeEvent c bound P l → (x',m) ∈ holeEvent c bound P l →
      rawLocal c P r (x',m) = rawLocal c P r (x,m)

theorem KeyLift.symm {x x' : PalmSample} {ρ : Sd x → Sd x' → Prop} {K K' : List ℕ} (h : KeyLift ρ K K') :
    KeyLift (x := x') (x' := x) (fun a b => ρ b a) K' K := by
  obtain ⟨c, v, v', hc, hv, h1, h2, h3⟩ := h
  refine ⟨c, v', v, hc, ?_, ?_, h3, h2⟩
  · rintro rfl
    exact hv (List.forall₂_nil_right_iff.1 h1)
  · refine h1.flip.imp ?_
    rintro _ _ ⟨a, a', h1, h2, h3⟩
    exact ⟨a', a, h1, h3, h2⟩

theorem Tape.symm {x x' : PalmSample} {ρ : Sd x → Sd x' → Prop} (h : Tape x x' ρ) :
    Tape x' x (fun a b => ρ b a) where
  loops s s' h1 := (h.loops s' s h1).symm
  births q hq K K' h1 j := (h.births q hq K' K h1.symm j).symm
  localTape K K' h1 i k j := (h.localTape K' K h1.symm i k j).symm
  fixed L hL j := (h.fixed L hL j).symm

section
variable {c : FiniteChartCode} {bound : ℕ} {P : ℝ} {l : S12.Address} {m : MosaicMarks} {x x' : PalmSample}
  {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop}

/-- The event and the holes carry over. -/
theorem step_event (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (hP : 1 < P) (h : Outside x x' D D' ρ)
    (ht : Tape x x' ρ) (hd : HoleDisk l x D) (hm : (x,m) ∈ holeEvent c bound P l) :
    FanLift l x x' D D' ρ ∧ (x',m) ∈ holeEvent c bound P l ∧
      ∀ a, ¬ l <+: a → IsHole c P a (x,m) → IsHole c P a (x',m) := by
  have hf := h5 h4 l x x' D D' ρ h ht hd hm.2.1
  have ha := h6 c bound P l m x x' D D' ρ hP h ht hd hf hm
  obtain ⟨b1, b2, b3⟩ := h7 c bound P l m x x' D D' ρ hP h ht hd hf hm ha
  exact ⟨hf, ⟨⟨hm.1.1, ha, b1⟩, b2⟩, b3⟩

/-- Nothing outside changes when the disk at l is replaced. -/
theorem step_read (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8) (r : ∀ b, LocalReading c b)
    (hP : 1 < P) (h : Outside x x' D D' ρ) (ht : Tape x x' ρ) (hd : HoleDisk l x D)
    (hm : (x,m) ∈ holeEvent c bound P l) :
    HoleDisk l x' D' ∧ (x',m) ∈ holeEvent c bound P l ∧ outRead c P r l (x',m) = outRead c P r l (x,m) := by
  obtain ⟨hf, hm', hh⟩ := step_event h4 h5 h6 h7 hP h ht hd hm
  obtain ⟨-, -, hh'⟩ := step_event h4 h5 h6 h7 hP h.symm ht.symm hf.hole hm'
  obtain ⟨t1, t2, t3, t4⟩ := tree_read h ht hf hd P
  refine ⟨hf.hole, hm', ?_⟩
  unfold outRead
  have e1 : (fun a => if l <+: a then (false,0) else (decide (IsHole c P a (x',m)),diskPerimeter a x')) =
      fun a => if l <+: a then (false,0) else (decide (IsHole c P a (x,m)),diskPerimeter a x) := by
    funext a
    by_cases ha : l <+: a
    · simp only [ha, ite_true]
    · simp only [ha, ite_false, t2 a ha, show IsHole c P a (x',m) ↔ IsHole c P a (x,m) from ⟨hh' a ha, hh a ha⟩]
  exact Prod.ext (Prod.ext t1 (h8 c bound P l r m x x' D D' ρ hP h ht hd hf hm hm'))
    (Prod.ext e1 (Prod.ext t3 t4))

end

/-- Same outside, for points. -/
def Same (a b : Pt) : Prop := ∃ ρ, Outside a.1 b.1 (ofCore a.2) (ofCore b.2) ρ

/-- The integrand on the hole event at positive perimeter. -/
def onHole (c : FiniteChartCode) (bound : ℕ) (P : ℝ) (r : ∀ b, LocalReading c b) (l : S12.Address)
    (f : OutRead c → ℕ → ℝ≥0∞) (w : PalmSample × MosaicMarks) (v : ℕ) : ℝ≥0∞ :=
  (holeEvent c bound P l \ {w | diskPerimeter l w.1 = 0}).indicator (fun w => f (outRead c P r l w) v) w

section
variable {c : FiniteChartCode} {bound : ℕ} {P : ℝ} {r : ∀ b, LocalReading c b} {l : S12.Address}
  {f : OutRead c → ℕ → ℝ≥0∞}

theorem part_eq (z : Pt) (v : ℕ) (hz : 0 < z.2.1.1.1) : part l (onHole c bound P r l f) z v =
    ∫⁻ u, ∫⁻ m, (if HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2) ∧
      (withTape z.1 u,m) ∈ holeEvent c bound P l then f (outRead c P r l (withTape z.1 u,m)) v else 0)
        ∂mosaicMarkLaw ∂seedsLaw := by
  unfold part
  refine lintegral_congr fun u => ?_
  by_cases h : HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2)
  · rw [indicator_of_mem (show u ∈ {u | HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2)} from h)]
    refine lintegral_congr fun m => ?_
    have hp : ¬ diskPerimeter l (withTape z.1 u) = 0 := by
      rw [h.perimeter]; exact hz.ne'
    unfold onHole
    by_cases hm : (withTape z.1 u,m) ∈ holeEvent c bound P l
    · have hw : (withTape z.1 u,m) ∈ holeEvent c bound P l \ {w | diskPerimeter l w.1 = 0} := ⟨hm, hp⟩
      exact (indicator_of_mem hw _).trans (ite_eq_left ⟨h, hm⟩).symm
    · have hw : (withTape z.1 u,m) ∉ holeEvent c bound P l \ {w | diskPerimeter l w.1 = 0} := fun h' => hm h'.1
      exact (indicator_of_notMem hw _).trans (ite_eq_right fun h' => hm h'.2).symm
  · rw [indicator_of_notMem (show u ∉ {u | HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2)} from h)]
    simp [h]

theorem part_same (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (h7 : Gap7) (h8 : Gap8) (hP : 1 < P)
    {a b : Pt} (h : Same a b) : part l (onHole c bound P r l f) a = part l (onHole c bound P r l f) b := by
  obtain ⟨ρ, h⟩ := h
  obtain ⟨σ, hσ, ht⟩ := h3 a.1 b.1 _ _ ρ h
  have hb : 0 < b.2.1.1.1 := by have := h.per; have := h.pos; simp only [ofCore] at *; omega
  funext v
  rw [part_eq a v h.pos, part_eq b v hb]
  refine Eq.trans (lintegral_congr fun u => ?_) (hσ.lintegral_comp_emb σ.measurableEmbedding _)
  refine lintegral_congr fun m => ?_
  have ho : Outside (withTape a.1 u) (withTape b.1 (σ u)) (ofCore (x := a.1) a.2) (ofCore (x := b.1) b.2) ρ :=
    ⟨h.bit, h.bit', h.pos, h.per, h.blue, h.inj, h.inj', h.located, h.located', h.left, h.right, h.one,
      h.next, h.flip, h.link, h.color, h.slots, h.start⟩
  by_cases h1 : HoleDisk l (withTape a.1 u) (ofCore (x := a.1) a.2) ∧ (withTape a.1 u,m) ∈ holeEvent c bound P l
  · obtain ⟨g1, g2, g3⟩ := step_read h4 h5 h6 h7 h8 r hP ho (ht u) h1.1 h1.2
    rw [ite_eq_left h1, ite_eq_left ⟨g1, g2⟩, g3]
  · rw [ite_eq_right h1, ite_eq_right]
    rintro ⟨g1, g2⟩
    obtain ⟨g3, g4, -⟩ := step_read h4 h5 h6 h7 h8 r hP ho.symm (ht u).symm g1 g2
    exact h1 ⟨g3, g4⟩

/-- A point which contributes is a disk at l of positive perimeter. -/
theorem part_support {z : Pt} (h : ∃ v, part l (onHole c bound P r l f) z v ≠ 0) :
    ∃ u, HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2) ∧ 0 < z.2.1.1.1 := by
  obtain ⟨v, h⟩ := h
  by_contra hn
  push Not at hn
  refine h ?_
  unfold part
  refine (lintegral_congr fun u => ?_).trans lintegral_zero
  by_cases h1 : HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2)
  · rw [indicator_of_mem (show u ∈ {u | HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2)} from h1)]
    have hz : diskPerimeter l (withTape z.1 u) = 0 := by
      rw [h1.perimeter]; exact Nat.le_zero.1 (hn u h1)
    have h2 : ∀ m, onHole c bound P r l f (withTape z.1 u,m) v = 0 := fun m =>
      indicator_of_notMem (show (withTape z.1 u,m) ∉ holeEvent c bound P l \ {w | diskPerimeter l w.1 = 0} from
        fun h' => h'.2 hz) _
    simp [h2]
  · exact indicator_of_notMem (show u ∉ {u | HoleDisk l (withTape z.1 u) (ofCore (x := z.1) z.2)} from h1) _

theorem swap_of (h1 : Gap1) (h2 : Gap2) (h3 : Gap3) (h4 : Gap4) (h5 : Gap5) (h6 : Gap6) (h7 : Gap7)
    (h8 : Gap8) (hP : 1 < P) : Swap P l (onHole c bound P r l f) Same where
  symm := fun ⟨_, h⟩ => ⟨_, h.symm⟩
  trans := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.trans h'⟩
  unique := fun ⟨_, h⟩ he => h2.2.2 _ _ _ _ h he
  code := fun ha hb ⟨_, h⟩ he => h2.2.1 P _ _ _ _ _ ha hb h he
  part := part_same h3 h4 h5 h6 h7 h8 hP
  fibre a y ha hy hc hv := by
    obtain ⟨u, hu, hp⟩ := part_support hv
    obtain ⟨D', ρ, h, hf⟩ := h2.1 P l a.1 y u (ofCore a.2) ha hy hc hu hp
    exact ⟨core D', ⟨ρ, ⟨h.bit, h.bit', h.pos, h.per, h.blue, h.inj, h.inj', h.located,
      ⟨⟨h.located'.flip, h.located'.cross, h.located'.vertex, h.located'.color, h.located'.rim⟩, h.located'.next⟩,
      h.left, h.right, h.one, h.next, h.flip, h.link, h.color, h.slots, h.start⟩⟩, hf⟩
  refill a ha hv F := by
    obtain ⟨u, hu, hp⟩ := part_support hv
    obtain ⟨x', D', ρ, hx, h, hf, hw⟩ := h1 P l a.1 u (ofCore a.2) hP ha hu hp F
    exact ⟨⟨x',core D'⟩, hx, ⟨ρ, ⟨h.bit, h.bit', h.pos, h.per, h.blue, h.inj, h.inj', h.located,
      ⟨⟨h.located'.flip, h.located'.cross, h.located'.vertex, h.located'.color, h.located'.rim⟩, h.located'.next⟩,
      h.left, h.right, h.one, h.next, h.flip, h.link, h.color, h.slots, h.start⟩⟩, hf, hw⟩

end

/-- A point disk has no triangle. -/
theorem size_of_point {x : PalmSample} {l : S12.Address} (h : diskPerimeter l x = 0) : diskSize l x = 0 := by
  unfold diskPerimeter at h
  unfold diskSize
  cases hd : finiteCaller x l with
  | none => rfl
  | some d =>
    rw [hd] at h
    simp only [Option.map_some, Option.getD_some] at h ⊢
    generalize d.disk.filling = F at h
    obtain ⟨p, F⟩ := F
    obtain rfl : p = 0 := h
    cases F with
    | inl _ => rfl
    | inr T => exact absurd T.2.property.1 (Nat.not_lt_zero _)

theorem volume_point (g : ℕ → ℝ≥0∞) : ∑' v : ℕ, g v * volumeLaw 0 {(v : ℤ)} = g 0 := by
  have h : ∀ D : Disk 0, diskVolume D = 0 := by
    rintro (_ | T)
    · rfl
    · exact absurd T.2.property.1 (Nat.not_lt_zero _)
  rw [volume_sum]
  simp_rw [h]
  rw [ENNReal.tsum_mul_left, fill_mass (P480.Z_ne_zero 0) (P480.Z_ne_top 0), mul_one]

/-- The repaired lemma from the eight pieces and two named statements on Borel readings. -/
theorem FreshHole_plan (hread : CriticalFK.I01.BlockReadoutBorel) (hcut : CriticalFK.I01.ChartCutBorel)
    (h1 : CriticalFK.P1158.Gap1) (h2 : CriticalFK.P1158.Gap2) (h3 : CriticalFK.P1158.Gap3)
    (h4 : CriticalFK.P1158.Gap4) (h5 : CriticalFK.P1158.Gap5) (h6 : CriticalFK.P1158.Gap6)
    (h7 : CriticalFK.P1158.Gap7) (h8 : CriticalFK.P1158.Gap8) : CriticalFK.P1158.FreshHole := by
  refine ⟨diskSize_le, fun c bound P r hP hr l => ⟨fun w _ a ha => diskSize_nested ha, fun f hf => ?_⟩⟩
  have hH := holeEvent_measurable c bound P l
  have hO := outRead_measurable hread hcut c P r hr l
  have hA : MeasurableSet {w : PalmSample × MosaicMarks | diskPerimeter l w.1 = 0} :=
    ((P1157.diskPerimeter_measurable l).comp measurable_fst) (measurableSet_singleton 0)
  have hJ : ∀ v, Measurable fun w => onHole c bound P r l f w v := fun v =>
    ((hf v).comp hO).indicator (hH.diff hA)
  have h0 : ∀ w v, onHole c bound P r l f w v ≠ 0 → (finiteCaller w.1 l).isSome := by
    intro w v h
    have hw := mem_of_indicator_ne_zero h
    obtain ⟨-, d, hd, -⟩ := hw.1.2
    rw [hd]; rfl
  have key := hole_sum (swap_of (c := c) (bound := bound) (r := r) (l := l) (f := f)
    h1 h2 h3 h4 h5 h6 h7 h8 hP) hJ h0
  have e1 : ∫⁻ w, onHole c bound P r l f w (diskSize l w.1) ∂(pairLaw P).prod mosaicMarkLaw =
      ∫⁻ w in holeEvent c bound P l \ {w | diskPerimeter l w.1 = 0}, f (outRead c P r l w) (diskSize l w.1)
        ∂(pairLaw P).prod mosaicMarkLaw := by
    rw [← lintegral_indicator (hH.diff hA)]
    exact lintegral_congr fun w => by unfold onHole indicator; rfl
  have e2 : ∫⁻ w, ∑' v : ℕ, onHole c bound P r l f w v * volumeLaw (diskPerimeter l w.1) {(v : ℤ)}
        ∂(pairLaw P).prod mosaicMarkLaw =
      ∫⁻ w in holeEvent c bound P l \ {w | diskPerimeter l w.1 = 0}, ∑' v : ℕ, f (outRead c P r l w) v *
        volumeLaw (diskPerimeter l w.1) {(v : ℤ)} ∂(pairLaw P).prod mosaicMarkLaw := by
    rw [← lintegral_indicator (hH.diff hA)]
    refine lintegral_congr fun w => ?_
    by_cases hw : w ∈ holeEvent c bound P l \ {w | diskPerimeter l w.1 = 0}
    · simp only [onHole, indicator_of_mem hw]
    · simp [onHole, indicator_of_notMem hw]
  rw [← lintegral_inter_add_sdiff _ (holeEvent c bound P l) hA,
    ← lintegral_inter_add_sdiff (fun w => ∑' v : ℕ, f (outRead c P r l w) v *
      volumeLaw (diskPerimeter l w.1) {(v : ℤ)}) (holeEvent c bound P l) hA, ← e1, ← e2, key]
  congr 1
  refine setLIntegral_congr_fun (hH.inter hA) fun w hw => ?_
  have hp : diskPerimeter l w.1 = 0 := hw.2
  rw [size_of_point hp, hp, volume_point]

end CriticalFK.P1158

/-- `P594.IsHole` has the corrected text, so the goal itself follows. -/
theorem CriticalFK.P1158.Gap2_plan (hread : CriticalFK.I01.BlockReadoutBorel) (hcut : CriticalFK.I01.ChartCutBorel)
    (h1 : CriticalFK.P1158.Gap1) (h2 : CriticalFK.P1158.Gap2) (h3 : CriticalFK.P1158.Gap3) (h4 : CriticalFK.P1158.Gap4)
    (h5 : CriticalFK.P1158.Gap5) (h6 : CriticalFK.P1158.Gap6) (h7 : CriticalFK.P1158.Gap7) (h8 : CriticalFK.P1158.Gap8) :
    CriticalFK.P594.Gap2 :=
  CriticalFK.P1158.FreshHole_plan hread hcut h1 h2 h3 h4 h5 h6 h7 h8
