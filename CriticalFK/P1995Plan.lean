import CriticalFK.P1995Read
import CriticalFK.I01StatementsActualFields

/-! PLAN for `P1995.WiredTwins`, the repaired text of `P1998.Gap8`, with the wiring of the blocks: six pieces which do not use each other, and the assembly.
Order of the argument: the chart of x names finitely many callers (1); y has a cut into exactly the same pieces (2); the marks which cut the block are Borel functions of inputs and marks of x and keep
a density (3); with fresh marks near the exact ones elsewhere the chart of y settles on a code with the same interfaces and rows (4), which has the same local type (5), and its block covers K (6).
Assembly: for every code e' and all ranks l' a coupling is the image of Γ × marks × fresh seeds, restricted to the Borel set of twins; the sum over (e',l') is Λ. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1995
open I01 P701 P1621 P1622 P598 P1998

/-- Names in the tree (one surface). At almost every point with a stable chart all callers and jumps which the chart names have tree addresses, so their numbers lie below some m, and the points with a
given m contain Borel sets which exhaust G. Idea: induction over the address. The jumps of a caller above a cutoff converge with their times and sizes (`PrimaryLabels`, `PrimaryRequests`; sizes differ and
none equals a cutoff, almost surely), so the chronological rank among the jumps above the cutoff selects at the limit one child of the tree, whose number is its rank by size. The tree is read from the input,
and `Picks`, `Follows` are countable conditions on it up to null sets: births are jumps of cadlag paths. For the exhaustion only a Borel subset of {p ∈ G | Below m} of full measure is needed.
Files: P1995Defs, P598Tree, P1792Node (`bridge_time`), P1866Read, P1866Ends (`codeOf`, `code_ev`), P1994Borel. Named steps: S48.TreeExists, S48.FanTheorem. -/
def Gap1 : Prop := ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] (x : RawSurfaceData Ω) (T : CostUnits) (F : LocalReaders) (L : BlockLimits Ω), IsSurfaceBlocks κ x T F L →
  K13.HasExploration (inputLaw x) → ∀ (c : FiniteChartCode) (G : Set (Ω × MosaicMarks)), MeasurableSet G → (∀ p ∈ G, ∃ bound, p ∈ stableChartEvent x.primary c bound) →
    ∃ E : ℕ → Set (Ω × MosaicMarks), (∀ m, MeasurableSet (E m) ∧ E m ⊆ G) ∧ (∀ᵐ p ∂x.primary.law.prod mosaicMarkLaw, p ∈ G → ∃ m, p ∈ E m) ∧
      ∀ m, ∀ᵐ p ∂x.primary.law.prod mosaicMarkLaw, p ∈ E m → Below m (surfaceInput x p.1) (mosaicRequests c.key.requests) p.2

/-- The exact cut (pointwise, no density). Over linked inputs y has a list of requests of the same form, ranks and seeds which cut it into exactly the pieces of the chart of x, seen through the
similarity. Idea: request by request. The tree address a of a caller of x has the partner φ a of `Skeleton`, with the same cell; child i of a is child i' of φ a, born on the same side at the time θ a τ.
In y choose ONE rational cutoff below the sizes of all named children of φ a, and the chronological rank of each: this gives address, cutoff and rank of the new request. A time s of a caller goes to θ a s, with a rational band around
it (one mark, one axis, so one band: `MarksSeparate`); then `trunk`, `rest` and the cores of the children agree, hence the pieces. A cut of a ring goes to the fraction at which the ring of y passes the same
point: the loop is the same (equal cores), it begins at the same point (at the trunk for a child, at the root point by `SameRoot` for the central ring) and runs in the same direction, and the length has no
atoms. Colour of an address: the signs of the children agree. Seeds of unused keys: 1/2. Files: P1995Defs, P1622Rel (`Skeleton`, `SameRoute`), P1991Frame (`core_reframe`, `trunk_reframe`, `rest_reframe`),
P1866 (limits of the pieces), P1888Rim (`rim_path`), K13Defs. Named steps: S48.TreeExists, S48.FanTheorem. A code which names one child of a caller twice, by two cutoffs, has no partner of the same form with one cutoff. -/
def Gap2 : Prop := OnLinks fun x y z a _ _ e G m Γ => P1629.Normal e.1 → ∀ᵐ r ∂Γ, ∀ᵐ u ∂mosaicMarkLaw, (r.1.1,u) ∈ G → Below m (surfaceInput x r.1.1) (mosaicRequests e.1.key.requests) u →
  ∃ h' l' w₀, Exact x y z a e (r.1.1,u) r.2.1 h' l' w₀

/-- The marks of the block keep a density. For given requests h' and ranks l' the exact cuts have on the marks of the block the values F (r,u), with F Borel, and for almost every r the image of the marks u
in D under F (r,·), with fresh seeds elsewhere, does not charge null sets of points of y. Idea: the block lies in W. A sweep or a terminal of the block is a passage or an end in W, so by `routes`, `ends` its times
in y are those of x in the unit t up to a shift which depends on r and on the passage; two exact cuts of the same piece have the same times (the trunk is simple). A cut of a ring in W: on every arc in W the lengths
of x and y have the ratio t (the field changes by - log t on U; `S04.L4_5`), so the fraction is locally affine in the fraction. So on countably many Borel pieces of (r,u) every mark of the block is an affine
function of the mark with the same number, with positive slope; different numbers stay independent. Borel choice of the shifts: they are determined by the pieces (`K13Borel.borel_reading`). D: the union of these pieces.
Files: P1995Defs, P598Tree, P1992Clock, P1998Rel (`MovedFields`), K13Borel, P1888Rim. Named steps: S04.L4_5, S07.P5_3, S48.FanTheorem. -/
def Gap3 : Prop := OnLinks fun x y z a _ _ e G m Γ => ∀ (h' : ℕ) (l' : List ℕ), ∃ (F : _ × MosaicMarks → Seeds) (D : Set (_ × MosaicMarks)), Measurable F ∧ MeasurableSet D ∧
  (∀ᵐ r ∂Γ, ∀ᵐ u ∂mosaicMarkLaw, (r.1.1,u) ∈ G → Below m (surfaceInput x r.1.1) (mosaicRequests e.1.key.requests) u → ∀ w₀, Exact x y z a e (r.1.1,u) r.2.1 h' l' w₀ →
    (r,u) ∈ D ∧ ∀ k ∈ blockMarks e, F (r,u) (4,[],k) = w₀ (4,[],k)) ∧
  ∀ N : Set (Pt _), MeasurableSet N → ptLaw y N = 0 → ∀ᵐ r ∂Γ, ∀ᵐ u ∂mosaicMarkLaw, (r,u) ∈ D → ∀ᵐ w ∂seedsLaw, (r.2,(mix (blockMarks e) (F (r,u)) w,l')) ∉ N

/-- The chart of y settles. For seeds near the exact ones, outside of a null set of points of y, the requests h' have from some size on one code; it has the groups, the interfaces and the rows of c, and the same walk.
Idea: at a typical point the decisions of a finite chart have limits: validity, separation, order of the cuts, contacts of positive length between two interfaces and coincidence of their ends; they are strict and
so do not change under small moves of the cuts (`I01.ChartCodeStabilizes`, P551). At the exact cut they are read from the pieces, which are the same sets in x and y, so they are those of the chart of x. A mosaic
which covers the sphere of x gives one which covers the sphere of y: this is a property of the list, the walk and the mothers. The rows list the branches in the order of the source, so they agree; signs and order of the
values of branches compare lengths outside of W, and may differ. The slot of `chartMarkKeys` may differ too (it names numbers of targets), so the key of c' is free up to its requests. Files: P1995Defs, P551*, P866Defs,
P1800*, P1866*, P1893Parts. Named steps: I01.ChartCodeStabilizes, S48.TreeExists, S48.FanTheorem, S08.P5_11. -/
def Gap4 : Prop := OnLinks fun x y z a _ _ e G m Γ => ∃ N : Set (_ × MosaicMarks), MeasurableSet N ∧ (y.primary.law.prod mosaicMarkLaw) N = 0 ∧
  AtExact x y z a e G m Γ fun p ω' h' l' w₀ => ∃ V ∈ 𝓝 w₀, ∀ w ∈ V, mixed e ω' l' w₀ w ∉ N → ∃ c', Settled x y e.1 h' c' p (mixed e ω' l' w₀ w)

/-- Equal local types. The code c' is separable, and block b has in both codes the same local type and the same wiring. Idea: kinds and colours: `SameForm`. Rows: equal lists. Sweeps, chunks, terminals, heads: read
from requests and rows. Compiled rows: P866 gives an explicit affine expression for each row, from walk and lift of the realizations; the two charts have the same walk and lift (`TwinWalk`, equal interfaces,
`Exact.callers`), so the expressions are the same in the coordinates which both keys have (outer sizes, changes of sweeps, bridges, sources), and a row does not read the numbers of targets. By `Independent` for c'
(P866/P1540 for codes which hold at a typical point) the compiled matrices agree, so do lattice, residue and recipe, and the clauses of `Separable` carry over. Wiring: for a normal code there is one table
(`P866.Steady`, `P1800.Gap4_of`), and the two charts show the same one; `ends` reads the ports. Compare `P887.Gap2`. Files: P1995Defs, P866*, P1540*, P1800*, P1856Repair, P887Plan. Named steps: S48.TreeExists,
S48.FanTheorem, I01.FiniteChartCompilation. Conclusion since then: c' is normal too. -/
def Gap5 : Prop := OnLinks fun x y z a _ _ e G m Γ => P1629.Normal e.1 → ∃ N : Set (_ × MosaicMarks), MeasurableSet N ∧ (y.primary.law.prod mosaicMarkLaw) N = 0 ∧
  AtExact x y z a e G m Γ fun p ω' h' l' w₀ => ∀ w, mixed e ω' l' w₀ w ∉ N → ∀ c', Settled x y e.1 h' c' p (mixed e ω' l' w₀ w) →
    P1629.Normal c' ∧ c'.Separable ∧ ∀ b' : Fin c'.blocks, b'.val = e.2.val → P1856.SameLocal e ⟨c',b'⟩

/-- The block of y covers K and stays in W. Idea: the pieces of a stable chart and their stars have the same limits (`HasMosaicLimits`), and the pieces cover the sphere. In x no piece outside of the block comes near
z + a K, so the exact pieces of y outside of the block have a positive distance from K; a piece moves little with its cuts at typical times (upper limits of cells are upper semicontinuous in the cut), so this holds for seeds
near w₀ too. Then every flag near K lies in the block and `PiecesNear` holds. The block has the same pieces for w and w₀ (`P1995.block_piece`), and they are compact subsets of W by `PlacesInside` for x; callers below the entries lie in
`blockRegion` (`P1994.whole_region`), and one finite union of balls contains the outside of W (`P591.exists_ballUnion`). Files: P1995Defs, P1995Read, P1994Cells, P1994, P1866 (limits of parts), P596 (`protects_of`).
Named steps: S48.TreeExists, S48.FanTheorem. -/
def Gap6 : Prop := OnLinks fun x y z a K W e G m Γ => ∃ N : Set (_ × MosaicMarks), MeasurableSet N ∧ (y.primary.law.prod mosaicMarkLaw) N = 0 ∧
  AtExact x y z a e G m Γ fun p ω' h' l' w₀ => ∃ V ∈ 𝓝 w₀, ∀ w ∈ V, mixed e ω' l' w₀ w ∉ N → ∀ c', Settled x y e.1 h' c' p (mixed e ω' l' w₀ w) → ∀ b' : Fin c'.blocks, b'.val = e.2.val →
    BlockProtects .marks y c' b' K (mixed e ω' l' w₀ w) ∧ PlacesInside (points W) (blockPlaces .marks y c' b' (mixed e ω' l' w₀ w))

theorem mix_congr {K : Set ℕ} {f g w : Seeds} (h : ∀ k ∈ K, f (4,[],k) = g (4,[],k)) : mix K f w = mix K g w := by
  funext key
  obtain ⟨n,l,k⟩ := key
  unfold mix
  split_ifs with hk
  · obtain ⟨rfl,rfl,hk⟩ := hk; exact h k hk
  · rfl

theorem mix_measurable (K : Set ℕ) : Measurable fun p : Seeds × Seeds => mix K p.1 p.2 := by
  refine measurable_pi_iff.2 fun key => ?_
  unfold mix
  by_cases h : key.1 = 4 ∧ key.2.1 = [] ∧ key.2.2 ∈ K
  · simp only [h, and_self, ite_true]; fun_prop
  · simp only [h, ite_false]; fun_prop

theorem reservoir_of {c c' : FiniteChartCode} (hf : SameForm (mosaicRequests c.key.requests) (mosaicRequests c'.key.requests)) (hg : c'.groups = c.groups) (h : c.HasReservoir) : c'.HasReservoir := by
  obtain ⟨i,q,hq,h1,h2⟩ := h
  have hl : i < (mosaicRequests c'.key.requests).length := by rw [hf.length]; exact (List.getElem?_eq_some_iff.1 hq).1
  have hq' := List.getElem?_eq_getElem hl
  refine ⟨i,_,hq',by rw [hg]; exact h1,?_⟩
  have hs := (hf.form i _ _ hq hq').1
  generalize (mosaicRequests c'.key.requests)[i] = q' at hq' hs
  unfold retainedTerminal at h2 ⊢
  rw [hq] at h2
  rw [hq']
  cases q <;> cases q' <;> simp_all [SameRequest, MosaicRequest.isSweep]

section Pair
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {x : RawSurfaceData Ω} {y : RawSurfaceData Ω'}

/-- A settled chart near an exact cut, with the three properties, is a twin. -/
theorem charts_of {z a : ℂ} {K : Set ℂ} {W : Window} {e : LocalChartType} {p : Ω × MosaicMarks} {ω' : Ω'} {h' : ℕ} {l' : List ℕ} {w₀ w : Seeds} {c' : FiniteChartCode} {b' : Fin c'.blocks}
    (hp : Good .marks x ((fun w => z + a * w) '' K) (points (seen z a W)) e p) (hE : Exact x y z a e p ω' h' l' w₀) (hS : Settled x y e.1 h' c' p (mixed e ω' l' w₀ w)) (hb : b'.val = e.2.val)
    (h1 : c'.Separable) (h2 : P1856.SameLocal e ⟨c',b'⟩) (h3 : BlockProtects .marks y c' b' K (mixed e ω' l' w₀ w))
    (h4 : PlacesInside (points W) (blockPlaces .marks y c' b' (mixed e ω' l' w₀ w))) : ChartsBy P1856.SameLocal x y z a K W e ⟨c',b'⟩ (p,mixed e ω' l' w₀ w) := by
  obtain rfl := hS.requests
  refine ⟨hp,⟨⟨h1,hS.stable,h3⟩,reservoir_of hE.form hS.groups hp.2.1,h4⟩,h2,fun k => ?_⟩
  rw [whole_piece, whole_piece]
  dsimp only
  rw [hS.groups, hb]
  cases hk : (e.1.groups.getD e.2.val [])[k]? with
  | none => rfl
  | some i =>
    simp only [Option.map_some, Option.getD_some]
    rw [block_piece y hE.form ω' l' w₀ w (List.mem_of_getElem? hk)]
    exact hE.pieces i

/-- Almost every pair and mark avoids what is null for the points of a surface. -/
theorem null_at (hi : FieldInputMeasurable) {κ : SurfaceKind} (hx : IsSurface κ x) {A : Ω × MosaicMarks → Prop} (h : ∀ᵐ p ∂x.primary.law.prod mosaicMarkLaw, A p) :
    ∀ᵐ s ∂surfaceLaw .marks x, ∀ᵐ u ∂mosaicMarkLaw, A (s.1,u) := by
  have := P599.marks_sfinite
  have h1 := Measure.ae_ae_of_ae_prod h
  rw [← (hi _ _ x hx .marks (by decide)).2.1] at h1
  exact ae_of_ae_map measurable_fst.aemeasurable h1

/-- Null sets of pairs and marks are null for the points. -/
theorem null_pt (hi : FieldInputMeasurable) {κ : SurfaceKind} (hx : IsSurface κ x) {N : Set (Ω × MosaicMarks)} (hN : MeasurableSet N) (h : (x.primary.law.prod mosaicMarkLaw) N = 0) :
    ptLaw x (ptChart ⁻¹' N) = 0 := by
  have := P599.marks_sfinite
  have h1 : Measurable (ptChart (Ω := Ω)) := measurable_fst.fst.prodMk measurable_snd
  unfold ptLaw
  rw [Measure.measure_prod_null (h1 hN)]
  filter_upwards [null_at hi hx (measure_eq_zero_iff_ae_notMem.1 h)] with s hs
  exact measure_eq_zero_iff_ae_notMem.2 hs

end Pair

/-- **Twins from the six pieces.** -/
theorem WiredTwins_plan (hi : CriticalFK.I01.FieldInputMeasurable) (g1 : CriticalFK.P1995.Gap1) (g2 : CriticalFK.P1995.Gap2) (g3 : CriticalFK.P1995.Gap3) (g4 : CriticalFK.P1995.Gap4)
    (g5 : CriticalFK.P1995.Gap5) (g6 : CriticalFK.P1995.Gap6) : CriticalFK.P1995.WiredTwins := by
  intro κ κ' Ω Ω' _ _ _ _ x y T T' F F' L N t hx hy ex ey hv ht hr z a S ha U W hW K hK hKW e he G hG hg
  have sf := P599.marks_sfinite
  have ps : IsProbabilityMeasure seedLaw := ⟨by simp [seedLaw]⟩
  have ps' : IsProbabilityMeasure seedsLaw := by unfold seedsLaw; infer_instance
  obtain ⟨E,e1,e2,e3⟩ := g1 κ Ω x T F L hx ex e.1 G hG fun p hp => (hg p hp).1.2.1
  refine ⟨E,e1,e2,fun ρ hρ hS m Γ hΓ hl => ?_⟩
  have fin := hΓ.finite
  have o2 := g2 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a S ha U W hW K hK hKW e G hG hg ρ hρ hS m Γ hΓ hl he
  choose J D hJ hD o3 dens using g3 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a S ha U W hW K hK hKW e G hG hg ρ hρ hS m Γ hΓ hl
  obtain ⟨N4,m4,n4,o4⟩ := g4 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a S ha U W hW K hK hKW e G hG hg ρ hρ hS m Γ hΓ hl
  obtain ⟨N5,m5,n5,o5⟩ := g5 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a S ha U W hW K hK hKW e G hG hg ρ hρ hS m Γ hΓ hl he
  obtain ⟨N6,m6,n6,o6⟩ := g6 κ κ' Ω Ω' x y T T' F F' L N t hx hy ex ey hv ht hr z a S ha U W hW K hK hKW e G hG hg ρ hρ hS m Γ hΓ hl
  let R := (Ω × S10.WallSample) × (Ω' × S10.WallSample)
  let Q : Measure (R × (MosaicMarks × Seeds)) := Γ.prod (mosaicMarkLaw.prod seedsLaw)
  let Ψ : LocalChartType × List ℕ → R × (MosaicMarks × Seeds) → Pt Ω × Pt Ω' := fun i q =>
    ((q.1.1,q.2.1),(q.1.2,(mix (blockMarks e) (J i.1.1.key.requests i.2 (q.1,q.2.1)) q.2.2,i.2)))
  have hΨ : ∀ i, Measurable (Ψ i) := fun i => by
    have h1 : Measurable fun q : R × (MosaicMarks × Seeds) => mix (blockMarks e) (J i.1.1.key.requests i.2 (q.1,q.2.1)) q.2.2 :=
      (mix_measurable _).comp (((hJ _ _).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd)
    exact (measurable_fst.fst.prodMk measurable_snd.fst).prodMk (measurable_fst.snd.prodMk (h1.prodMk measurable_const))
  let C : LocalChartType → Set (Pt Ω × Pt Ω') := fun e' => {q | P1629.Normal e'.1 ∧ ChartsBy P1856.SameLocal x y z a K W e e' (ptChart q.1,ptChart q.2)}
  have hC : ∀ e', MeasurableSet (C e') := fun e' => by
    have h1 : Measurable fun q : Pt Ω × Pt Ω' => (ptChart q.1,ptChart q.2) :=
      (measurable_fst.fst.fst.prodMk measurable_fst.snd).prodMk (measurable_snd.fst.fst.prodMk measurable_snd.snd)
    exact (MeasurableSet.const _).inter (h1 (charts_measurable P1856.SameLocal hx.1 hy.1 ha hK W e e'))
  let A : LocalChartType × List ℕ → Set (R × (MosaicMarks × Seeds)) := fun i => {q | (q.1,q.2.1) ∈ D i.1.1.key.requests i.2} ∩ Ψ i ⁻¹' C i.1
  have hA : ∀ i, MeasurableSet (A i) := fun i => ((measurable_fst.prodMk measurable_snd.fst) (hD _ _)).inter (hΨ i (hC i.1))
  let Λ₀ : Measure (Pt Ω × Pt Ω') := Measure.sum fun i => (Q.restrict (A i)).map (Ψ i)
  -- null sets of Λ₀
  have null : ∀ M, MeasurableSet M → (Λ₀ M = 0 ↔ ∀ i, ∀ᵐ r ∂Γ, ∀ᵐ u ∂mosaicMarkLaw, ∀ᵐ w ∂seedsLaw, (r,(u,w)) ∉ Ψ i ⁻¹' M ∩ A i) := fun M hM => by
    rw [Measure.sum_apply_eq_zero' hM]
    refine forall_congr' fun i => ?_
    rw [Measure.map_apply (hΨ i) hM, Measure.restrict_apply (hΨ i hM)]
    exact triple_null ((hΨ i hM).inter (hA i))
  have t1 : Λ₀.toFinite ≪ Λ₀ := toFinite_absolutelyContinuous _
  have t2 : Λ₀ ≪ Λ₀.toFinite := absolutelyContinuous_toFinite _
  have ms : Measurable (samples (Ω := Ω) (Ω' := Ω')) := measurable_fst.fst.prodMk measurable_snd.fst
  have i1 := (hi _ _ x hx.1 .marks (by decide)).1
  have i2 := (hi _ _ y hy.1 .marks (by decide)).1
  refine ⟨Λ₀.toFinite,⟨inferInstance,(t1.map measurable_fst).trans ?_,(t1.map measurable_snd).trans ?_⟩,(t1.map ms).trans ?_,?_,t1.ae_le ?_⟩
  · -- points of x
    refine Measure.AbsolutelyContinuous.mk fun M hM h0 => ?_
    rw [Measure.map_apply measurable_fst hM, null _ (measurable_fst hM)]
    intro i
    filter_upwards [hΓ.fst_ae (Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.1 h0))] with r h
    filter_upwards [h] with u hu
    exact .of_forall fun w hw => hu hw.1
  · -- points of y
    refine Measure.AbsolutelyContinuous.mk fun M hM h0 => ?_
    rw [Measure.map_apply measurable_snd hM, null _ (measurable_snd hM)]
    intro i
    filter_upwards [dens i.1.1.key.requests i.2 M hM h0] with r h
    filter_upwards [h] with u hu
    by_cases hD' : (r,u) ∈ D i.1.1.key.requests i.2
    · filter_upwards [hu hD'] with w hw hq
      exact hw hq.1
    · exact .of_forall fun w hw => hD' hw.2.1
  · -- samples
    refine Measure.AbsolutelyContinuous.mk fun M hM h0 => ?_
    rw [Measure.map_apply ms hM, null _ (ms hM)]
    intro i
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with r h
    exact .of_forall fun u => .of_forall fun w hw => h hw.1
  · -- every good sample is reached
    refine Measure.AbsolutelyContinuous.trans ?_ (t2.map ms)
    refine Measure.AbsolutelyContinuous.mk fun M hM h0 => ?_
    rw [Measure.map_apply ms hM, null _ (ms hM)] at h0
    rw [Measure.restrict_apply hM, measure_eq_zero_iff_ae_notMem]
    have av : ∀ N : Set (Ω' × MosaicMarks), MeasurableSet N → (y.primary.law.prod mosaicMarkLaw) N = 0 → ∀ᵐ r ∂Γ, ∀ i : ℕ × List ℕ, ∀ᵐ u ∂mosaicMarkLaw, (r,u) ∈ D i.1 i.2 →
        ∀ᵐ w ∂seedsLaw, mixed e r.2.1 i.2 (J i.1 i.2 (r,u)) w ∉ N := fun N hN h => ae_all_iff.2 fun i => by
      have h1 : Measurable (ptChart (Ω := Ω')) := measurable_fst.fst.prodMk measurable_snd
      refine dens i.1 i.2 (ptChart ⁻¹' N) (h1 hN) (null_pt hi hy.1 hN h)
    filter_upwards [o2,ae_all_iff.2 fun i : ℕ × List ℕ => o3 i.1 i.2,av N4 m4 n4,av N5 m5 n5,av N6 m6 n6,o4,o5,o6,ae_all_iff.2 h0,hΓ.fst_ae (null_at hi hx.1 (e3 m))]
      with r a2 a3 v4 v5 v6 a4 a5 a6 h0 b1
    rintro ⟨hr,hu⟩
    refine hu (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [a2,ae_all_iff.2 a3,ae_all_iff.2 v4,ae_all_iff.2 v5,ae_all_iff.2 v6,a4,a5,a6,ae_all_iff.2 h0,b1] with u a2 a3 v4 v5 v6 a4 a5 a6 h0 b1 hE
    have hG' : (r.1.1,u) ∈ G := (e1 m).2 hE
    have hb := b1 hE
    obtain ⟨h',l',w₀,hX⟩ := a2 hG' hb
    obtain ⟨hD',hJ'⟩ := a3 (h',l') hG' hb w₀ hX
    have hm : ∀ w, mixed e r.2.1 l' (J h' l' (r,u)) w = mixed e r.2.1 l' w₀ w := fun w => by unfold mixed; rw [mix_congr hJ']
    obtain ⟨V4,q4,s4⟩ := a4 hG' hb h' l' w₀ hX
    obtain ⟨V6,q6,s6⟩ := a6 hG' hb h' l' w₀ hX
    refine near_pos hX.cube (Filter.inter_mem q4 q6) (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [v4 (h',l') hD',v5 (h',l') hD',v6 (h',l') hD',ae_all_iff.2 h0] with w w4 w5 w6 h0 hV
    simp only [hm] at w4 w5 w6
    obtain ⟨c',hS'⟩ := s4 w hV.1 w4
    have hbl : e.2.val < c'.blocks := by unfold FiniteChartCode.blocks; rw [hS'.rows]; exact e.2.isLt
    obtain ⟨p0,p1,p2⟩ := a5 hG' hb h' l' w₀ hX w w5 c' hS'
    obtain ⟨p3,p4⟩ := s6 w hV.2 w6 c' hS' ⟨e.2.val,hbl⟩ rfl
    have ch := charts_of (hg _ hG') hX hS' (b' := ⟨e.2.val,hbl⟩) rfl p1 (p2 _ rfl) p3 p4
    refine h0 (⟨c',⟨e.2.val,hbl⟩⟩,l') ⟨hr,?_,?_⟩
    · change (r,u) ∈ D c'.key.requests l'
      rw [hS'.requests]; exact hD'
    · change P1629.Normal c' ∧ ChartsBy P1856.SameLocal x y z a K W e _ ((r.1.1,u),mixed e r.2.1 l' (J c'.key.requests l' (r,u)) w)
      rw [hS'.requests, hm]; exact ⟨p0,ch⟩
  · -- twins
    have mC : MeasurableSet (⋃ e', C e') := .iUnion hC
    have h1 : Λ₀ (⋃ e', C e')ᶜ = 0 := by
      rw [null _ mC.compl]
      exact fun i => .of_forall fun r => .of_forall fun u => .of_forall fun w hw => hw.1 (mem_iUnion.2 ⟨i.1,hw.2.2⟩)
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h1] with q hq
    obtain ⟨e',h1,h2⟩ := mem_iUnion.1 (not_not.1 hq)
    exact ⟨e',⟨he,h1⟩,h2⟩

/-- The same with the local types of the present text. -/
theorem RootedTwins_plan (hi : CriticalFK.I01.FieldInputMeasurable) (g1 : CriticalFK.P1995.Gap1) (g2 : CriticalFK.P1995.Gap2) (g3 : CriticalFK.P1995.Gap3) (g4 : CriticalFK.P1995.Gap4)
    (g5 : CriticalFK.P1995.Gap5) (g6 : CriticalFK.P1995.Gap6) : CriticalFK.P1995.RootedTwins :=
  rooted_of_wired (WiredTwins_plan hi g1 g2 g3 g4 g5 g6)

end CriticalFK.P1995
