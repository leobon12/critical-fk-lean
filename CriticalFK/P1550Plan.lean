import CriticalFK.P1550Assemble
import CriticalFK.P1895Final
import CriticalFK.P1809

/-! P1550: PLAN for private pools of disjoint patches, for `P1550.PatchPools` = `P1868.PatchPools` with the hypothesis `P1816.MixedPair`. Proved here: the assembly. The pool of patch i is one code for the seeds of the central loop, the seeds of the directions
(`P1868.Gap2`, spot `patch (U i)`), and the seeds of the ends for every component of U i. Three gaps are left, independent of each other. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1550
open CriticalFK.I01 CriticalFK.P1759
open CriticalFK.P1602 (RootView rootView)
open K13 (Data IsExploration)
open P1868 (Full IsTidy)

/-- **Central loops in patches** (as `P1868.RootPools`, for any disjoint windows in place of prototype and shells, and without the comparison `moved`). By `MixedPair` the central
loop is loop l with chance w l / sum of all w, w l = shape.weight (e^h len l), and the sum is finite. Give every loop an independent exponential time E l and let the central loop be
the one with the least E l / w l: these times are independent of both fields. Patch i holds the times of the loops inside U i, by a number which reads the local
fields only; the loops of disjoint windows are different; an empty slot gets a fresh time. If the central loop lies in U i it is the least one there: ONE candidate (N = 1). The kernel ρ is the
conditional law of all times given fields and central loop. To read in U: the loops (`P1758Read.good_reader`, for any U) and their lengths (`P1818Read`, `P1818Chart`: `P1818.Cuts.value`,
`all_cuts`, `total_chart`; there written for ring windows, so state it for a window which leaves room). Models: P1758Pools, P1758Pick, P1816Input, P1817Pools (`rootPools_at`). J is independent of the choice, given its loops.
Test: windows with several components, empty windows, no loop in U (N = 0 is allowed). -/
def Gap1 : Prop := ∀ (Ω : Type) [MeasurableSpace Ω] (x : RawSurfaceData Ω), IsSurface .free x → P1816.MixedPair (I01.inputLaw x) →
  ∀ (n : ℕ) (U : Fin n → Window), (∀ i, LeavesRoom (U i)) → (Pairwise fun i j => Disjoint (U i : Set ℂ) (U j : Set ℂ)) → ∃ ρ, RootsAt x U ρ

/-- **Ends in a countable family of disjoint windows at once** (as `P1868.Gap8`, without shells; `Gap8` takes one spot at a time and cannot serve for the components of a patch). Sources,
targets and ρ are independent given the frame, uniform by boundary length (`K13.IsExploration.fresh`; both fields enter by `P599.fieldInputLaw_eq`). No Poisson times are needed: for a caller with name a in level K
(1) the subsequence of its targets in level K is iid by the length there; (2) it comes from the subsequence in level K-1 by a sequence of bits "in the new shell or not"
with chance length(shell)/length(level K), and by a second iid sequence of places in the shell; bits and both subsequences are independent. So the seeds, one block for every (window, kind, K, a, j), are bits against
that chance and places by a fixed Borel isomorphism. If the length in level K-1 is 0 begin with a fresh sequence. Only one lemma of probability: an iid sequence and a set A of
chance in (0,1): bits, subsequence in A, subsequence outside of A are independent; the same for countably many disjoint sets (the windows). (3) The source is read as the first member of an iid list
(the first member in A is the first member, if that lies in A); ρ too, under one constant name, since only one caller asks. E is the conditional law of the seeds given
the sample. Names separate the callers with length in a level (`IsNaming.apart`), only almost surely measurable (`IsNaming.measurable`, `K13.rootCaller`: P1860, K13Law `freshPair_ae`). Files: P227PoolKernel, P227Laws, P1759Law (`peel`),
P599Kernel, P1868Use (`joint_ae`). Kind 1 is excluded by `Met`. -/
def Gap2 : Prop := P1868.ForLaws fun Λ => ∀ N, IsNaming (Λ.map K13.frameOf) N → ∀ (I : Type) [Countable I] (C : I → Window), (∀ i, LeavesRoom (C i)) →
  (Pairwise fun i j => Disjoint (C i : Set ℂ) (C j : Set ℂ)) → ∃ E, EndsAt Λ N C E

/-- **Reading, no probability.** Explorations ω t which show their ends in a connected window C by the same seeds s fall into finitely many classes for `K13.SameLocal`. Take a level K of C which contains the closure of O
(`P1759.inner_exhausts`). The colour of t is: its class at level K; the bits "central loop inside O", "ρ in V", "the pole is on the blue side of the central loop"; and the finite set of codes (names at levels up to K) of the
callers which cross from V out of O and have their source in V, with a mark on the blue root caller. Finite: such callers have diameter at least dist(V, complement of O) (`Typ.large`, `LargeFinite`), and
partners have equal codes, so within a class the set of all crossing codes is the same (`P1896.union_finite`, `classes_of_finite`). Clause 1, 2: `AgreeIn`. Clause 3 (caller inside O): the partner is this caller
(`Typ.unique`), ends lie on the rim, so in O (`Nice.ends`, `P223Share.rim_point`, `P1896.Typ.disks`), and `Shown` gives equal values. Clause 4: the partner crosses too (else it lies in O and is equal); if one source is in V, equal colours
and `apart` give that both are in level K, so `Shown` applies; the list of targets in V is read from the list in level K. Clause ρ: ρ is a point of the central loop (`IsTour.blue`); if the loop lies in O, the blue root callers have the same domain by the
third bit, so equal length; else the blue root caller crosses, is found by its mark, and `apart` identifies it. Kind 1: all ends are the pole (`P1868.source_half`, `localTarget_half`).
Files: P1896Copies (`rim_eq`, `agree_mono`), P1896Slots, P227Tame, K13Roots (`kind_zero`, `side_eq`), P209TwoSides. -/
def Gap3 : Prop := ∀ (N : Spot → ℕ → Base → ℕ → ℕ) (C : Window), LeavesRoom C → IsPreconnected (C : Set ℂ) →
  ∀ (ω : ℕ → Full) (s : Seeds) (S : ℕ → (ℕ → ℕ) → Measure Sph → Seeds → Sph) (T : ℕ → (ℕ → ℕ) → Measure Sph → Seeds → ℕ → Option Sph) (R : ℕ → Measure Sph → Seeds → Sph),
    (∀ t, Nice (ω t)) → (∀ t t', frameData C (K13.frameOf (ω t)) = frameData C (K13.frameOf (ω t'))) →
    NamesAgree N C (fun t => K13.frameOf (ω t)) → (∀ t, NamesApart N C (ω t)) →
    (∀ t K, Shown N C K (S K) (T K) (R K) (ω t) s) →
    ∀ V O : Window, P598.Inside V O → P598.Inside O C → IsPreconnected (O : Set ℂ) → Classes (fun w w' => K13.SameLocal V O w.2 w'.2) ω

section Assembly

/-- Names, ends and reading together, for the pool of one patch. -/
theorem patch_shows (g3 : Gap3) {Λ : Measure Full} [IsProbabilityMeasure Λ] {U : Window} (hU : LeavesRoom U) {N : Spot → ℕ → Base → ℕ → ℕ} {P : Type} [MeasurableSpace P]
    (B : Kernel Full (P × (ℕ → Seeds))) [IsMarkovKernel B] (hn : ∀ᵐ w ∂Λ, Nice w) (hp : ∀ k, ∀ᵐ w ∂Λ, NamesApart N (comp U k) w)
    (ha : ∀ k, OnFull Λ U B fun r => NamesAgree N (comp U k) fun s => K13.frameOf (r.2 s))
    {S : ℕ → ℕ → (ℕ → ℕ) → Measure Sph → Seeds → Sph} {T : ℕ → ℕ → (ℕ → ℕ) → Measure Sph → Seeds → ℕ → Option Sph} {R : ℕ → ℕ → Measure Sph → Seeds → Sph}
    (hs : ∀ᵐ r ∂Λ ⊗ₘ B, ∀ k K, Shown N (comp U k) K (S k K) (T k K) (R k K) r.1 (r.2.2 k)) :
    OnFull Λ U B fun r => ∀ V O : Window, P598.Inside V O → P598.Inside O U → IsPreconnected (O : Set ℂ) →
      Classes (fun w w' => K13.SameLocal V O w.2 w'.2) r.2 := by
  have h1 := onFull_typical (Λ := Λ) (U := U) B (T := fun r => Nice r.1 ∧ ∀ k, NamesApart N (comp U k) r.1)
    (P599.ae_fst_compProd Λ B (hn.and (ae_all_iff.2 hp)))
  have h2 := onFull_typical (Λ := Λ) (U := U) B hs
  have h3 := onFull_data (Λ := Λ) (U := U) B
  intro _
  filter_upwards [ae_all_iff.2 fun k => @ha k _, h1, h2, h3] with l l1 l2 l3 l4
  filter_upwards [ae_all_iff.2 l1, l2, l3, l4] with ω w1 w2 w3 w4 V O hV hO hc
  obtain ⟨k, hk⟩ := inside_comp hO hc
  refine g3 N (comp U k) (comp_room hU k) (comp_connected U k) ω (l.2.2 k) (S k) (T k) (R k) (fun t => (w2 t).1) (fun t t' => ?_) (w1 k)
    (fun t => (w2 t).2 k) (fun t K => w3 t k K) V O hV hk hc
  rcases (U : Set ℂ).eq_empty_or_nonempty with e0 | hne
  · have e : comp U k = U := by
      refine TopologicalSpace.Opens.ext (Subset.antisymm (comp_le _ k) ?_)
      rw [e0]; exact empty_subset _
    rw [e]; exact w4 t t'
  · have := congrArg (H24.shrink (comp U k)) (w4 t t')
    rwa [H24.shrink_frameData (comp_le _ k) hne, H24.shrink_frameData (comp_le _ k) hne] at this

/-- Finitely many classes of copies on every connected window inside U (`K13.Knows`). -/
def Known (U : Window) (ω : ℕ → Full) : Prop :=
  ∀ V O : Window, P598.Inside V O → P598.Inside O U → IsPreconnected (O : Set ℂ) → Classes (fun w w' => K13.SameLocal V O w.2 w'.2) ω

/-- All seeds of one patch in one code. -/
def oneCode : (Seeds × Seeds) × (ℕ → Seeds) ≃ᵐ Seeds := ((MeasurableEquiv.refl (Seeds × Seeds)).prodCongr many).trans encode₃

theorem ends_choose {Λ : Measure Full} {n : ℕ} {U : Fin n → Window} (i : Fin n) {N : Spot → ℕ → Base → ℕ → ℕ}
    {E : Kernel Full (Fin n × ℕ → Seeds)} (hE : EndsAt Λ N (fun p : Fin n × ℕ => comp (U p.1) p.2) E) :
    ∃ (S : ℕ → ℕ → (ℕ → ℕ) → Measure Sph → Seeds → Sph) (T : ℕ → ℕ → (ℕ → ℕ) → Measure Sph → Seeds → ℕ → Option Sph) (R : ℕ → ℕ → Measure Sph → Seeds → Sph),
      ∀ k, ∀ᵐ r ∂Λ ⊗ₘ E, ∀ K, Shown N (comp (U i) k) K (S k K) (T k K) (R k K) r.1 (r.2 (i,k)) := by
  have hs := hE.2.2
  choose S T R h using hs
  exact ⟨fun k => S (i,k), fun k => T (i,k), fun k => R (i,k), fun k => ae_all_iff.2 (h (i,k))⟩

/-- The same for the seeds of all patches: the pool of patch i. -/
theorem patch_known (g3 : Gap3) {Λ : Measure Full} [IsProbabilityMeasure Λ] {n : ℕ} {U : Fin n → Window} (i : Fin n) (hU : LeavesRoom (U i)) {N : Spot → ℕ → Base → ℕ → ℕ}
    {E : Kernel Full (Fin n × ℕ → Seeds)} (hE : EndsAt Λ N (fun p : Fin n × ℕ => comp (U p.1) p.2) E)
    (κ₁ : Kernel P1759.Frame (Seeds × Seeds)) [IsMarkovKernel κ₁] (hn : ∀ᵐ w ∂Λ, Nice w) (hp : ∀ k, ∀ᵐ w ∂Λ, NamesApart N (comp (U i) k) w)
    (ha : ∀ k, OnCopies (Λ.map K13.frameOf) (U i) κ₁ (NamesAgree N (comp (U i) k))) :
    OnFull Λ (U i) (κ₁.comap K13.frameOf K13.frameOf_measurable ×ₖ E.map fun e k => e (i,k)) fun r => Known (U i) r.2 := by
  obtain ⟨S, T, R, hs⟩ := ends_choose i hE
  have iE := hE.1
  have iEi := Kernel.IsMarkovKernel.map E (slice_measurable (n := n) i)
  have hsB := slice_shows (Λ := Λ) (κ₁.comap K13.frameOf K13.frameOf_measurable) (T := fun k w s => ∀ K, Shown N (comp (U i) k) K (S k K) (T k K) (R k K) w s) i hs
  have hfr : ∀ k, OnFull Λ (U i) (κ₁.comap K13.frameOf K13.frameOf_measurable ×ₖ E.map fun e k => e (i,k))
      fun r => NamesAgree N (comp (U i) k) fun s => K13.frameOf (r.2 s) := fun k => onFull_frame κ₁ _ (slice_free hE.2.1 i) (ha k)
  intro _
  exact patch_shows g3 hU _ hn hp hfr hsB

/-- The same in one code. -/
theorem patch_knows (g3 : Gap3) {Λ : Measure Full} [IsProbabilityMeasure Λ] {n : ℕ} {U : Fin n → Window} (i : Fin n) (hU : LeavesRoom (U i)) {N : Spot → ℕ → Base → ℕ → ℕ}
    {E : Kernel Full (Fin n × ℕ → Seeds)} (hE : EndsAt Λ N (fun p : Fin n × ℕ => comp (U p.1) p.2) E)
    (κ₁ : Kernel P1759.Frame (Seeds × Seeds)) [IsMarkovKernel κ₁] (hn : ∀ᵐ w ∂Λ, Nice w) (hp : ∀ k, ∀ᵐ w ∂Λ, NamesApart N (comp (U i) k) w)
    (ha : ∀ k, OnCopies (Λ.map K13.frameOf) (U i) κ₁ (NamesAgree N (comp (U i) k))) :
    OnFull Λ (U i) ((κ₁.comap K13.frameOf K13.frameOf_measurable ×ₖ E.map fun e k => e (i,k)).map oneCode) fun r => Known (U i) r.2 := by
  have iE := hE.1
  have iEi := Kernel.IsMarkovKernel.map E (slice_measurable (n := n) i)
  have key := patch_known g3 i hU hE κ₁ hn hp ha
  intro _
  exact onFull_encode _ oneCode (R := Known (U i)) key

end Assembly

/-- **The pools of the patches**, from the pieces. -/
theorem patchPools_of (hF : FieldInputMeasurable) (h0 : S02.CLE4SphereLaw) (h1 : S10.P6_1) (hm : S10.L6_8)
    (hD : P1868.ForLaws fun Λ => DirectionPoolExists (Λ.map K13.frameOf)) (hS : P1868.ForLaws fun Λ => SignedLocal (Λ.map K13.frameOf))
    (hN : P1868.ForLaws fun Λ => ∃ N, IsNaming (Λ.map K13.frameOf) N) (g1 : Gap1) (g2 : Gap2) (g3 : Gap3) : PatchPools := by
  intro Ω _ x TT FF LL hb hP q hq ht n K U hU
  have hx := hb.1
  have hroom : ∀ i, LeavesRoom (U i) := fun i => (hU.1 i).2.2
  obtain ⟨D, iD, hD⟩ := hD Ω x hx q hq ht
  have hS := hS Ω x hx q hq ht
  obtain ⟨N, hN⟩ := hN Ω x hx q hq ht
  obtain ⟨ρ, iρ, hρ, hl⟩ := g1 Ω x hx hP n U hroom hU.2
  let C : Fin n × ℕ → Window := fun p => comp (U p.1) p.2
  have hC : Pairwise fun a b => Disjoint (C a : Set ℂ) (C b : Set ℂ) := by
    rintro ⟨i,k⟩ ⟨j,l⟩ hne
    by_cases hij : i = j
    · subst hij
      exact comp_disjoint (U i) fun e : k = l => hne (by rw [e])
    · exact (hU.2 hij).mono (comp_le (U i) k) (comp_le (U j) l)
  obtain ⟨E, hE'⟩ := g2 Ω x hx q hq ht N hN (Fin n × ℕ) C (fun p => comp_room (hroom p.1) p.2) hC
  have iE := hE'.1
  have hE := hE'.2.1
  have iq : IsMarkovKernel q := hq.markov
  have hin := hF .free Ω x hx .marks (by decide)
  have i0 := hin.1
  have ip : IsProbabilityMeasure (fieldInputLaw .marks x) := (Measure.isProbabilityMeasure_map_iff hin.2.2.1).2 i0
  let Λ : Measure Full := K13.jointInput x q
  have iΛ : IsProbabilityMeasure Λ := K13.joint_probability q
  let μ : Measure P1759.Frame := Λ.map K13.frameOf
  have mf : Measurable K13.frameOf := K13.frameOf_measurable
  have iμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).2 inferInstance
  have mr : Measurable rootView :=
    (P589.inputFields_measurable P589.gaugeTarget_measurable .marks).prodMk
      ((P589.Colours.gaugeLoop_measurable .marks).comp (by fun_prop : Measurable fun v : FieldInput => v.1.2.1.1))
  have eR : μ.map Prod.fst = (fieldInputLaw .marks x).map rootView := by
    have h1 : Λ.map Prod.fst = fieldInputLaw .marks x := Measure.fst_compProd _ _
    rw [← h1, Measure.map_map mr measurable_fst, Measure.map_map measurable_fst mf]; rfl
  have eF : (μ.map Prod.fst).map Prod.fst = (fieldInputLaw .marks x).map (inputFields .marks) := by
    rw [eR, Measure.map_map measurable_fst mr]; rfl
  have iF : IsProbabilityMeasure ((fieldInputLaw .marks x).map (inputFields .marks)) :=
    (Measure.isProbabilityMeasure_map_iff (P589.inputFields_measurable P589.gaugeTarget_measurable _).aemeasurable).2 inferInstance
  have iE' := Kernel.IsMarkovKernel.map E (gatherAll_measurable (n := n))
  let A : Kernel Full (((Fin n → Seeds) × (Fin n → Seeds)) × (Fin n → Seeds)) :=
    (((ρ.comap (Prod.fst : P1759.Frame → RootView) measurable_fst) ×ₖ piKernel fun i => D (.patch (U i))).comap K13.frameOf mf) ×ₖ (E.map gatherAll)
  refine ⟨A.map encodeAll, ⟨Kernel.IsMarkovKernel.map _ encodeAll_measurable, ?_⟩, fun i => ?_⟩
  · -- the law
    have h1 := joint_law Λ mf measurable_fst measurable_fst ρ (piKernel fun i => D (.patch (U i))) (E.map gatherAll) (gather_free hE)
      (hD.fresh (Fin n) (fun i => .patch (U i)) fun i j hij => hU.2 hij) (by rw [eF, eR]; exact hρ)
    rw [eF] at h1
    have h2 := congrArg (Measure.map (Prod.map id encodeAll)) h1
    have m1 : Measurable fun r : Full × (((Fin n → Seeds) × (Fin n → Seeds)) × (Fin n → Seeds)) => ((K13.frameOf r.1).1.1,r.2) :=
      ((measurable_fst.comp (measurable_fst.comp mf)).comp measurable_fst).prodMk measurable_snd
    rw [Measure.map_map (measurable_id.prodMap encodeAll_measurable) m1,
      ← Measure.map_prod_map _ _ measurable_id encodeAll_measurable, Measure.map_id, encodeAll_law.map_eq] at h2
    rw [← h2]
    change (Λ ⊗ₘ A.map encodeAll).map _ = _
    have m2 : Measurable fun r : Full × (Fin n → Seeds) => (inputFields .marks r.1.1,r.2) :=
      ((P589.inputFields_measurable P589.gaugeTarget_measurable .marks).comp measurable_fst.fst).prodMk measurable_snd
    rw [Measure.compProd_map encodeAll_measurable, Measure.map_map m2 (measurable_id.prodMap encodeAll_measurable)]
    rfl
  · -- what the pool of patch i shows
    have m : Measurable fun p : Fin n → Seeds => p i := measurable_pi_apply i
    have iρi := Kernel.IsMarkovKernel.map ρ m
    let κ₁ : Kernel P1759.Frame (Seeds × Seeds) := ((ρ.map fun p => p i).comap (Prod.fst : P1759.Frame → RootView) measurable_fst) ×ₖ D (.patch (U i))
    -- the frames
    have hd := hD.shows (.patch (U i)) (hroom i) Seeds ((ρ.map fun p => p i).comap (Prod.fst : P1759.Frame → RootView) measurable_fst)
    obtain ⟨Nr, f, hNr, hf, hl⟩ := hl i
    have hl' : ∀ᵐ r ∂(μ.map Prod.fst) ⊗ₘ (ρ.map fun p => p i), r.1.2.trace ⊆ onSphere (U i) →
        ∃ j < Nr (S16.localFields (U i) r.1.1,r.2), r.1.2 = f (S16.localFields (U i) r.1.1,r.2) j := by
      rw [eR, Measure.compProd_map m]
      refine P192.ae_map_push (measurable_id.prodMap m) ?_
      exact hl
    have hr := root_classes (μ := μ) (ρ.map fun p => p i) (D (.patch (U i))) hNr hf hl'
    have hap : ∀ k, ∀ᵐ w ∂Λ, NamesApart N (comp (U i) k) w := fun k =>
      ae_all_iff.2 fun K => ae_of_ae_map mf.aemeasurable (hN.apart (.patch (comp (U i) k)) K)
    have key := patch_knows g3 i (hroom i) hE' κ₁ (nice_ae h0 h1 hm hF hx hq ht) hap (agree_component hS hN (hroom i) κ₁ hd hr)
    rw [show (A.map encodeAll).map (fun p => p i) = (κ₁.comap K13.frameOf mf ×ₖ E.map fun e k => e (i,k)).map oneCode from pick_kernel ρ (fun i => D (.patch (U i))) E i]
    intro _
    exact key

/-- **Private pools for disjoint patches**: `P1550.PatchPools` (the text of `P1868.PatchPools` with `P1816.MixedPair`) from the three gaps, three open pieces of the plan
P1868 and named steps. -/
theorem PatchPools_plan (hF : CriticalFK.I01.FieldInputMeasurable) (r2 : CriticalFK.S43.U6_1a_signs) (r3 : CriticalFK.S02.CLE4SphereLaw)
    (r4 : CriticalFK.S10.U6_1c_disk) (r5 : CriticalFK.S10.U6_1c_removal) (r6 : CriticalFK.S10.P6_1) (r8 : CriticalFK.S10.L6_8) (r7 : CriticalFK.S08.P5_9)
    (s1 : CriticalFK.S44.Q13_chart) (s2 : CriticalFK.S44.Q13_fresh) (s3 : CriticalFK.S44.Q13_transport)
    (s4 : CriticalFK.S44.CritMap_exists) (s5 : CriticalFK.S44.Q13_trunk) (s6 : CriticalFK.S44.Q13_loops) (s7 : CriticalFK.S44.Q13_dense)
    (c2 : CriticalFK.P1868.Gap2) (c5 : CriticalFK.P1868.Gap5) (c6 : CriticalFK.P1868.Gap6)
    (g1 : CriticalFK.P1550.Gap1) (g2 : CriticalFK.P1550.Gap2) (g3 : CriticalFK.P1550.Gap3) : CriticalFK.P1550.PatchPools :=
  patchPools_of hF r3 r6 r8 (fun Ω _ x hx q hq ht => c2 Ω x hx q hq ht (P1809.FairCoins_of r3 r7 r6 r2 s6 s7 s1 s2 s3 s4 s5 Ω x hx q hq))
    (P1895.Gap3_of r2 r3 r4 r5 r6 s1 s2 s3 s4 s5 s6 s7)
    (fun Ω _ x hx q hq ht => c6 Ω x hx q hq ht (P1896.Gap4_of r3 r6 r8 hF Ω x hx q hq ht) (c5 Ω x hx q hq ht)) g1 g2 g3

end CriticalFK.P1550
#print axioms CriticalFK.P1550.patchPools_of
#print axioms CriticalFK.P1550.PatchPools_plan
