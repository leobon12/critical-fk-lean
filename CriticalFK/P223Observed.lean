import CriticalFK.P223Model
import CriticalFK.P223Charts
import CriticalFK.P223Select

/-! The restricted pattern of the i-th caller of the r-th root, read on a
rational window with normalised depth labels: a measurable reading of one copy. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P223
open S10 S11

/-- A rational observation window with a finite rational family of charts. -/
structure ObsIx where
  win : List BallIx
  charts : List BallIx

def ObsIx.Valid (K : Set ℂ) (U : Window) (v : ObsIx) : Prop :=
  K ⊆ points (rwin v.win) ∧ closure (points (rwin v.win)) ⊆ points U ∧
    (∀ b ∈ v.charts, closure (points (rball b)) ⊆ points U) ∧
    K ⊆ ⋃ b ∈ v.charts, points (rball b)

theorem side_countable : Countable Side :=
  Function.Injective.countable (f := fun s : Side => decide (s = .left)) fun s t h => by
    cases s <;> cases t <;> simp_all

abbrev CallerIx := ℕ × Side × List ℕ

def noPattern : CellPattern := ⟨⊥, emptyLayer, fun _ => emptyLayer, fun _ _ _ => false, false, 0, []⟩

section
variable (d : DepthReader) (L : LiftFamily) (U : Window) (p q : Sph)

def callerAt (J : AuxiliaryField) (r : ℕ) (i : CallerIx) : UnroutedCaller :=
  modelCaller d L J r i.1 i.2.1 i.2.2

def Eligible (V : Window) (J : AuxiliaryField) (r : ℕ) (i : CallerIx) : Prop :=
  RingSeparates J r p q ∧ CanonAt d L J r i.1 i.2.1 i.2.2 ∧
    CrossingCaller (callerAt d L J r i) (points V) (points U)

/-- The least depth of an eligible caller used in the ball b. -/
def leastDepth (V : Window) (J : AuxiliaryField) (r : ℕ) (b : BallIx) : ℕ :=
  leastIndex fun k => ∃ i, Eligible d L U p q V J r i ∧
    UsedIn (callerAt d L J r i) (points (rball b)) ∧ (callerAt d L J r i).depth = k

def obsOrigins (v : ObsIx) (J : AuxiliaryField) (r : ℕ) : DepthOrigins :=
  v.charts.map fun b => (rball b, 2 * (((leastDepth d L U p q (rwin v.win) J r b) / 2 : ℕ) : ℤ))

def observed (v : ObsIx) (r : ℕ) (i : CallerIx) (J : AuxiliaryField) : CellPattern :=
  if Eligible d L U p q (rwin v.win) J r i then
    restrictCaller (callerAt d L J r i) (rwin v.win) (obsOrigins d L U p q v J r)
  else noPattern

variable {d L U p q}

theorem restrict_withDepth (C : UnroutedCaller) (V : Window) (o : DepthOrigins) :
    restrictCaller C V o = { restrictCaller C V [] with
      relativeDepth := o.map fun e =>
        if UsedIn C (points e.1) then some ((C.depth : ℤ) - e.2) else none } := by
  have h : (restrictCaller C V o).relativeDepth = o.map fun e =>
      if UsedIn C (points e.1) then some ((C.depth : ℤ) - e.2) else none :=
    List.map_congr_left fun e _ => if_congr Iff.rfl rfl rfl
  rw [← h]; rfl

section measurability
variable (hs : CallerFamilyMeasurable) (hh : U6_1h) (hL : ∀ n, Measurable (L n))
  (hd : IsGraphDepth d)
include hs hh hL

theorem measurable_eligible (V : Window) (r : ℕ) (i : CallerIx) :
    MeasurableSet {J | Eligible d L U p q V J r i} := by
  have hN : GoodNode (L i.1) fun J => (callerAt d L J r i).node :=
    goodNode_model hs hh hL r i.1 i.2.1 i.2.2
  have h1 := measurable_usedIn (C := fun J => callerAt d L J r i) hs (hL i.1) hN V
  have h2 := (hN.1 (measurable_closure_sub U)).compl
  have he : {J | Eligible d L U p q V J r i} = {J | RingSeparates J r p q} ∩
      ({J | CanonAt d L J r i.1 i.2.1 i.2.2} ∩ ({J | UsedIn (callerAt d L J r i) (points V)} ∩
        ((fun J => (callerAt d L J r i).node.domain) ⁻¹'
          {W | closure (points W) ⊆ points U})ᶜ)) := by
    ext J
    exact and_congr Iff.rfl (and_congr Iff.rfl and_assoc.symm)
  rw [he]
  exact (measurable_ringSeparates hh r p q).inter
    ((measurable_canonAt hs hh hL r i.1 i.2.1 i.2.2).inter (h1.inter h2))

include hd

theorem measurable_leastDepth (V : Window) (r : ℕ) (b : BallIx) :
    Measurable fun J => leastDepth d L U p q V J r b := by
  let _ : Countable Side := side_countable
  refine measurable_leastIndex fun k => ?_
  rw [ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  have hN : GoodNode (L i.1) fun J => (callerAt d L J r i).node :=
    goodNode_model hs hh hL r i.1 i.2.1 i.2.2
  exact (measurable_eligible hs hh hL V r i).inter
    ((measurable_usedIn (C := fun J => callerAt d L J r i) hs (hL i.1) hN (rball b)).inter
      (measurableSet_eq_fun (measurable_model_depth hd hh r i.1 i.2.1 i.2.2) measurable_const))

theorem measurable_observed (v : ObsIx) (r : ℕ) (i : CallerIx) :
    Measurable (observed d L U p q v r i) := by
  have hN : GoodNode (L i.1) fun J => (callerAt d L J r i).node :=
    goodNode_model hs hh hL r i.1 i.2.1 i.2.2
  refine Measurable.ite (measurable_eligible hs hh hL _ r i) ?_ measurable_const
  have hg : Measurable fun J => restrictCaller (callerAt d L J r i) (rwin v.win) [] :=
    measurable_geoPattern hs (hL i.1) hN measurable_const measurable_const _
  have hc : Measurable fun J => pcode (restrictCaller (callerAt d L J r i) (rwin v.win) []) :=
    measurable_pcode.comp hg
  have hdep : Measurable fun J => (callerAt d L J r i).depth :=
    measurable_model_depth hd hh r i.1 i.2.1 i.2.2
  have hlist : ∀ l : List BallIx, Measurable fun J => (l.map fun b => (rball b,
      2 * (((leastDepth d L U p q (rwin v.win) J r b) / 2 : ℕ) : ℤ))).map fun e =>
        if UsedIn (callerAt d L J r i) (points e.1) then
          some (((callerAt d L J r i).depth : ℤ) - e.2) else none := by
    intro l
    induction l with
    | nil => exact measurable_const
    | cons b l ih =>
      simp only [List.map_cons]
      have hu := measurable_usedIn (C := fun J => callerAt d L J r i) hs (hL i.1) hN (rball b)
      have hz : Measurable fun J => (if UsedIn (callerAt d L J r i) (points (rball b)) then
          some (((callerAt d L J r i).depth : ℤ) -
            2 * (((leastDepth d L U p q (rwin v.win) J r b) / 2 : ℕ) : ℤ)) else none) := by
        refine Measurable.ite hu ?_ measurable_const
        have hc' : Measurable fun x : ℕ × ℕ => some ((x.1 : ℤ) - 2 * ((x.2 / 2 : ℕ) : ℤ)) :=
          measurable_of_countable _
        exact hc'.comp (hdep.prodMk (measurable_leastDepth hs hh hL hd (rwin v.win) r b))
      exact IGBlueprint.Lib.N42_1Fin.measurable_cons hz ih
  have he : (fun J => restrictCaller (callerAt d L J r i) (rwin v.win)
      (obsOrigins d L U p q v J r)) = fun J => { restrictCaller (callerAt d L J r i) (rwin v.win) []
        with relativeDepth := (obsOrigins d L U p q v J r).map fun e =>
          if UsedIn (callerAt d L J r i) (points e.1) then
            some (((callerAt d L J r i).depth : ℤ) - e.2) else none } :=
    funext fun J => restrict_withDepth _ _ _
  rw [he]
  exact measurable_comap_iff.2 (hc.fst.prodMk (hc.snd.fst.prodMk (hc.snd.snd.fst.prodMk
    (hc.snd.snd.snd.fst.prodMk (hc.snd.snd.snd.snd.fst.prodMk
      (hc.snd.snd.snd.snd.snd.fst.prodMk (hlist v.charts)))))))

end measurability

theorem valid_obsOrigins {K : Set ℂ} {v : ObsIx} (hv : v.Valid K U) (J : ExtensionArray)
    (roots : ℕ → ℕ) :
    ValidDepthOrigins K U fun s => obsOrigins d L U p q v (J s) (roots s) := by
  refine ⟨v.charts.map rball, ?_, ?_, fun s => ⟨?_, ?_⟩⟩
  · rintro B hB
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hB
    exact hv.2.2.1 b hb
  · intro x hx
    obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.1 (hv.2.2.2 hx)
    exact mem_iUnion₂.2 ⟨rball b, List.mem_map_of_mem hb, hxb⟩
  · simp [obsOrigins, Function.comp_def]
  · intro e he
    obtain ⟨b, _, rfl⟩ := List.mem_map.1 he
    exact even_two_mul _

/-- Finitely many patterns for given roots give finitely many readings for one
rational window. -/
theorem finite_observed {K : Set ℂ} {J : ExtensionArray} {roots : ℕ → ℕ}
    (hK : IsCompact K) (hJ : ∀ s, LiftGood L (J s))
    (h : FiniteCallerPatterns d J roots K U) :
    ∃ v : ObsIx, v.Valid K U ∧
      (⋃ s, range fun i => observed d L U p q v (roots s) i (J s)).Finite := by
  obtain ⟨V, hKV, hVU, origins, ⟨charts, hchU, hKc, ho⟩, pats, hP⟩ := h
  obtain ⟨w, hKw, hw⟩ := exists_rational_cover hK (fun _ : Unit => points V)
    (fun _ => V.isOpen) (fun x hx => mem_iUnion.2 ⟨(), hKV hx⟩)
  obtain ⟨c, hKch, hc⟩ := exists_rational_cover hK
    (fun B : {B // B ∈ charts} => points B.1) (fun B => B.1.isOpen)
    (by simpa only [iUnion_subtype] using hKc)
  have hwV : closure (points (rwin w)) ⊆ points V := (closure_rwin w).trans
    (iUnion₂_subset fun b hb => (hw b hb).choose_spec)
  have hwV' : points (rwin w) ⊆ points V := subset_closure.trans hwV
  refine ⟨⟨w, c⟩, ⟨by rw [points_rwin]; exact hKw,
    hwV.trans (subset_closure.trans hVU), fun b hb => ?_, hKch⟩, ?_⟩
  · obtain ⟨B, hB⟩ := hc b hb
    exact (closure_rball b).trans (hB.trans (subset_closure.trans (hchU B.1 B.2)))
  -- the finitely many depth labels in the given patterns
  let D : Set ℤ := {z | ∃ P ∈ pats, some z ∈ P.relativeDepth}
  have hD : D.Finite := by
    refine ((pats.flatMap fun P => P.relativeDepth.filterMap id).finite_toSet).subset ?_
    rintro z ⟨P, hP, hz⟩
    exact List.mem_flatMap.2 ⟨P, hP, List.mem_filterMap.2 ⟨some z, hz, rfl⟩⟩
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ z ∈ D, |z| ≤ M := by
    obtain ⟨M, hM⟩ := (hD.image fun z => z.natAbs).bddAbove
    exact ⟨M, fun z hz => by
      have := hM (mem_image_of_mem _ hz)
      rw [Int.abs_eq_natAbs]; exact_mod_cast this⟩
  have hel {s i} (hi : Eligible d L U p q (rwin w) (J s) (roots s) i) :
      restrictCaller (callerAt d L (J s) (roots s) i) V (origins s) ∈ pats :=
    hP s _ ((canonical_iff d (hJ s) (roots s) _).2 ⟨_, _, _, hi.2.1, rfl⟩)
      ⟨hi.2.2.1.mono (inter_subset_inter_right _ hwV'),
        hi.2.2.2.1.mono (inter_subset_inter_right _ hwV'), hi.2.2.2.2⟩
  have hbd (s : ℕ) {b} (hb : b ∈ c) : ∃ e : ℤ, ∀ i,
      Eligible d L U p q (rwin w) (J s) (roots s) i →
      UsedIn (callerAt d L (J s) (roots s) i) (points (rball b)) →
      |((callerAt d L (J s) (roots s) i).depth : ℤ) - e| ≤ M := by
    obtain ⟨⟨B, hB⟩, hbB⟩ := hc b hb
    rw [← (ho s).1] at hB
    obtain ⟨⟨B', e⟩, he, rfl⟩ := List.mem_map.1 hB
    have hsub : points (rball b) ⊆ points B' :=
      subset_closure.trans ((closure_rball b).trans hbB)
    refine ⟨e, fun i hi hu => hM _ ⟨_, hel hi, List.mem_map.2 ⟨(B', e), he, ?_⟩⟩⟩
    exact if_pos ⟨hu.1.mono (inter_subset_inter_right _ hsub),
      hu.2.mono (inter_subset_inter_right _ hsub)⟩
  let S : Set (Option ℤ) := insert none (some '' Icc 0 (2 * (M : ℤ) + 1))
  have hS : S.Finite := ((finite_Icc _ _).image _).insert _
  refine (((pats.finite_toSet.image2 (fun P l => { shrink (rwin w) P with relativeDepth := l })
    (finite_lists hS c.length)).insert noPattern)).subset ?_
  rintro _ hx
  obtain ⟨s, i, rfl⟩ := mem_iUnion.1 hx
  by_cases hi : Eligible d L U p q (rwin w) (J s) (roots s) i
  swap
  · left; exact if_neg hi
  right
  refine ⟨_, hel hi, (obsOrigins d L U p q ⟨w, c⟩ (J s) (roots s)).map fun e =>
    if UsedIn (callerAt d L (J s) (roots s) i) (points e.1) then
      some (((callerAt d L (J s) (roots s) i).depth : ℤ) - e.2) else none, ⟨?_, ?_⟩, ?_⟩
  · simp [obsOrigins]
  · intro z hz
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hz
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
    dsimp only
    split_ifs with hu
    swap
    · exact mem_insert _ _
    refine mem_insert_of_mem _ (mem_image_of_mem _ ?_)
    obtain ⟨e, he⟩ := hbd s hb
    let Q : ℕ → Prop := fun k => ∃ i, Eligible d L U p q (rwin w) (J s) (roots s) i ∧
      UsedIn (callerAt d L (J s) (roots s) i) (points (rball b)) ∧
        (callerAt d L (J s) (roots s) i).depth = k
    have hQ : Q (callerAt d L (J s) (roots s) i).depth := ⟨i, hi, hu, rfl⟩
    have h1 : leastDepth d L U p q (rwin w) (J s) (roots s) b ≤
      (callerAt d L (J s) (roots s) i).depth := leastIndex_le hQ
    obtain ⟨j, hj, hju, hjd⟩ : Q (leastDepth d L U p q (rwin w) (J s) (roots s) b) :=
      leastIndex_spec ⟨_, hQ⟩
    have h2 := abs_le.1 (he i hi hu)
    have h3 := abs_le.1 (he j hj hju)
    rw [hjd] at h3
    constructor <;> push_cast <;> omega
  · dsimp only
    rw [observed, if_pos hi, restrict_withDepth _ (rwin w), shrink_restrict _ hwV']

theorem mem_of_observed {K : Set ℂ} {J : ExtensionArray} {roots : ℕ → ℕ}
    (hJ : ∀ s, LiftGood L (J s)) (hr : ∀ s, RingSeparates (J s) (roots s) p q)
    {v : ObsIx} (hv : v.Valid K U) {l : List CellPattern}
    (h : ∀ s r i, observed d L U p q v r i (J s) ∈ l) :
    ∃ origins : ℕ → DepthOrigins, ValidDepthOrigins K U origins ∧
      ∀ s C, CanonicalCaller d (J s) (roots s) C →
        CrossingCaller C (points (rwin v.win)) (points U) →
        restrictCaller C (rwin v.win) (origins s) ∈ l := by
  refine ⟨_, valid_obsOrigins (d := d) (L := L) (p := p) (q := q) hv J roots, fun s C hC hX => ?_⟩
  obtain ⟨n, t, a, hcan, rfl⟩ := (canonical_iff d (hJ s) (roots s) C).1 hC
  have h1 := h s (roots s) (n, t, a)
  rwa [observed, if_pos ⟨hr s, hcan, hX⟩] at h1

end
end CriticalFK.P223
