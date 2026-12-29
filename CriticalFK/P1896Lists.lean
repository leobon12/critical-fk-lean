import CriticalFK.P1896Leaves
import CriticalFK.P227Patterns
import CriticalFK.P200Field

/-! P1896: finite lists of patterns for ONE field, as functions of its restriction to the window: `P1896.patterns` is applied to independent copies, and the list is
chosen measurably (`P223.select_index_and_list`). So all copies with the same restriction have the same list, whatever their joint law is. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint hiding Wall
open scoped ENNReal Classical
namespace CriticalFK.P1896
open S11 S10 P223

/-- Pairs of open rational balls at distance at least 1/(k+1). -/
def Far (k : ℕ) (b : BallIx × BallIx) : Prop :=
  ∀ x ∈ points (rball b.1), ∀ y ∈ points (rball b.2), 1 / ((k : ℝ) + 1) ≤ dist x y

/-- The loop leaves U or has diameter more than 1/(k+1), read on rational balls. -/
def Wide (U : Window) (k : ℕ) (g : ST3.Loop) : Prop :=
  ¬ g.trace ⊆ onSphere U ∨ ∃ b, Far k b ∧ (g.trace ∩ onSphere (rball b.1)).Nonempty ∧ (g.trace ∩ onSphere (rball b.2)).Nonempty

theorem exists_wide_all {g : ST3.Loop} (h : ∃ x y : ℂ, x ≠ y ∧ pt x ∈ g.trace ∧ pt y ∈ g.trace) : ∃ k₀, ∀ k, k₀ ≤ k → ∀ U : Window, Wide U k g := by
  obtain ⟨x, y, hxy, hx, hy⟩ := h
  have hd : 0 < dist x y := dist_pos.2 hxy
  obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (show (0 : ℝ) < dist x y / 3 by positivity)
  have hb (z : ℂ) : ∃ b : BallIx, z ∈ points (rball b) ∧ bset b ⊆ ball z (dist x y / 3) := by
    obtain ⟨l, h1, h2⟩ := exists_rational_cover (K := {z}) isCompact_singleton (fun _ : Unit => ball z (dist x y / 3)) (fun _ => isOpen_ball)
      (by simpa using hd)
    obtain ⟨b, hb, hz⟩ := mem_iUnion₂.1 (h1 rfl)
    exact ⟨b, hz, (h2 b hb).choose_spec⟩
  obtain ⟨b₁, h1, h1'⟩ := hb x
  obtain ⟨b₂, h2, h2'⟩ := hb y
  refine ⟨k₀, fun k hk U => Or.inr ⟨(b₁, b₂), fun u hu v hv => ?_, ⟨pt x, hx, mem_image_of_mem _ h1⟩, ⟨pt y, hy, mem_image_of_mem _ h2⟩⟩⟩
  have hu' : dist u x < dist x y / 3 := h1' (closure_rball b₁ (subset_closure hu))
  have hv' : dist v y < dist x y / 3 := h2' (closure_rball b₂ (subset_closure hv))
  have h3 : dist x y ≤ dist u x + dist u v + dist v y := by
    have := dist_triangle4 x u v y
    rwa [dist_comm x u] at this
  have h4 : 1 / ((k : ℝ) + 1) ≤ 1 / ((k₀ : ℝ) + 1) := by gcongr
  linarith

theorem Wide.leaves {U : Window} {k : ℕ} {g : ST3.Loop} (h : Wide U k g) {z : ℂ} {r : ℝ} (hr : 2 * r ≤ 1 / ((k : ℝ) + 1)) {V : Window}
    (hV : V ≤ U) (hz : points V ⊆ ball z r) : ¬ g.trace ⊆ onSphere V := by
  intro hg
  rcases h with h | ⟨b, hb, ⟨x, hx, x', hx', rfl⟩, ⟨y, hy, y', hy', rfl⟩⟩
  · exact h (hg.trans (image_mono hV))
  · obtain ⟨x₁, h1, e1⟩ := hg hx
    obtain ⟨y₁, h2, e2⟩ := hg hy
    rw [P220.pt_inj e1] at h1
    rw [P220.pt_inj e2] at h2
    have h3 := hb x' hx' y' hy'
    have h4 := mem_ball.1 (hz h1)
    have h5 := mem_ball.1 (hz h2)
    have h6 := dist_triangle_right x' y' z
    linarith

/-- A central wall which is wide. -/
def RootOK (U : Window) (k : ℕ) (J : AuxiliaryField) (r : ℕ) : Prop :=
  comparisonWalls J r ≠ none ∧ WallParity false (cwall J r) ∧ Wide U k (cwall J r).loop

theorem measurable_parity (hh : U6_1h) (n : ℕ) : MeasurableSet {J | WallParity false (cwall J n)} := by
  have h : MeasurableSet {k : ℤ | k % 2 = if false then 0 else 1} := MeasurableSet.of_discrete
  exact (measurable_level.comp (measurable_cwall hh n)) h

theorem measurable_rootOK (hh : U6_1h) (U : Window) (k r : ℕ) : MeasurableSet {J | RootOK U k J r} := by
  have ml : Measurable fun J => (cwall J r).loop := measurable_wall_loop.comp (measurable_cwall hh r)
  have h0 : MeasurableSet {J | comparisonWalls J r ≠ none} :=
    (Lib.N34_2.measurableSet_option_ne_none Wall).preimage ((measurable_pi_apply r).comp (measurable_comparisonWalls hh))
  have hit (b : BallIx) : MeasurableSet {J | ((cwall J r).loop.trace ∩ onSphere (rball b)).Nonempty} :=
    ml (measurable_loop_hit (P209.isOpen_onSphere (rball b)))
  have hw : MeasurableSet {J | Wide U k (cwall J r).loop} := by
    have e : {J | Wide U k (cwall J r).loop} = {J | (cwall J r).loop.trace ⊆ onSphere U}ᶜ ∪
        ⋃ b, {J | Far k b} ∩ ({J | ((cwall J r).loop.trace ∩ onSphere (rball b.1)).Nonempty} ∩
          {J | ((cwall J r).loop.trace ∩ onSphere (rball b.2)).Nonempty}) := by
      ext J; simp [Wide]
    rw [e]
    have h2 : MeasurableSet {g : ST3.Loop | g.trace ⊆ onSphere U} := P38.measurableSet_trace_subset_open (OnePoint.isOpenEmbedding_coe.isOpenMap _ U.isOpen)
    exact (ml h2).compl.union (.iUnion fun b => (MeasurableSet.const (Far k b)).inter ((hit b.1).inter (hit b.2)))
  exact h0.inter ((measurable_parity hh r).inter hw)

theorem RootOK.occ {U : Window} {k r : ℕ} {J : AuxiliaryField} (h : RootOK U k J r) :
    comparisonWalls J r = some (cwall J r) := by
  obtain ⟨W, hW⟩ := Option.ne_none_iff_exists'.1 h.1
  simp [cwall, selectedWall, hW]

/-- A rational window between K and U. -/
abbrev Mid (K : Set ℂ) (U : Window) := {l : List BallIx // K ⊆ points (rwin l) ∧ closure (points (rwin l)) ⊆ points U}

section
variable (d : DepthReader) (L : LiftFamily) (U : Window) (k : ℕ)

def Elig (V : Window) (J : AuxiliaryField) (r : ℕ) (i : CallerIx) : Prop :=
  RootOK U k J r ∧ CanonAt d L J r i.1 i.2.1 i.2.2 ∧ CrossingCaller (callerAt d L J r i) (points V) (points U)

def reading (V : Window) (r : ℕ) (i : CallerIx) (J : AuxiliaryField) : CellPattern :=
  if Elig d L U k V J r i then restrictCaller (callerAt d L J r i) V [] else noPattern

variable {d L U k}

theorem measurable_reading (hs : CallerFamilyMeasurable) (hh : U6_1h) (hL : ∀ n, Measurable (L n)) (V : Window) (r : ℕ) (i : CallerIx) :
    Measurable (reading d L U k V r i) := by
  have hN : GoodNode (L i.1) fun J => (callerAt d L J r i).node := goodNode_model hs hh hL r i.1 i.2.1 i.2.2
  have h1 := measurable_usedIn (C := fun J => callerAt d L J r i) hs (hL i.1) hN V
  have h2 := (hN.1 (measurable_closure_sub U)).compl
  refine Measurable.ite ?_ (measurable_geoPattern hs (hL i.1) hN measurable_const measurable_const _) measurable_const
  have he : {J | Elig d L U k V J r i} = {J | RootOK U k J r} ∩
      ({J | CanonAt d L J r i.1 i.2.1 i.2.2} ∩ ({J | UsedIn (callerAt d L J r i) (points V)} ∩
        ((fun J => (callerAt d L J r i).node.domain) ⁻¹' {W | closure (points W) ⊆ points U})ᶜ)) := by
    ext J
    exact and_congr Iff.rfl (and_congr Iff.rfl and_assoc.symm)
  rw [he]
  exact (measurable_rootOK hh U k r).inter ((measurable_canonAt hs hh hL r i.1 i.2.1 i.2.2).inter (h1.inter h2))

/-- What `patterns` gives for the readings. -/
theorem finite_reading {K : Set ℂ} {J : ExtensionArray} {roots : ℕ → ℕ} (hK : IsCompact K) (hJ : ∀ s, LiftGood L (J s))
    (h : FiniteCallerPatterns d J roots K U) :
    ∃ v : Mid K U, (⋃ s, range fun i => reading d L U k (rwin v.1) (roots s) i (J s)).Finite := by
  obtain ⟨V, hKV, hVU, origins, -, pats, hP⟩ := h
  obtain ⟨w, hKw, hw⟩ := exists_rational_cover hK (fun _ : Unit => points V) (fun _ => V.isOpen) (fun x hx => mem_iUnion.2 ⟨(), hKV hx⟩)
  have hwV : closure (points (rwin w)) ⊆ points V := (closure_rwin w).trans (iUnion₂_subset fun b hb => (hw b hb).choose_spec)
  have hwV' : points (rwin w) ⊆ points V := subset_closure.trans hwV
  refine ⟨⟨w, by rw [points_rwin]; exact hKw, hwV.trans (subset_closure.trans hVU)⟩,
    ((pats.finite_toSet.image (shrink (rwin w))).insert noPattern).subset ?_⟩
  rintro _ hx
  obtain ⟨s, i, rfl⟩ := mem_iUnion.1 hx
  by_cases hi : Elig d L U k (rwin w) (J s) (roots s) i
  · right
    refine ⟨_, hP s _ ((canonical_iff d (hJ s) (roots s) _).2 ⟨_, _, _, hi.2.1, rfl⟩)
      ⟨hi.2.2.1.mono (inter_subset_inter_right _ hwV'), hi.2.2.2.1.mono (inter_subset_inter_right _ hwV'), hi.2.2.2.2⟩, ?_⟩
    dsimp only
    rw [shrink_restrict _ hwV', reading, ite_eq_left hi]; rfl
  · left; exact ite_eq_right hi

end

/-- **The lists for one field.** -/
theorem lists (h0 : S02.CLE4SphereLaw) (h1 : S10.P6_1) (hm : S10.L6_8) (hf : S10.U6_1f_measurability) {d : DepthReader} (hd : IsGraphDepth d)
    {K : Set ℂ} (hK : IsCompact K) {U : Window} (hKU : K ⊆ points U) (k : ℕ) :
    ∃ (v : LocalAuxiliaryField U → Mid K U) (l : LocalAuxiliaryField U → List CellPattern), ∀ᵐ J ∂auxiliaryLaw, ∀ r C,
      RootOK U k J r → CanonicalCaller d J r C → CrossingCaller C (points (rwin (v (localField U J)).1)) (points U) →
        restrictCaller C (rwin (v (localField U J)).1) [] ∈ l (localField U J) := by
  have hh : S10.U6_1h := h1.2.1
  have hs : CallerFamilyMeasurable := P201.U6_1a_new.1.2
  obtain ⟨L, hL, hLgood⟩ := exists_liftFamily h1.1 hh hf
  let _ : StandardBorelSpace AuxiliaryField := P206.auxiliary_standardBorel
  let _ : Nonempty AuxiliaryField := ⟨addPhase 0 0⟩
  let _ : StandardBorelSpace CellPattern := pattern_standardBorel
  let _ : Inhabited CellPattern := ⟨noPattern⟩
  let _ : Nonempty (Mid K U) :=
    let ⟨v, hv⟩ := exists_valid hK hKU; ⟨⟨v.win, hv.1, hv.2.1⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (Mid K U)
  let _ : Countable Side := side_countable
  obtain ⟨ei, hei⟩ := exists_surjective_nat CallerIx
  have hk : IsExteriorKernel U (exteriorKernel U) := Classical.epsilon_spec (P200.Aux.exists_exteriorKernel U)
  let _ : IsMarkovKernel (exteriorKernel U) := hk.1
  let _ : IsProbabilityMeasure (auxiliaryLaw.map (localField U)) :=
    (Measure.isProbabilityMeasure_map_iff (P200.Aux.measurable_part U).aemeasurable).2 inferInstance
  let G : Set AuxiliaryField := {J | ∃ r, RootOK U k J r}
  have hG : MeasurableSet G := by
    have : G = ⋃ r, {J | RootOK U k J r} := by ext J; simp [G]
    rw [this]; exact MeasurableSet.iUnion fun r => measurable_rootOK hh U k r
  let f : ℕ → ℕ → ℕ → AuxiliaryField → CellPattern := fun v r i => reading d L U k (rwin (e v).1) r (ei i)
  have hfm (v r i) : Measurable (f v r i) := measurable_reading hs hh hL _ _ _
  obtain ⟨κ₀, hκ₀, hac⟩ := exists_coinKernel (exteriorKernel U) hG
  have hm₀ : ConditionalMarginals U κ₀ := fun s => Eventually.of_forall fun x => hκ₀ x s
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open U.isOpen hKU
  have hroots {J : ExtensionArray} {roots : ℕ → ℕ} (hr : ∀ s, RootOK U k (J s) (roots s)) :
      ∀ z ∈ K, ∃ U' : Window, U' ≤ U ∧ z ∈ points U' ∧ ∀ t, RingLeaves (J t) (roots t) U' := by
    intro z hz
    let ρ : ℝ := min δ (1 / ((k : ℝ) + 1) / 2)
    have hρ : 0 < ρ := lt_min hδ (by positivity)
    have hle : (⟨ball z ρ, isOpen_ball⟩ : Window) ≤ U := fun x hx =>
      hδU (ball_subset_thickening hz δ (ball_subset_ball (min_le_left _ _) hx))
    refine ⟨⟨ball z ρ, isOpen_ball⟩, hle, mem_ball_self hρ, fun t => ⟨_, (hr t).occ, (hr t).2.1, ?_⟩⟩
    exact (hr t).2.2.leaves (z := z) (r := ρ) (by have := min_le_right δ (1 / ((k : ℝ) + 1) / 2); simp only [ρ]; linarith) hle subset_rfl
  obtain ⟨v, hv, l, hl, hvl⟩ := select_index_and_list hfm (auxiliaryLaw.map (localField U))
    (condKernel (exteriorKernel U) hG) {x | exteriorKernel U x G ≠ 0} (fun r J => RootOK U k J r) noPattern
    (fun v r i J hr => ite_eq_right fun h => hr h.1)
    (Eventually.of_forall fun x (hx : exteriorKernel U x G ≠ 0) => by
      rw [condKernel_apply, ite_eq_right hx]
      exact Measure.ae_smul_measure (ae_restrict_mem hG) _)
    (by
      filter_upwards [patterns h0 h1 hm hd hK U κ₀ hm₀, P220.ae_conditional_copies U κ₀ hm₀ _ hLgood] with x hx1 hx2 hx
      refine (hac x hx).ae_le ?_
      filter_upwards [hx1, hx2] with J hJ1 hJ2 roots hr
      obtain ⟨w, hfin⟩ := finite_reading (d := d) (L := L) (k := k) hK hJ2
        (hJ1 roots (hroots hr) fun t => ⟨_, (hr t).occ, (hr t).2.1⟩)
      obtain ⟨n, hn⟩ := he w
      refine ⟨n, hfin.subset (iUnion_mono fun s => ?_)⟩
      rintro _ ⟨i, rfl⟩
      exact ⟨ei i, by simp only [f, hn]⟩)
  have hmem : MeasurableSet {p : LocalAuxiliaryField U × AuxiliaryField | p.2 ∈ G → ∀ r i, f (v p.1) r i p.2 ∈ l p.1} := by
    have e : {p : LocalAuxiliaryField U × AuxiliaryField | p.2 ∈ G → ∀ r i, f (v p.1) r i p.2 ∈ l p.1} =
        (Prod.snd ⁻¹' G)ᶜ ∪ ⋂ r, ⋂ i, ⋃ j, {p | j < (l p.1).length} ∩ {p | (l p.1).getD j noPattern = f (v p.1) r i p.2} := by
      ext p
      simp only [mem_ofPred_eq, imp_iff_not_or, mem_union, mem_compl_iff, mem_preimage, mem_iInter, mem_iUnion, mem_inter_iff]
      refine or_congr Iff.rfl (forall_congr' fun r => forall_congr' fun i => ?_)
      rw [List.mem_iff_getElem]
      refine exists_congr fun j => ⟨fun ⟨h, he⟩ => ⟨h, ?_⟩, fun ⟨h, he⟩ => ⟨h, ?_⟩⟩
      · rw [← he]; simp [List.getD, h]
      · rw [← he]; simp [List.getD, h]
    rw [e]
    have ml : Measurable fun p : LocalAuxiliaryField U × AuxiliaryField => l p.1 := hl.comp measurable_fst
    refine (measurable_snd hG).compl.union (.iInter fun r => .iInter fun i => .iUnion fun j =>
      (measurableSet_lt measurable_const (Lib.N42_1Fin.measurable_length.comp ml)).inter (measurableSet_eq_fun (Lib.N42_1Fin.measurable_getD ml j) ?_))
    exact Lib.N42_1Fin.measurable_cases (F := fun n (p : LocalAuxiliaryField U × AuxiliaryField) => f n r i p.2) (hv.comp measurable_fst)
      fun n => (hfm n r i).comp measurable_snd
  have h2 : ∀ᵐ p ∂(auxiliaryLaw.map (localField U)) ⊗ₘ exteriorKernel U, p.2 ∈ G → ∀ r i, f (v p.1) r i p.2 ∈ l p.1 := by
    refine (Measure.ae_compProd_iff hmem).2 ?_
    filter_upwards [hvl] with x hx
    rw [← ae_restrict_iff' hG, ← smul_condKernel _ hG]
    by_cases h0 : exteriorKernel U x G = 0
    · rw [h0, zero_smul]; exact ae_zero.symm ▸ mem_bot
    · exact Measure.ae_smul_measure (hx h0) _
  rw [← hk.2] at h2
  refine ⟨fun x => e (v x), l, ?_⟩
  filter_upwards [ae_of_ae_map ((P200.Aux.measurable_part U).prodMk measurable_id).aemeasurable h2, hLgood] with J hJ hLJ r C hr hC hX
  obtain ⟨n, s, a, hcan, rfl⟩ := (canonical_iff d hLJ r C).1 hC
  obtain ⟨i, hi⟩ := hei (n, s, a)
  have h := hJ ⟨r, hr⟩ r i
  simp only [f, hi] at h
  rwa [reading, ite_eq_left ⟨hr, hcan, hX⟩] at h

end CriticalFK.P1896
#print axioms CriticalFK.P1896.lists
