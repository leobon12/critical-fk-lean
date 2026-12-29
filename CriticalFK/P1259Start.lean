import CriticalFK.P1259Central
import CriticalFK.P1259Count
import CriticalFK.P191CutLaw
import CriticalFK.P348Seeds
import CriticalFK.P659Seeds
import CriticalFK.P954First

/-! P1259: for one map, the root disks at the random central start are dominated by the sum over all
loops of the averaged cut laws. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace CriticalFK.P1259
open I01 S03

/-- The tape of the blue (`true`) or red root. -/
def tape (j : Bool) (u : Seeds) (i : ℕ) : Bool :=
  decide (augmentationSeed u [0, if j then 0 else 1] i < 1/2)

def startKey (j : Bool) : ℕ → SeedKey
  | 0 => (3,[],1)
  | i+1 => (5,[0, if j then 0 else 1],i)

theorem startKey_injective (j : Bool) : Function.Injective (startKey j) := by
  intro a b h
  cases a <;> cases b <;> simp_all [startKey]

theorem coin_direction : (Measure.infinitePi fun _ : ℕ => seedLaw).map
    (fun v i => P659.coin (v i)) = directionLaw := by
  have := P659.seed_probability
  have h : seedLaw.map P659.coin = P504.coinLaw := by
    rw [P659.coin_law]; rfl
  have h2 := Measure.infinitePi_map_pi (μ := fun _ : ℕ => seedLaw) (f := fun _ => P659.coin)
    (fun _ => P659.coin_measurable)
  rw [h2]
  simp only [h]
  rfl

/-- The start seed and one tape are independent. -/
theorem seed_tape (j : Bool) :
    seedsLaw.map (fun u => (u (3,[],1), tape j u)) = seedLaw.prod directionLaw := by
  have := P659.seed_probability
  have h1 := P659.seeds_reindex (startKey_injective j)
  have h2 := P348.infinitePi_head_tail seedLaw
  have m1 : Measurable (fun u : Seeds => u ∘ startKey j) :=
    measurable_pi_iff.2 fun i => measurable_pi_apply _
  have m2 : Measurable fun ω : ℕ → ℝ => (ω 0, fun n => ω (n + 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_iff.2 fun n => measurable_pi_apply _)
  have m3 : Measurable (fun (v : ℕ → ℝ) i => P659.coin (v i)) :=
    measurable_pi_iff.2 fun i => P659.coin_measurable.comp (measurable_pi_apply i)
  rw [← h1, Measure.map_map m2 m1, h1] at h2
  have h3 := congrArg (Measure.map (Prod.map id fun (v : ℕ → ℝ) i => P659.coin (v i))) h2
  rw [Measure.map_map (measurable_id.prodMap m3) (m2.comp m1),
    ← Measure.map_prod_map _ _ measurable_id m3, Measure.map_id, coin_direction] at h3
  exact h3

/-- The filling on one side of a marked loop. -/
def side {n : ℕ+} (j : Bool) (m : MarkedLoop n) : S08.Filling :=
  match embeddedCut m with
  | none => ⟨0, pointDisk⟩
  | some q => if j then q.1.filling else q.2.filling

theorem side_cut {n : ℕ+} (m : MarkedLoop n) (hb : m.start.2 = false) :
    ∃ q, selectedCut m (bluePerimeter (ST1.representative m.map) m.loop)
        (redPerimeter (ST1.representative m.map) m.loop) = some q ∧
      side true m = ⟨_, q.2.1⟩ ∧ side false m = ⟨_, q.2.2⟩ := by
  obtain ⟨pair, hp⟩ := P505.embeddedCut_exists P505.ring_law m hb
  have hp0 := hp
  unfold embeddedCut at hp
  dsimp only at hp
  cases he : selectedCut m (bluePerimeter (ST1.representative m.map) m.loop)
      (redPerimeter (ST1.representative m.map) m.loop) with
  | none => rw [he] at hp; simp only [Bind.bind, Option.bind] at hp; contradiction
  | some q =>
    rw [he] at hp
    simp only [Bind.bind, Option.bind] at hp
    split at hp
    · cases Option.some.inj hp
      refine ⟨q, rfl, ?_, ?_⟩ <;> simp [side, hp0]
    · contradiction

/-- Probability over the tape that the disk has more than `M` codes with property `Q`. -/
def bad (Q : ℕ → Prop) (M : ℕ) (D : S08.Filling) : ℝ≥0∞ :=
  directionLaw {τ | M < codeCount Q (diskCode D.2 τ)}

def pick (j : Bool) (c : P191.CutCode) : S08.Filling :=
  if j then ⟨c.1.1, c.2.2.1⟩ else ⟨c.1.2, c.2.2.2⟩

/-- Read a cut in a window of perimeters. -/
def badCut (Q : ℕ → Prop) (M : ℕ) (a b : ℝ) (n : ℕ) (j : Bool) (c : P191.CutCode) : ℝ≥0∞ :=
  if S19.PerimeterWindow a b n c.1.1 ∧ S19.PerimeterWindow a b n c.1.2 then
    bad Q M (pick j c) else 0

/-- The marked loop of a class at a flag. -/
def loopOf {n : ℕ} (c : ST1.F (ST4.size n)) (t : ST1.Flag (ST4.size n)) :
    MarkedLoop (ST4.size n) :=
  ⟨c, (ST1.interfaceGraph (ST1.representative c).1.val
    (ST1.representative c).2).connectedComponentMk t, t, rfl⟩

theorem B_nonneg (n : ℕ) : 0 ≤ S03.B n := by unfold S03.B; positivity

theorem window_mono {m m' : ℕ} (h : m ≤ m') {n p : ℕ}
    (hp : S19.PerimeterWindow (1 / (m+1 : ℝ)) (m+1) n p) :
    S19.PerimeterWindow (1 / (m'+1 : ℝ)) (m'+1) n p := by
  have hB : 0 ≤ S03.B n := B_nonneg n
  have h' : (m : ℝ) ≤ m' := by exact_mod_cast h
  refine ⟨hp.1, le_trans ?_ hp.2.1, hp.2.2.trans ?_⟩ <;> gcongr

/-- One loop: the sum over its starts is the averaged cut law. -/
theorem loop_average (Q : ℕ → Prop) (M : ℕ) (a b : ℝ) {n : ℕ} (N : ℕ) (j : Bool)
    (c : ST1.F (ST4.size n))
    (L : ST1.Interface (ST1.representative c).1.val (ST1.representative c).2)
    (h1 : S19.PerimeterWindow a b N (bluePerimeter (ST1.representative c) L))
    (h2 : S19.PerimeterWindow a b N (redPerimeter (ST1.representative c) L)) :
    ∑ t ∈ P85.starts (ST1.representative c) L,
      ((P85.starts (ST1.representative c) L).card : ℝ≥0∞)⁻¹ * bad Q M (side j (loopOf c t)) =
    ∫⁻ x, badCut Q M a b N j x ∂P191.cutLaw c L := by
  have hpos : 0 < bluePerimeter (ST1.representative c) L + redPerimeter (ST1.representative c) L :=
    Nat.add_pos_left h1.1 _
  have hw : ENNReal.ofReal (1 / (bluePerimeter (ST1.representative c) L +
      redPerimeter (ST1.representative c) L : ℕ)) =
      ((P85.starts (ST1.representative c) L).card : ℝ≥0∞)⁻¹ := by
    rw [P85.starts_card, one_div, ENNReal.ofReal_inv_of_pos (by exact_mod_cast hpos),
      ENNReal.ofReal_natCast]
  rw [P191.cutLaw, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul, hw,
    ← Finset.mul_sum]
  congr 1
  rw [P85.starts, Finset.sum_filter]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold P191.cutDirac
  by_cases H : (ST1.interfaceGraph (ST1.representative c).1.val
      (ST1.representative c).2).connectedComponentMk t = L ∧ t.2 = false
  · rw [ite_eq_left H, dite_eq_left H]
    obtain ⟨rfl, hb⟩ := H
    obtain ⟨q, hq, e1, e2⟩ := side_cut (loopOf c t) hb
    have e3 : ∫⁻ x, badCut Q M a b N j x ∂P191.cutPoint _ _ (selectedCut (loopOf c t)
        (bluePerimeter (ST1.representative (loopOf c t).map) (loopOf c t).loop)
        (redPerimeter (ST1.representative (loopOf c t).map) (loopOf c t).loop)) =
        bad Q M (side j (loopOf c t)) := by
      rw [hq]
      change ∫⁻ x, _ ∂Measure.dirac _ = _
      rw [lintegral_dirac, badCut, ite_eq_left ⟨h1, h2⟩]
      cases j
      · rw [e2]; rfl
      · rw [e1]; rfl
    exact e3.symm
  · rw [ite_eq_right H, dite_eq_right H]; simp

/-- The start as a function of the class and the seeds; the marks are not read. -/
def startOf {n : ℕ} (c : ST1.F (ST4.size n)) (u : Seeds) : ST1.Flag (ST4.size n) :=
  if h : ∃ m, centralFlags c m ≠ [] then
    (centralFlags c (Nat.find h)).getD ⌊u (3,[],1) * (centralFlags c (Nat.find h)).length⌋₊
      (ST1.root _,false)
  else (ST1.root _,false)

theorem centralStart_eq {n : ℕ} (x : FiniteSample n) : centralStart x = startOf x.1.1 x.2 := rfl

theorem sum_getD {A : Type*} (r : A) (g : A → ℝ≥0∞) (l : List A) :
    ∑ i ∈ Finset.range l.length, g (l.getD i r) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, ← ih, add_comm]
    simp

theorem bad_measurable (Q : ℕ → Prop) (M : ℕ) (D : S08.Filling) :
    MeasurableSet {τ : ℕ → Bool | M < codeCount Q (diskCode D.2 τ)} := by
  have h : Measurable fun τ : ℕ → Bool => diskCode D.2 τ :=
    (P504.code_measurable P503.DiskEncoding_of D.1).comp measurable_prodMk_left
  exact h (MeasurableSet.of_discrete (s := {d | M < codeCount Q d}))

/-- The uniform start in the first nonempty window costs at most the averages of all loops. -/
theorem start_bound (Q : ℕ → Prop) (M : ℕ) {n : ℕ} (j : Bool) (c : ST1.F (ST4.size n)) (m : ℕ)
    (hm : centralFlags c m ≠ []) :
    seedsLaw {u | M < codeCount Q (diskCode (side j (loopOf c (startOf c u))).2 (tape j u))} ≤
      ∑ L, ∫⁻ x, badCut Q M (1 / (m+1 : ℝ)) (m+1) (n+1) j x ∂P191.cutLaw c L := by
  have h : ∃ m, centralFlags c m ≠ [] := ⟨m, hm⟩
  set m₀ := Nat.find h with hm₀
  have hle : m₀ ≤ m := Nat.find_min' h hm
  set F : Finset (ST1.Flag (ST4.size n)) := Finset.univ.filter (CentralFlag c m₀) with hF
  set l := centralFlags c m₀ with hl
  have hlen : l.length = F.card := Finset.length_toList F
  have hpos : 0 < l.length := List.length_pos_iff.2 (Nat.find_spec h)
  have hst : ∀ u, startOf c u = l.getD ⌊u (3,[],1) * l.length⌋₊ (ST1.root _,false) := fun u => by
    unfold startOf; rw [dite_eq_left h]
  let A : ST1.Flag (ST4.size n) → Set (ℕ → Bool) := fun t =>
    {τ | M < codeCount Q (diskCode (side j (loopOf c t)).2 τ)}
  have mφ : Measurable (fun u : Seeds => (u (3,[],1), tape j u)) :=
    (measurable_pi_apply _).prodMk (measurable_pi_iff.2 fun i =>
      P659.coin_measurable.comp (measurable_pi_apply (5,[0, if j then 0 else 1],i)))
  have hsub : {u | M < codeCount Q (diskCode (side j (loopOf c (startOf c u))).2 (tape j u))} ⊆
      (fun u : Seeds => (u (3,[],1), tape j u)) ⁻¹' ((Ico (0:ℝ) 1)ᶜ ×ˢ univ ∪
        ⋃ i ∈ Finset.range l.length, {r : ℝ | P798.slot l.length r = i} ×ˢ
          A (l.getD i (ST1.root _,false))) := by
    intro u hu
    by_cases h1 : u (3,[],1) ∈ Ico (0:ℝ) 1
    · right
      have hr : (0:ℝ) < l.length := by exact_mod_cast hpos
      have h2 : ⌊u (3,[],1) * l.length⌋₊ < l.length := by
        rw [Nat.floor_lt (mul_nonneg h1.1 hr.le)]
        nlinarith [h1.2]
      simp only [mem_iUnion]
      refine ⟨⌊u (3,[],1) * l.length⌋₊, Finset.mem_range.2 h2, ?_, ?_⟩
      · exact Nat.mod_eq_of_lt h2
      · change M < codeCount Q _
        rw [← hst]; exact hu
    · left; exact ⟨h1, trivial⟩
  have := P659.seed_probability
  have h0 : seedLaw (Ico (0:ℝ) 1)ᶜ = 0 := by
    rw [seedLaw, Measure.restrict_apply measurableSet_Ico.compl]; simp
  have e1 : seedsLaw {u | M < codeCount Q (diskCode (side j (loopOf c (startOf c u))).2 (tape j u))} ≤
      ∑ t ∈ F, (F.card : ℝ≥0∞)⁻¹ * bad Q M (side j (loopOf c t)) := by
    refine (measure_mono hsub).trans ((Measure.le_map_apply mφ.aemeasurable _).trans ?_)
    rw [seed_tape]
    refine (measure_union_le _ _).trans ?_
    rw [Measure.prod_prod, h0, zero_mul, zero_add]
    refine (measure_biUnion_finset_le _ _).trans ?_
    calc _ ≤ ∑ i ∈ Finset.range l.length, (F.card : ℝ≥0∞)⁻¹ *
          bad Q M (side j (loopOf c (l.getD i (ST1.root _,false)))) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [Measure.prod_prod, P954.slot_law (Finset.mem_range.1 hi), ← hlen, one_div,
            ENNReal.ofReal_inv_of_pos (by exact_mod_cast hpos), ENNReal.ofReal_natCast]
          rfl
      _ = (l.map fun t => (F.card : ℝ≥0∞)⁻¹ * bad Q M (side j (loopOf c t))).sum :=
          sum_getD _ (fun t => (F.card : ℝ≥0∞)⁻¹ * bad Q M (side j (loopOf c t))) l
      _ = _ := Finset.sum_map_toList F _
      _ ≤ _ := le_rfl
  refine e1.trans ?_
  rw [← Finset.sum_fiberwise_of_maps_to (s := F) (t := Finset.univ)
    (g := fun t => (ST1.interfaceGraph (ST1.representative c).1.val
      (ST1.representative c).2).connectedComponentMk t) fun _ _ => Finset.mem_univ _]
  refine Finset.sum_le_sum fun L _ => ?_
  rcases Finset.eq_empty_or_nonempty (F.filter fun t => (ST1.interfaceGraph
    (ST1.representative c).1.val (ST1.representative c).2).connectedComponentMk t = L) with he | ⟨t₀, ht₀⟩
  · rw [he]; simp
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ht₀
    obtain ⟨-, h3, h4⟩ := (Finset.mem_filter.1 h1).2
    rw [h2] at h3 h4
    have es : (F.filter fun t => (ST1.interfaceGraph (ST1.representative c).1.val
        (ST1.representative c).2).connectedComponentMk t = L) = P85.starts (ST1.representative c) L := by
      ext t
      simp only [hF, P85.starts, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h5, h6⟩; exact ⟨h6, h5.1⟩
      · rintro ⟨h5, h6⟩
        subst h5
        exact ⟨⟨h6, h3, h4⟩, rfl⟩
    rw [es, ← loop_average Q M _ _ (n+1) j c L (window_mono hle h3) (window_mono hle h4)]
    refine Finset.sum_le_sum fun t _ => ?_
    gcongr
    rw [← es]; exact Finset.filter_subset _ _

end CriticalFK.P1259
