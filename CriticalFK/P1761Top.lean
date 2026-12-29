import CriticalFK.P1761Explored
import CriticalFK.P1761Reduce

/-! P1761: the outermost disk around z in U with the smallest number (`topAt`), and the law of its inside given its outside. The event
that a is this disk is seen outside of a, so the kernel of `Explored` serves all addresses at once. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1761
open I01 P1432 P1586

/-- a is the outermost disk with the smallest number. -/
def Chosen (z : ℂ) (U : Window) (v : SurfaceInput) (a : S12.Address) : Prop :=
  IsTop z U v a ∧ ∀ b, Encodable.encode b < Encodable.encode a → ¬IsTop z U v b

def topAt (z : ℂ) (U : Window) (v : SurfaceInput) : S12.Address := if h : ∃ a, Chosen z U v a then h.choose else []

theorem chosen_unique {z : ℂ} {U : Window} {v : SurfaceInput} {a b : S12.Address} (ha : Chosen z U v a) (hb : Chosen z U v b) : a = b := by
  rcases lt_trichotomy (Encodable.encode a) (Encodable.encode b) with h | h | h
  · exact absurd ha.1 (hb.2 a h)
  · exact Encodable.encode_injective h
  · exact absurd hb.1 (ha.2 b h)

theorem topAt_eq {z : ℂ} {U : Window} {v : SurfaceInput} {a : S12.Address} (h : Chosen z U v a) : topAt z U v = a := by
  unfold topAt
  have he : ∃ a, Chosen z U v a := ⟨a, h⟩
  rw [dite_eq_left he]
  exact chosen_unique he.choose_spec h

theorem exists_top {z : ℂ} {U : Window} {v : SurfaceInput} {a : S12.Address} (h : DiskAt z U v a) : ∃ b, b <+: a ∧ IsTop z U v b := by
  induction hn : a.length using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases hc : ∃ b, b <+: a ∧ b ≠ a ∧ DiskAt z U v b
    · obtain ⟨b, h1, h2, h3⟩ := hc
      have hl : b.length < n := hn ▸ lt_of_le_of_ne h1.length_le fun e => h2 (h1.eq_of_length e)
      obtain ⟨c, h4, h5⟩ := ih _ hl h3 rfl
      exact ⟨c, h4.trans h1, h5⟩
    · push Not at hc
      exact ⟨a, List.prefix_refl a, h, hc⟩

theorem exists_chosen {z : ℂ} {U : Window} {v : SurfaceInput} (h : ∃ a, DiskAt z U v a) : Chosen z U v (topAt z U v) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, -, hb⟩ := exists_top ha
  have hex : ∃ k, ∃ b, Encodable.encode b = k ∧ IsTop z U v b := ⟨_, b, rfl, hb⟩
  obtain ⟨c, h1, h2⟩ := Nat.find_spec hex
  have hc : Chosen z U v c := ⟨h2, fun d hd h3 => Nat.find_min hex (h1 ▸ hd) ⟨d, rfl, h3⟩⟩
  rwa [topAt_eq hc]

/-! ### Measurability -/

theorem top_meas (z : ℂ) (U : Window) (a : S12.Address) : MeasurableSet {v : SurfaceInput | IsTop z U v a} := by
  have : {v : SurfaceInput | IsTop z U v a} = {v | DiskAt z U v a} ∩ ⋂ b, ⋂ (_ : b <+: a), ⋂ (_ : b ≠ a), {v | DiskAt z U v b}ᶜ := by
    ext v; simp [IsTop]
  rw [this]
  exact (disk_meas z U a).inter (.iInter fun b => .iInter fun _ => .iInter fun _ => (disk_meas z U b).compl)

theorem chosen_meas (z : ℂ) (U : Window) (a : S12.Address) : MeasurableSet {v : SurfaceInput | Chosen z U v a} := by
  have : {v : SurfaceInput | Chosen z U v a} = {v | IsTop z U v a} ∩
      ⋂ b, ⋂ (_ : Encodable.encode b < Encodable.encode a), {v | IsTop z U v b}ᶜ := by
    ext v; simp [Chosen]
  rw [this]
  exact (top_meas z U a).inter (.iInter fun b => .iInter fun _ => (top_meas z U b).compl)

theorem topAt_measurable (z : ℂ) (U : Window) : Measurable (topAt z U) := by
  refine measurable_to_countable' fun a => ?_
  by_cases ha : a = []
  · have : topAt z U ⁻¹' {a} = (⋃ b, ⋃ (_ : b ≠ a), {v | Chosen z U v b})ᶜ := by
      ext v
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists]
      refine ⟨fun h b hb hc => hb ((topAt_eq hc).symm.trans h), fun h => ?_⟩
      by_cases he : ∃ b, Chosen z U v b
      · obtain ⟨b, hb⟩ := he
        by_contra hn
        exact h b (fun e => hn (e ▸ topAt_eq hb)) hb
      · rw [topAt, dite_eq_right he, ha]
    rw [this]
    exact (MeasurableSet.iUnion fun b => .iUnion fun _ => chosen_meas z U b).compl
  · have : topAt z U ⁻¹' {a} = {v | Chosen z U v a} := by
      ext v
      refine ⟨fun h => ?_, fun h => topAt_eq h⟩
      by_cases he : ∃ b, Chosen z U v b
      · obtain ⟨b, hb⟩ := he
        have : b = a := (topAt_eq hb).symm.trans h
        exact this ▸ hb
      · exact absurd ((show topAt z U v = a from h).symm.trans (by rw [topAt, dite_eq_right he])) ha
    rw [this]
    exact chosen_meas z U a

/-- Reading at the chosen address. -/
theorem read_top {Y : Type} [MeasurableSpace Y] {z : ℂ} {U : Window} {g : S12.Address → FieldInput → Y} (hg : ∀ a, Measurable (g a)) :
    Measurable fun s : FieldInput => g (topAt z U s.1) s := by
  have h : Measurable fun q : S12.Address × FieldInput => g q.1 q.2 := measurable_from_prod_countable_right hg
  exact h.comp (((topAt_measurable z U).comp measurable_fst).prodMk measurable_id)

/-! ### The event "a is chosen" is seen outside of a -/

def topBit (β : S12.Address → Bool) (b : S12.Address) : Prop := β b = true ∧ ∀ c, c <+: b → c ≠ b → β c = false

/-- `Chosen` in terms of the bits outside. -/
def chosenBits (a : S12.Address) : Set (S12.Address → Bool) :=
  {β | topBit β a ∧ ∀ b, Encodable.encode b < Encodable.encode a → ¬a <+: b → ¬topBit β b}

theorem chosenBits_meas (a : S12.Address) : MeasurableSet (chosenBits a) := by
  have h (b : S12.Address) : MeasurableSet {β : S12.Address → Bool | topBit β b} := by
    have : {β : S12.Address → Bool | topBit β b} = {β | β b = true} ∩ ⋂ c, ⋂ (_ : c <+: b), ⋂ (_ : c ≠ b), {β | β c = false} := by
      ext β; simp [topBit]
    rw [this]
    exact (measurable_pi_apply b (measurableSet_singleton true)).inter
      (MeasurableSet.iInter fun c => MeasurableSet.iInter fun (_ : c <+: b) => MeasurableSet.iInter fun (_ : c ≠ b) =>
        measurable_pi_apply c (measurableSet_singleton false))
  have : chosenBits a = {β | topBit β a} ∩
      ⋂ b, ⋂ (_ : Encodable.encode b < Encodable.encode a), ⋂ (_ : ¬a <+: b), {β | topBit β b}ᶜ := by
    ext β; simp [chosenBits]
  rw [this]
  exact (h a).inter (.iInter fun b => .iInter fun _ => .iInter fun _ => (h b).compl)

theorem bits_off {z : ℂ} {U : Window} {a b : S12.Address} (h : ¬(a <+: b ∧ b ≠ a)) (v : SurfaceInput) :
    bits z U a v b = decide (DiskAt z U v b) := ite_eq_right h

theorem topBit_iff {z : ℂ} {U : Window} {a b : S12.Address} (h : b = a ∨ ¬a <+: b) (v : SurfaceInput) :
    topBit (bits z U a v) b ↔ IsTop z U v b := by
  have h1 : ¬(a <+: b ∧ b ≠ a) := by tauto
  have h2 (c : S12.Address) (hc : c <+: b) (hn : c ≠ b) : ¬(a <+: c ∧ c ≠ a) := by
    rintro ⟨h3, h4⟩
    rcases h with rfl | h
    · exact hn (hc.eq_of_length (le_antisymm hc.length_le h3.length_le))
    · exact h (h3.trans hc)
  unfold topBit IsTop
  rw [bits_off h1, decide_eq_true_iff]
  refine and_congr_right fun _ => forall_congr' fun c => forall_congr' fun hc => forall_congr' fun hn => ?_
  rw [bits_off (h2 c hc hn), decide_eq_false_iff_not]

theorem chosen_iff {z : ℂ} {U : Window} {a : S12.Address} (v : SurfaceInput) : bits z U a v ∈ chosenBits a ↔ Chosen z U v a := by
  change (topBit _ a ∧ ∀ b, _ → _ → ¬topBit _ b) ↔ _
  rw [topBit_iff (Or.inl rfl)]
  refine and_congr_right fun ht => forall_congr' fun b => forall_congr' fun hb => ?_
  by_cases h : a <+: b
  · have hne : b ≠ a := by rintro rfl; exact lt_irrefl _ hb
    have hanc : a ≠ b := hne.symm
    exact ⟨fun _ h1 => h1.2 a h hanc ht.1, fun _ h' => absurd h h'⟩
  · rw [topBit_iff (Or.inr h)]
    exact ⟨fun h1 => h1 h, fun h1 _ => h1⟩

/-! ### The law of the inside of the chosen disk -/

section law
variable {Λ : Measure SurfaceInput} {z : ℂ} {U : Window} {κ : Kernel (S15.LocalPair U × Code) Content} [IsMarkovKernel κ]
  {ω : S15.LocalPair U → Code}

/-- There is a chosen disk, and its place is read from the fields in U. -/
def ruled (z : ℂ) (U : Window) (ω : S15.LocalPair U → Code) : Set FieldInput :=
  {s | Chosen z U s.1 (topAt z U s.1) ∧ coreCode s.1 (topAt z U s.1) = ω (S16.localFields U (inputFields .marks s))}

def loc (U : Window) (s : FieldInput) : S15.LocalPair U := S16.localFields U (inputFields .marks s)
theorem loc_measurable (U : Window) : Measurable (loc U) := (P589.localFields_measurable U).comp fields_measurable

theorem piece_meas (hω : Measurable ω) (a : S12.Address) :
    MeasurableSet {s : FieldInput | Chosen z U s.1 a ∧ coreCode s.1 a = ω (loc U s)} :=
  (measurable_fst (chosen_meas z U a)).inter (measurableSet_eq_fun
    ((measurable_pi_apply a).comp (coreCode_measurable.comp measurable_fst)) (hω.comp (loc_measurable U)))

theorem ruled_union : ruled z U ω = ⋃ a, {s : FieldInput | Chosen z U s.1 a ∧ coreCode s.1 a = ω (loc U s)} := by
  ext s
  simp only [ruled, mem_ofPred_eq, mem_iUnion]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨a, h1, h2⟩ => by rw [topAt_eq h1]; exact ⟨h1, h2⟩⟩

theorem ruled_meas (hω : Measurable ω) : MeasurableSet (ruled z U ω) := by
  rw [ruled_union]; exact .iUnion fun a => piece_meas hω a

/-- **The kernel serves the chosen disk.** -/
theorem top_law [SFinite (painted Λ)] (hω : Measurable ω)
    (h : ∀ a : S12.Address, ((painted Λ).restrict {s | DiskAt z U s.1 a}).map (fun s => (outer z U a s,inside a s.1)) =
      ((painted Λ).restrict {s | DiskAt z U s.1 a}).map (outer z U a) ⊗ₘ κ.comap (near U) (near_measurable U))
    {D : Set (S15.LocalPair U × Content)} {B : Set Outer} (hD : MeasurableSet D) (hB : MeasurableSet B) :
    painted Λ (ruled z U ω ∩ (fun s => outer z U (topAt z U s.1) s) ⁻¹' B ∩ {s | (loc U s,inside (topAt z U s.1) s.1) ∈ D}) =
      ∫⁻ s in ruled z U ω ∩ (fun s => outer z U (topAt z U s.1) s) ⁻¹' B, κ (loc U s,ω (loc U s)) (Prod.mk (loc U s) ⁻¹' D) ∂painted Λ := by
  let Q (a : S12.Address) : Set FieldInput := {s | Chosen z U s.1 a ∧ coreCode s.1 a = ω (loc U s)}
  have hQ (a) : MeasurableSet (Q a) := piece_meas hω a
  have hdis : Pairwise (Function.onFun Disjoint Q) := fun a b hab =>
    Set.disjoint_left.2 fun s h1 h2 => hab (chosen_unique h1.1 h2.1)
  let T (a : S12.Address) : Set Outer := {o | o ∈ B ∧ o.1.2 ∈ chosenBits a ∧ o.2.2 = ω (S16.localFields U o.2.1)}
  have hT (a) : MeasurableSet (T a) := by
    refine hB.inter (MeasurableSet.inter ?_ ?_)
    · exact (measurable_snd.comp measurable_fst) (chosenBits_meas a)
    · exact measurableSet_eq_fun (measurable_snd.comp measurable_snd)
        (hω.comp ((P589.localFields_measurable U).comp (measurable_fst.comp measurable_snd)))
  have hTs (a) (s : FieldInput) : outer z U a s ∈ T a ↔ s ∈ Q a ∧ outer z U a s ∈ B := by
    change (_ ∧ bits z U a s.1 ∈ chosenBits a ∧ _) ↔ _
    rw [chosen_iff]
    exact ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩
  have hQd (a) : Q a ⊆ {s | DiskAt z U s.1 a} := fun s hs => hs.1.1.1
  have eS : ruled z U ω ∩ (fun s => outer z U (topAt z U s.1) s) ⁻¹' B = ⋃ a, {s | outer z U a s ∈ T a} := by
    ext s
    rw [ruled_union]
    simp only [mem_inter_iff, mem_iUnion, mem_preimage, mem_ofPred_eq, hTs]
    exact ⟨fun ⟨⟨a, h1⟩, h2⟩ => ⟨a, h1, by rwa [topAt_eq h1.1] at h2⟩,
      fun ⟨a, h1, h2⟩ => ⟨⟨a, h1⟩, by rwa [topAt_eq h1.1]⟩⟩
  have hTm (a) : MeasurableSet {s | outer z U a s ∈ T a} := outer_measurable z U a (hT a)
  have hTd : Pairwise (Function.onFun Disjoint fun a => {s | outer z U a s ∈ T a}) := fun a b hab =>
    (hdis hab).mono (fun s hs => ((hTs a s).1 hs).1) fun s hs => ((hTs b s).1 hs).1
  have eL : ruled z U ω ∩ (fun s => outer z U (topAt z U s.1) s) ⁻¹' B ∩ {s | (loc U s,inside (topAt z U s.1) s.1) ∈ D} =
      ⋃ a, {s | outer z U a s ∈ T a ∧ (loc U s,inside a s.1) ∈ D} := by
    rw [eS, iUnion_inter]
    refine iUnion_congr fun a => ?_
    ext s
    simp only [mem_inter_iff, mem_ofPred_eq]
    refine and_congr_right fun h1 => ?_
    rw [topAt_eq ((hTs a s).1 h1).1.1]
  have hLm (a) : MeasurableSet {s | outer z U a s ∈ T a ∧ (loc U s,inside a s.1) ∈ D} :=
    (hTm a).inter (((loc_measurable U).prodMk ((inside_measurable a).comp measurable_fst)) hD)
  rw [eL, eS, measure_iUnion (fun a b hab => (hTd hab).mono (fun s h => h.1) fun s h => h.1) hLm, lintegral_iUnion hTm hTd]
  refine tsum_congr fun a => ?_
  let W : Set (Outer × Content) := {q | q.1 ∈ T a ∧ (S16.localFields U q.1.2.1,q.2) ∈ D}
  have hloc : Measurable fun o : Outer => S16.localFields U o.2.1 :=
    (P589.localFields_measurable U).comp (measurable_fst.comp measurable_snd)
  have hW : MeasurableSet W := (measurable_fst (hT a)).inter (((hloc.comp measurable_fst).prodMk measurable_snd) hD)
  have hpair : Measurable fun s : FieldInput => (outer z U a s,inside a s.1) :=
    (outer_measurable z U a).prodMk ((inside_measurable a).comp measurable_fst)
  have h1 := congrArg (fun μ => μ W) (h a)
  rw [Measure.map_apply hpair hW, Measure.restrict_apply (hpair hW), Measure.compProd_apply hW,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hW) (outer_measurable z U a)] at h1
  have e1 : (fun s : FieldInput => (outer z U a s,inside a s.1)) ⁻¹' W ∩ {s | DiskAt z U s.1 a} =
      {s | outer z U a s ∈ T a ∧ (loc U s,inside a s.1) ∈ D} := by
    ext s
    exact ⟨fun hs => hs.1, fun hs => ⟨hs, hQd a ((hTs a s).1 hs.1).1⟩⟩
  rw [e1] at h1
  rw [h1, ← lintegral_indicator (hTm a), ← lintegral_indicator
    (show MeasurableSet {s : FieldInput | DiskAt z U s.1 a} from measurable_fst (disk_meas z U a))]
  refine lintegral_congr fun s => ?_
  by_cases hs : outer z U a s ∈ T a
  · have hsQ := ((hTs a s).1 hs).1
    rw [indicator_of_mem (show s ∈ {s : FieldInput | outer z U a s ∈ T a} from hs),
      indicator_of_mem (show s ∈ {s : FieldInput | DiskAt z U s.1 a} from hQd a hsQ), Kernel.comap_apply]
    have e2 : near U (outer z U a s) = (loc U s,ω (loc U s)) := Prod.ext rfl hsQ.2
    have e3 : Prod.mk (outer z U a s) ⁻¹' W = Prod.mk (loc U s) ⁻¹' D := by
      ext c; exact ⟨fun hc => hc.2, fun hc => ⟨hs, hc⟩⟩
    rw [e2, e3]
  · rw [indicator_of_notMem (show s ∉ {s : FieldInput | outer z U a s ∈ T a} from hs)]
    by_cases hd : s ∈ {s : FieldInput | DiskAt z U s.1 a}
    · rw [indicator_of_mem hd]
      have e3 : Prod.mk (outer z U a s) ⁻¹' W = ∅ := eq_empty_of_forall_notMem fun c hc => hs hc.1
      rw [e3, measure_empty]
    · rw [indicator_of_notMem hd]

end law
end CriticalFK.P1761
#print axioms CriticalFK.P1761.top_law
