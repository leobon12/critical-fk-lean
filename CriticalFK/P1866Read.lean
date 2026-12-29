import CriticalFK.P1472Plan

/-! P1866: the finite reading of a piece (code of the primary address of its caller, two steps of it), its Borel measurability, and one
Borel limit for all extractions whose tree law lives below a given finite measure. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1866
open S08 I01 P1159 P1160 P1819 P1468 P599

/-! ## The code of an address -/

/-- The least code of a primary address with the caller of the name n. -/
def codeOf (x : PalmSample) (n : S12.Address) : ℕ :=
  sInf {N | ∃ a : S12.Address, Encodable.encode a = N ∧ mosaicCaller x n = finiteCaller x a}

theorem same_measurable (n a : S12.Address) : MeasurableSet {x : PalmSample | mosaicCaller x n = finiteCaller x a} := by
  rw [measurableSet_setOfPred]
  apply P191.measurable_sigma_out
  intro k
  apply measurable_from_prod_countable_left
  intro t
  have hf : Measurable fun q : ST1.F (ST4.size k) × Seeds =>
      mosaicCaller (P564.tapeAt q.1 t (ST1.cornerMarks _,q.2)) n = finiteCaller (P564.tapeAt q.1 t (ST1.cornerMarks _,q.2)) a :=
    measurable_from_prod_countable_right fun M =>
      (measurable_of_countable (fun o : Option (FanCaller (ST1.representative M)) × Option (FanCaller (ST1.representative M)) => o.1 = o.2)).comp
        ((P564.mosaicCaller_measurable (P564.corner M) t n).prodMk ((P505.finiteCaller_measurable (P564.corner M) t a).mono le_rfl le_top))
  have hc : Measurable fun y : ST1.Sample (ST4.size k) => y.1 := P191.measurable_sigma_out _ fun _ => measurable_const
  convert hf.comp ((hc.comp measurable_fst).prodMk measurable_snd) using 1
  funext x
  have e1 := P564.mosaicCaller_marks (M := x.1.1) (t := t) (x.1.2,x.2) (ST1.cornerMarks _,x.2) rfl n
  have e2 := P505.finiteCaller_marks (M := x.1.1) x.1.2 (ST1.cornerMarks _) x.2 t a
  exact congrArg₂ (fun o o' : Option (FanCaller (ST1.representative x.1.1)) => o = o') e1 e2

theorem codeOf_measurable (n : S12.Address) : Measurable fun x => codeOf x n := by
  have h : ∀ N, MeasurableSet {x : PalmSample | ∃ a : S12.Address, Encodable.encode a = N ∧ mosaicCaller x n = finiteCaller x a} := fun N => by
    simp only [ofPred_exists, ofPred_and]
    exact .iUnion fun a => (MeasurableSet.const _).inter (same_measurable n a)
  refine measurable_to_countable' fun N => ?_
  have e : (fun x => codeOf x n) ⁻¹' {N} =
      ({x | ∃ a : S12.Address, Encodable.encode a = N ∧ mosaicCaller x n = finiteCaller x a} ∩
        ⋂ K, ⋂ (_ : K < N), {x | ∃ a : S12.Address, Encodable.encode a = K ∧ mosaicCaller x n = finiteCaller x a}ᶜ) ∪
      ({_x | N = 0} ∩ ⋂ K, {x | ∃ a : S12.Address, Encodable.encode a = K ∧ mosaicCaller x n = finiteCaller x a}ᶜ) := by
    ext x
    set S : Set ℕ := {N | ∃ a : S12.Address, Encodable.encode a = N ∧ mosaicCaller x n = finiteCaller x a} with hS
    have m : ∀ K, x ∈ {x | ∃ a : S12.Address, Encodable.encode a = K ∧ mosaicCaller x n = finiteCaller x a} ↔ K ∈ S := fun K => Iff.rfl
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_iInter, mem_compl_iff, m, mem_ofPred_eq]
    change sInf S = N ↔ _
    constructor
    · rintro rfl
      rcases S.eq_empty_or_nonempty with h0 | h0
      · right; rw [h0]; simp
      · exact .inl ⟨Nat.sInf_mem h0, fun K hK => Nat.notMem_of_lt_sInf hK⟩
    · rintro (⟨h1, h2⟩ | ⟨rfl, h2⟩)
      · exact le_antisymm (Nat.sInf_le h1) (not_lt.1 fun h3 => h2 _ h3 (Nat.sInf_mem ⟨N, h1⟩))
      · rw [show S = ∅ from eq_empty_of_forall_notMem h2, Nat.sInf_empty]
  rw [e]
  exact ((h N).inter (.iInter fun K => .iInter fun _ => (h K).compl)).union ((MeasurableSet.const _).inter (.iInter fun K => (h K).compl))

/-! ## The steps -/

/-- The step at the fraction u of a piece. -/
def stepAt (u : ℚ) {x : PalmSample} (p : MosaicPiece x) : ℕ := p.first + ⌊(u : ℝ) * (p.last - p.first : ℕ)⌋₊

/-- The step at the fraction u of the piece number i. -/
def stepOf (i : ℕ) (u : ℚ) (x : PalmSample) (l : List (MosaicPiece x)) : ℕ := ((l[i]?).map (stepAt u)).getD 0

theorem stepOf_measurable (c : FiniteChartCode) (i : ℕ) (u : ℚ) (P : ℝ) :
    Measurable fun z : PalmSample × MosaicMarks => stepOf i u z.1 (finiteMosaicPieces z.1 P c.key.requests z.2) := by
  refine P1302.pieces_reader c P (fun x l => stepOf i u x l) fun M t v w l => ?_
  unfold stepOf
  rw [List.getElem?_map]
  cases l[i]? <;> rfl

abbrev Places3 := ℕ × ℝ × ℝ

/-- **The finite reading**: address, and the times of the steps at the fractions u and w of the piece number i. -/
def reading (c : FiniteChartCode) (i : ℕ) (n : S12.Address) (u w : ℚ) (P : ℝ) (z : PalmSample × MosaicMarks) : Places3 :=
  (codeOf z.1 n, (stepOf i u z.1 (finiteMosaicPieces z.1 P c.key.requests z.2) : ℝ) / F05.peelingTime P,
    (stepOf i w z.1 (finiteMosaicPieces z.1 P c.key.requests z.2) : ℝ) / F05.peelingTime P)

theorem reading_measurable (c : FiniteChartCode) (i : ℕ) (n : S12.Address) (u w : ℚ) (P : ℝ) : Measurable (reading c i n u w P) := by
  have hd : Measurable fun n : ℕ => (n : ℝ) / F05.peelingTime P := measurable_of_countable _
  exact ((codeOf_measurable n).comp measurable_fst).prodMk
    ((hd.comp (stepOf_measurable c i u P)).prodMk (hd.comp (stepOf_measurable c i w P)))

/-! ## One Borel limit -/

theorem mem_good_set (ν : Measure S12.PrimaryInput) [IsFiniteMeasure ν] : ∃ B, MeasurableSet B ∧ (∀ t ∈ B, Fine t) ∧
    ((∀ᵐ t ∂ν, Fine t) → ∀ᵐ t ∂ν, t ∈ B) := by
  obtain ⟨B, hBN, hB, he⟩ := (fine_null ν).exists_measurable_subset_ae_eq
  refine ⟨B, hB, fun t ht => hBN ht, fun h => ?_⟩
  filter_upwards [he, h] with t a1 a2 using (iff_of_eq a1).2 a2

variable {Y : Type} [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  [StandardBorelSpace Y] [Nonempty Y]

/-- **`P1472.shared_limit` below a finite measure of trees**: one Borel function for all extractions of all kinds whose tree has a law
below ν. The sample itself is a `Track`. -/
theorem limit_below (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (c : FiniteChartCode)
    (ν : Measure S12.PrimaryInput) [IsFiniteMeasure ν] (hν : ∀ᵐ t ∂ν, Fine t)
    (F : ℝ → PalmSample × MosaicMarks → Y) (hF : ∀ P, Measurable (F P)) {G : Set (S12.PrimaryInput × MosaicMarks)} (hG : MeasurableSet G)
    (hl : ∀ P x t m, Track c P x t m → Fine t → (t, m) ∈ G → ∃ w, Tendsto (fun j => F (P j) (x j, m)) atTop (𝓝 w)) :
    ∃ Φ : S12.PrimaryInput × MosaicMarks → Y, Measurable Φ ∧ ∀ (κ : SurfaceKind) (Ω : Type) [MeasurableSpace Ω] (p : PrimaryData Ω),
      IsMarked κ p → p.law.map (fun ω => (p.limit ω).tree) ≪ ν →
      (∀ᵐ z ∂p.law.prod mosaicMarkLaw, ((p.limit z.1).tree, z.2) ∈ G) →
      ∀ᵐ z ∂allChartMeasure p c, Track c p.scale (fun j => p.finite j z.1) (p.limit z.1).tree z.2 ∧ Fine (p.limit z.1).tree ∧
        ((p.limit z.1).tree, z.2) ∈ G ∧ Tendsto (fun j => F (p.scale j) (p.finite j z.1, z.2)) atTop (𝓝 (Φ ((p.limit z.1).tree, z.2))) := by
  obtain ⟨B, hB, hf, hBν⟩ := mem_good_set ν
  have hg : ∀ t ∈ B, TreeGood t ∧ Apart t := fun t ht => ⟨treeGood_of (L := limitOf t) (hf t ht).1, (hf t ht).2⟩
  have := P599.Cut.markLaw_sfinite
  let I := {P : ℕ → ℝ // Tendsto P atTop atTop}
  have : Nonempty I := ⟨⟨fun j => (j : ℝ), tendsto_natCast_atTop_atTop⟩⟩
  let S : I → Set Data := fun P => {q | Sound c B P.1 q ∧ q.2 ∈ G}
  have mS : ∀ P, MeasurableSet (S P) := fun P =>
    (measurableSet_setOfPred.2 (sound_measurable c hB P.1)).inter (measurable_snd hG)
  have mF : ∀ (P : I) j, Measurable fun q : Data => F (P.1 j) (q.1 j, q.2.2) := fun P j =>
    (hF _).comp (((measurable_pi_apply j).comp measurable_fst).prodMk measurable_snd.snd)
  have key : ∀ P : I, ∃ Φ : S12.PrimaryInput × MosaicMarks → Y, Measurable Φ ∧
      ∀ q ∈ S P, Tendsto (fun j => F (P.1 j) (q.1 j, q.2.2)) atTop (𝓝 (Φ q.2)) := fun P => by
    refine limit_factor (mS P) (mF P) measurable_snd (fun q hq => hl _ _ _ _ (Sound.track hg P.2 hq.1) (hf _ hq.1.1) hq.2) ?_
    intro q hq q' hq' e v w hv hw
    have t1 := Sound.track hg P.2 hq.1
    have t2 := Sound.track hg P.2 hq'.1
    rw [← e] at t2 hw
    exact P1472.same_limit F t1 t2 (fun Q y T => hl _ _ _ _ T (hf _ hq.1.1) hq.2) hv hw
  choose f mf hf' using key
  let R : I → Set (S12.PrimaryInput × MosaicMarks) := fun P => {v | ∃ x : ℕ → PalmSample, (x, v) ∈ S P}
  have nR : ∀ (μ : Measure (S12.PrimaryInput × MosaicMarks)) [IsFiniteMeasure μ] P, NullMeasurableSet (R P) μ := fun μ _ P =>
    MoT.Pf.S18_N7m.nullMeasurableSet_proj μ (E := {w : (S12.PrimaryInput × MosaicMarks) × (ℕ → PalmSample) | (w.2, w.1) ∈ S P})
      ((measurable_snd.prodMk measurable_fst) (mS P))
  obtain ⟨A, hA, hAf⟩ := glue (ν.prod mosaicMarkLaw) R nR mf (by
    rintro P P' v ⟨x, hx⟩ ⟨x', hx'⟩
    exact P1472.same_limit F (Sound.track (q := (x, v)) hg P.2 hx.1) (Sound.track (q := (x', v)) hg P'.2 hx'.1)
      (fun Q y T => hl _ _ _ _ T (hf _ hx.1.1) hx.2) (hf' P (x, v) hx) (hf' P' (x', v) hx'))
  refine ⟨A, hA, fun κ Ω _ p hp hac aG => ?_⟩
  obtain ⟨X, k1, -⟩ := P1468.kind_ae h1 h3 hp
  have := X.prob
  have bt : ∀ᵐ ω ∂p.law, (p.limit ω).tree ∈ B := ae_of_ae_map X.tree.aemeasurable (hac.ae_le (hBν hν))
  have hA' : ∀ᵐ z ∂p.law.prod mosaicMarkLaw, ((p.limit z.1).tree, z.2) ∈ R ⟨p.scale, X.scale⟩ →
      A ((p.limit z.1).tree, z.2) = f ⟨p.scale, X.scale⟩ ((p.limit z.1).tree, z.2) := by
    have q : Measure.QuasiMeasurePreserving (fun z : Ω × MosaicMarks => ((p.limit z.1).tree, z.2)) (p.law.prod mosaicMarkLaw) (ν.prod mosaicMarkLaw) := by
      refine ⟨(X.tree.comp measurable_fst).prodMk measurable_snd, ?_⟩
      have e : (p.law.prod mosaicMarkLaw).map (fun z : Ω × MosaicMarks => ((p.limit z.1).tree, z.2)) =
          (p.law.map fun ω => (p.limit ω).tree).prod mosaicMarkLaw :=
        (MeasurePreserving.prod (f := fun ω => (p.limit ω).tree) (g := id) ⟨X.tree, rfl⟩ (MeasurePreserving.id _)).map_eq
      rw [e]
      exact hac.prod .rfl
    exact q.ae (hAf ⟨p.scale, X.scale⟩)
  refine (ae_allCharts p c _).2 fun bound => ?_
  have hS : MeasurableSet (stableChartEvent p c bound) := measurableSet_setOfPred.2
    (ev_measurable fun j => measurableSet_setOfPred.1 (P1115.event_measurable p c bound j (X.finite j)))
  refine (ae_restrict_iff' hS).2 ?_
  filter_upwards [P1468.sound_ae h1 h3 hp c bt bound, hA', aG] with z a1 a2 a3 hz
  have s : dataAt p z ∈ S ⟨p.scale, X.scale⟩ := ⟨a1 hz, a3⟩
  refine ⟨Sound.track hg X.scale s.1, hf _ s.1.1, a3, ?_⟩
  rw [a2 ⟨_, s⟩]
  exact hf' ⟨p.scale, X.scale⟩ (dataAt p z) s

end CriticalFK.P1866
