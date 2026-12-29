import CriticalFK.P1855Paint
import CriticalFK.P1759Defs

/-! P1855: **the bits for one sample J are fair coins** (`toss_law`): countably many pairs of sets of loops are enough to single out finitely many
loops of one system (`exists_family`), so the directions of J' against J have the law of coins. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1855.Fair
open S10 P38 P203 P1243

def Clear (S : WallSystem) : Prop := ValidSystem false S ∧ ∀ W, Occurs S W → pole ∉ W.loop.trace
def Has (S : WallSystem) (L : ST3.Loop) : Prop := ∃ W, Occurs S W ∧ W.loop = L

theorem within_ball {L : ST3.Loop} (h : pole ∉ L.trace) : ∃ n, L.trace ⊆ ball n := by
  have hc : IsCompact L.trace := (P170.trace_isClosed L).isCompact
  have hcov : L.trace ⊆ ⋃ n : ℕ, ball n := fun x hx => by
    cases x using OnePoint.rec with
    | infty => exact (h hx).elim
    | coe z =>
      obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
      exact mem_iUnion.2 ⟨n, z, by rw [Metric.mem_ball, dist_zero_right]; linarith, rfl⟩
  exact hc.elim_directed_cover (fun n : ℕ => ball n) (fun n => P1243.isOpen_disk _) hcov (directed_of_isDirected_le fun n m h => P1166.disk_mono h)

/-- A loop of a system is isolated among its loops. -/
theorem isolated {S : WallSystem} (hS : Clear S) {L : ST3.Loop} (hL : Has S L) : ∃ U, IsOpen U ∧ L ∈ U ∧ ∀ L', Has S L' → L' ∈ U → L' = L := by
  obtain ⟨V, hV, rfl⟩ := hL
  have hd : 0 < V.loop.diameter :=
    Metric.diam_pos (P209.simple_trace_nontrivial (hS.1.1 V hV).1.1) (P170.trace_isClosed _).isCompact.isBounded
  have hf := hS.1.2.2.1 (V.loop.diameter / 2) (by positivity)
  let G : Set ST3.Loop := {L' | Has S L' ∧ V.loop.diameter / 2 ≤ L'.diameter}
  have hG : G.Finite := by
    refine (hf.image fun n => (selectedWall S n).loop).subset ?_
    rintro L' ⟨⟨W, ⟨n, hn⟩, rfl⟩, h⟩
    exact ⟨n, ⟨W, hn, h⟩, by simp [selectedWall, hn]⟩
  refine ⟨{L' | V.loop.diameter / 2 < L'.diameter} ∩ (G \ {V.loop})ᶜ, (isOpen_lt continuous_const P140.loop_diameter_continuous).inter
    (hG.subset sdiff_subset).isClosed.isOpen_compl, ⟨by change V.loop.diameter / 2 < V.loop.diameter; linarith, fun h => h.2 rfl⟩, fun L' h1 h2 => ?_⟩
  by_contra hne
  exact h2.2 ⟨⟨h1, h2.1.le⟩, hne⟩

abbrev Code := Finset ℕ × Finset ℕ × ℕ

theorem exists_family : ∃ A B : Code → Set ST3.Loop,
    (∀ i, MeasurableSet (A i) ∧ MeasurableSet (B i) ∧ Disjoint (A i) (B i) ∧ Within i.2.2 (A i) ∧ Within i.2.2 (B i)) ∧
    ∀ S, Clear S → ∀ F G : Finset ST3.Loop, (∀ L ∈ F ∪ G, Has S L) → Disjoint F G →
      ∃ i, ∀ L, Has S L → ((L ∈ A i ↔ L ∈ F) ∧ (L ∈ B i ↔ L ∈ G)) := by
  let := P12.loop_secondCountable
  obtain ⟨b, hb⟩ := (TopologicalSpace.countable_countableBasis ST3.Loop).exists_eq_range (by
    obtain ⟨t, ht, -⟩ := (TopologicalSpace.isBasis_countableBasis ST3.Loop).exists_subset_of_mem_open (mem_univ defaultWall.loop) isOpen_univ
    exact ⟨t, ht⟩)
  have hB : TopologicalSpace.IsTopologicalBasis (range b) := hb ▸ TopologicalSpace.isBasis_countableBasis _
  let O : ℕ → Set ST3.Loop := fun n => {L | L.trace ⊆ ball n}
  have mO (n) : MeasurableSet (O n) := measurableSet_trace_subset_open (P1243.isOpen_disk _)
  have mU (s : Finset ℕ) (n : ℕ) : MeasurableSet ((⋃ k ∈ s, b k) ∩ O n) :=
    (Finset.measurableSet_biUnion s fun k _ => (hB.isOpen ⟨k, rfl⟩).measurableSet).inter (mO n)
  refine ⟨fun i => (⋃ k ∈ i.1, b k) ∩ O i.2.2, fun i => ((⋃ k ∈ i.2.1, b k) ∩ O i.2.2) \ ((⋃ k ∈ i.1, b k) ∩ O i.2.2),
    fun i => ⟨mU _ _, (mU _ _).diff (mU _ _), disjoint_sdiff_right, fun L h => h.2, fun L h => h.1.2⟩, fun S hS F G hFG hd => ?_⟩
  have h1 : ∀ L, ∃ k n, L ∈ F ∪ G → L ∈ b k ∧ (∀ L', Has S L' → L' ∈ b k → L' = L) ∧ L.trace ⊆ ball n := fun L => by
    by_cases hL : L ∈ F ∪ G
    · obtain ⟨U, hU, hLU, hU'⟩ := isolated hS (hFG L hL)
      obtain ⟨_, ⟨k, rfl⟩, h2, h3⟩ := hB.exists_subset_of_mem_open hLU hU
      obtain ⟨W, hW, e⟩ := hFG L hL
      obtain ⟨n, hn⟩ := within_ball (e ▸ hS.2 W hW)
      exact ⟨k, n, fun _ => ⟨h2, fun L' a c => hU' L' a (h3 c), hn⟩⟩
    · exact ⟨0, 0, fun h => (hL h).elim⟩
  choose k n h using h1
  let N := (F ∪ G).sup n
  have hN : ∀ L ∈ F ∪ G, L ∈ O N := fun L hL => (h L hL).2.2.trans (P1166.disk_mono (Finset.le_sup (f := n) hL))
  have key : ∀ (F' : Finset ST3.Loop) (_ : F' ⊆ F ∪ G) L, Has S L → (L ∈ (⋃ j ∈ F'.image k, b j) ∩ O N ↔ L ∈ F') := fun F' hF' L hL => by
    constructor
    · rintro ⟨h2, -⟩
      simp only [mem_iUnion, Finset.mem_image, exists_prop] at h2
      obtain ⟨_, ⟨L', h3, rfl⟩, h4⟩ := h2
      rw [(h L' (hF' h3)).2.1 L hL h4]; exact h3
    · intro h2
      refine ⟨?_, hN L (hF' h2)⟩
      simp only [mem_iUnion, Finset.mem_image, exists_prop]
      exact ⟨_, ⟨L, h2, rfl⟩, (h L (hF' h2)).1⟩
  refine ⟨(F.image k, G.image k, N), fun L hL => ⟨key F Finset.subset_union_left L hL, ?_⟩⟩
  change L ∈ _ \ _ ↔ _
  rw [Set.mem_sdiff, key F Finset.subset_union_left L hL, key G Finset.subset_union_right L hL]
  exact ⟨fun h => h.1, fun h => ⟨h, fun h' => Finset.disjoint_left.1 hd h' h⟩⟩

/-! ### Bits -/

/-- The loop number n of S has in T the same direction: a Borel form. -/
def Agr (S T : WallSystem) (n : ℕ) : Prop :=
  ∃ m, (T m).isSome = true ∧ (selectedWall T m).loop = (selectedWall S n).loop ∧ (Up (selectedWall T m) ↔ Up (selectedWall S n))

def toss (S T : WallSystem) (c : ℕ → Bool) (n : ℕ) : Bool := if (S n).isSome then decide (Agr S T n) else c n

theorem toss_measurable : Measurable fun p : (WallSystem × WallSystem) × (ℕ → Bool) => toss p.1.1 p.1.2 p.2 := by
  have := P1166.loop_standardBorel
  have hl : Measurable fun W : S10.Wall => W.loop := P206.measurable_wallCode.fst
  refine measurable_pi_iff.2 fun n => ?_
  have m1 : MeasurableSet {p : (WallSystem × WallSystem) × (ℕ → Bool) | Agr p.1.1 p.1.2 n} := by
    have e : {p : (WallSystem × WallSystem) × (ℕ → Bool) | Agr p.1.1 p.1.2 n} = ⋃ m, {p | (p.1.2 m).isSome = true ∧
        (selectedWall p.1.2 m).loop = (selectedWall p.1.1 n).loop ∧ (Up (selectedWall p.1.2 m) ↔ Up (selectedWall p.1.1 n))} := by ext; simp [Agr]
    rw [e]
    refine MeasurableSet.iUnion fun m => ?_
    have a1 : Measurable fun p : (WallSystem × WallSystem) × (ℕ → Bool) => selectedWall p.1.2 m := (measurable_selectedWall m).comp measurable_fst.snd
    have a2 : Measurable fun p : (WallSystem × WallSystem) × (ℕ → Bool) => selectedWall p.1.1 n := (measurable_selectedWall n).comp measurable_fst.fst
    exact (measurable_fst.snd (measurableSet_wallSlot m)).inter ((measurableSet_eq_fun (hl.comp a1) (hl.comp a2)).inter
      ((a1 up_measurable).iff (a2 up_measurable)))
  exact Measurable.ite (measurable_fst.fst (measurableSet_wallSlot n)) (P201.meas_dec m1) ((measurable_pi_apply n).comp measurable_snd)

/-- Same loop, both valid: same left side iff the pole is on the same side. -/
theorem left_iff {V W : S10.Wall} (hV : V.Valid) (hW : W.Valid) (e : V.loop = W.loop) (hp : pole ∉ V.loop.trace) : V.left = W.left ↔ (Up V ↔ Up W) := by
  constructor
  · intro h; unfold Up; rw [h]
  · intro h
    have TV := P209.sides hV .left
    have TW := P209.sides hW .left
    by_cases h1 : Up V
    · exact (TV.compA h1).symm.trans ((by rw [e] : connectedComponentIn V.loop.traceᶜ pole = connectedComponentIn W.loop.traceᶜ pole).trans (TW.compA (h.1 h1)))
    · have h2 : ¬Up W := fun h' => h1 (h.2 h')
      have hr : ∀ {X : S10.Wall}, X.Valid → pole ∉ X.loop.trace → ¬Up X → X.left = X.loop.traceᶜ \ connectedComponentIn X.loop.traceᶜ pole := fun {X} hX hp hn => by
        have T := P209.sides hX .left
        have h3 : pole ∈ X.side Side.left.opp := (T.union.ge hp).resolve_left hn
        rw [T.symm.compA h3, ← T.union, union_sdiff_right, T.disj.sdiff_eq_left]; rfl
      rw [hr hV hp h1, hr hW (e ▸ hp) h2, e]

theorem agr_iff {S T : WallSystem} (hS : Clear S) (hT : Clear T) (n : ℕ) (hn : (S n).isSome) :
    Agr S T n ↔ ∃ W W', S n = some W ∧ Occurs T W' ∧ W'.loop.trace = W.loop.trace ∧ W'.left = W.left := by
  obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 hn
  have eW : selectedWall S n = W := by simp [selectedWall, hW]
  unfold Agr
  rw [eW]
  constructor
  · rintro ⟨m, h1, h2, h3⟩
    obtain ⟨V, hV⟩ := Option.isSome_iff_exists.1 h1
    have eV : selectedWall T m = V := by simp [selectedWall, hV]
    rw [eV] at h2 h3
    exact ⟨W, V, hW, ⟨m, hV⟩, by rw [h2], (left_iff (hT.1.1 V ⟨m, hV⟩).1 (hS.1.1 W ⟨n, hW⟩).1 h2 (hT.2 V ⟨m, hV⟩)).2 h3⟩
  · rintro ⟨W0, V, h0, ⟨m, hV⟩, h2, h3⟩
    obtain rfl : W = W0 := Option.some.inj (hW.symm.trans h0)
    have eV : selectedWall T m = V := by simp [selectedWall, hV]
    have vV := (hT.1.1 V ⟨m, hV⟩).1
    have vW := (hS.1.1 W ⟨n, hW⟩).1
    have hl := P192.simple_eq_of_trace vV.1 vW.1 h2
    exact ⟨m, by rw [hV]; rfl, by rw [eV]; exact hl, by rw [eV]; exact (left_iff vV vW hl (hT.2 V ⟨m, hV⟩)).1 h3⟩

/-! ### The law -/

variable {S : WallSystem} {κ : Measure WallSample} [IsProbabilityMeasure κ] {T : WallSample → WallSystem} {A B : Code → Set ST3.Loop}

theorem coin_half (b : Bool) : (PMF.uniformOfFintype Bool).toMeasure {b} = 1 / 2 := by
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]; simp

theorem coins_cylinder (s : Finset ℕ) (ε : ℕ → Bool) : P1759.coins {c | ∀ i ∈ s, c i = ε i} = (1 / 2 : ℝ≥0∞) ^ s.card := by
  have e : {c : ℕ → Bool | ∀ i ∈ s, c i = ε i} = Set.pi (s : Set ℕ) fun i => {ε i} := by ext c; simp [Set.pi]
  rw [e, P1759.coins, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  simp

/-- What one needs of a draw J' over the sample J. -/
structure Draw (S T T' : WallSystem) : Prop where
  clear : Clear T
  loops : ∀ L, Has T L ↔ Has S L
  valid : ValidSystem false T'
  same : SameSystem T' T

theorem slots_law (hfam : ∀ S, Clear S → ∀ F G : Finset ST3.Loop, (∀ L ∈ F ∪ G, Has S L) → Disjoint F G →
      ∃ i, ∀ L, Has S L → ((L ∈ A i ↔ L ∈ F) ∧ (L ∈ B i ↔ L ∈ G)))
    (hκ : ∀ i k, κ {w | w.2 ∈ E1 (A i) (B i) k} = (1 / 2 : ℝ≥0∞) ^ k * κ {w | w.2 ∈ E0 (A i) (B i) k}) (hS : Clear S)
    (hT : ∀ᵐ w ∂κ, Draw S (T w) w.2) (s : Finset ℕ) (hs : ∀ n ∈ s, (S n).isSome) (ε : ℕ → Bool) :
    κ {w | ∀ n ∈ s, decide (Agr S (T w) n) = ε n} = (1 / 2 : ℝ≥0∞) ^ s.card := by
  let L : ℕ → ST3.Loop := fun n => (selectedWall S n).loop
  have hw : ∀ {n}, n ∈ s → S n = some (selectedWall S n) := fun {n} hn => by
    obtain ⟨W, hW⟩ := Option.isSome_iff_exists.1 (hs n hn)
    simp [selectedWall, hW]
  have hLi : InjOn L s := fun n hn m hm e => hS.1.2.1 n m _ _ (hw hn) (hw hm) e
  let P : ℕ → Prop := fun n => (ε n = true ↔ Up (selectedWall S n))
  let F : Finset ST3.Loop := (s.filter P).image L
  let G : Finset ST3.Loop := (s.filter fun n => ¬P n).image L
  have hFG : F ∪ G = s.image L := by rw [← Finset.image_union, Finset.filter_union_filter_not_eq]
  have hd : Disjoint F G := by
    refine Finset.disjoint_left.2 fun x h1 h2 => ?_
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨m, hm, e⟩ := Finset.mem_image.1 h2
    obtain ⟨n1, n2⟩ := Finset.mem_filter.1 hn
    obtain ⟨m1, m2⟩ := Finset.mem_filter.1 hm
    obtain rfl := hLi m1 n1 e
    exact m2 n2
  have hH : ∀ x ∈ F ∪ G, Has S x := fun x hx => by
    rw [hFG] at hx
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨_, ⟨n, hw hn⟩, rfl⟩
  obtain ⟨i, hi⟩ := hfam S hS F G hH hd
  have inF : ∀ {n}, n ∈ s → (L n ∈ F ↔ P n) := fun {n} hn => by
    constructor
    · intro h
      obtain ⟨m, hm, e⟩ := Finset.mem_image.1 h
      obtain ⟨m1, m2⟩ := Finset.mem_filter.1 hm
      rwa [← hLi m1 hn e]
    · exact fun h => Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hn, h⟩)
  have inG : ∀ {n}, n ∈ s → (L n ∈ G ↔ ¬P n) := fun {n} hn => by
    constructor
    · intro h
      obtain ⟨m, hm, e⟩ := Finset.mem_image.1 h
      obtain ⟨m1, m2⟩ := Finset.mem_filter.1 hm
      rwa [← hLi m1 hn e]
    · exact fun h => Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hn, h⟩)
  have h0 : ∀ᵐ w ∂κ, w.2 ∈ E0 (A i) (B i) s.card := hT.mono fun w hw' => by
    change (hits _ w.2).encard = _
    rw [hits_encard hw'.valid, same_loops hw'.same]
    have : loopsIn (A i ∪ B i) (T w) = ((s.image L : Finset ST3.Loop) : Set ST3.Loop) := by
      ext x
      rw [← hFG]
      constructor
      · rintro ⟨h1, h2⟩
        have h3 := hi x ((hw'.loops x).1 h2)
        rw [Finset.mem_coe, Finset.mem_union]
        exact h1.imp h3.1.1 h3.2.1
      · intro hx
        have h3 := hi x (hH x hx)
        rw [Finset.mem_coe, Finset.mem_union] at hx
        exact ⟨hx.imp h3.1.2 h3.2.2, (hw'.loops x).2 (hH x (Finset.mem_union.2 hx))⟩
    rw [this, encard_coe_eq_coe_finsetCard, Finset.card_image_of_injOn hLi]
  have h1 : κ {w | w.2 ∈ E0 (A i) (B i) s.card} = 1 := by
    rw [← measure_univ (μ := κ)]
    exact measure_congr (h0.mono fun w h => propext ⟨fun _ => trivial, fun _ => h⟩)
  have h2 := hκ i s.card
  rw [h1, mul_one] at h2
  rw [← h2]
  refine measure_congr ((hT.and h0).mono fun w ⟨d, hw0⟩ => propext ?_)
  change (∀ n ∈ s, decide (Agr S (T w) n) = ε n) ↔ (_ ∧ Obeys (A i) (B i) w.2)
  rw [show ((hits (A i ∪ B i) w.2).encard = s.card) = True from eq_true hw0, true_and, same_obeys d.same]
  -- the wall of the loop number n in T
  have agr : ∀ {n V}, n ∈ s → Occurs (T w) V → V.loop = L n → (Agr S (T w) n ↔ (Up V ↔ Up (selectedWall S n))) := fun {n V} hn hV e => by
    constructor
    · rintro ⟨m, m1, m2, m3⟩
      obtain ⟨X, hX⟩ := Option.isSome_iff_exists.1 m1
      have eX : selectedWall (T w) m = X := by simp [selectedWall, hX]
      obtain ⟨m', hm'⟩ := hV
      rw [eX] at m2 m3
      obtain rfl := d.clear.1.2.1 m m' X V hX hm' (m2.trans e.symm)
      obtain rfl : X = V := Option.some.inj (hX.symm.trans hm')
      exact m3
    · intro h
      obtain ⟨m, hm⟩ := hV
      have eV : selectedWall (T w) m = V := by simp [selectedWall, hm]
      exact ⟨m, by rw [hm]; rfl, by rw [eV]; exact e, by rw [eV]; exact h⟩
  constructor
  · intro h V hV
    have h3 := hi V.loop ((d.loops _).1 ⟨V, hV, rfl⟩)
    constructor
    · intro hA
      obtain ⟨n, hn, e⟩ := Finset.mem_image.1 (h3.1.1 hA)
      obtain ⟨n1, n2⟩ := Finset.mem_filter.1 hn
      have h4 := h n n1
      have h5 := agr n1 hV e.symm
      by_cases h6 : ε n = true
      · rw [h6, decide_eq_true_iff] at h4; exact (h5.1 h4).2 (n2.1 h6)
      · rw [Bool.eq_false_iff.2 h6, decide_eq_false_iff_not, h5] at h4
        have h7 : ¬Up (selectedWall S n) := fun h => h6 (n2.2 h)
        by_contra h8; exact h4 ⟨fun h => (h8 h).elim, fun h => (h7 h).elim⟩
    · intro hB hu
      obtain ⟨n, hn, e⟩ := Finset.mem_image.1 (h3.2.1 hB)
      obtain ⟨n1, n2⟩ := Finset.mem_filter.1 hn
      have h4 := h n n1
      have h5 := agr n1 hV e.symm
      refine n2 ?_
      change ε n = true ↔ Up (selectedWall S n)
      rw [← h4, decide_eq_true_iff, h5]
      exact ⟨fun h => h.1 hu, fun h => ⟨fun _ => h, fun _ => hu⟩⟩
  · intro h n hn
    obtain ⟨V, hV, e⟩ := (d.loops _).2 ⟨_, ⟨n, hw hn⟩, rfl⟩
    have h5 := agr hn hV e
    have h3 := hi (L n) ⟨_, ⟨n, hw hn⟩, rfl⟩
    refine Bool.eq_iff_iff.2 ?_
    rw [decide_eq_true_iff, h5]
    by_cases hP : P n
    · have h6 := (h V hV).1 (e ▸ h3.1.2 ((inF hn).2 hP))
      exact ⟨fun h7 => hP.2 (h7.1 h6), fun h7 => ⟨fun _ => hP.1 h7, fun _ => h6⟩⟩
    · have h6 := (h V hV).2 (e ▸ h3.2.2 ((inG hn).2 hP))
      constructor
      · intro h7
        by_contra h8
        exact hP ⟨fun h => (h8 h).elim, fun h => (h6 (h7.2 h)).elim⟩
      · intro h7
        exact ⟨fun h => (h6 h).elim, fun h => (hP ⟨fun _ => h, fun _ => h7⟩).elim⟩

end CriticalFK.P1855.Fair
