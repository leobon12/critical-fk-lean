import CriticalFK.P223Atoms

/-! The probabilistic core of U6.localVersions-geometry. If every choice of
roots in an independent sample admits some index v with finitely many readings,
then one measurable index and one measurable finite list serve almost every
field, for all roots at once. -/
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical
namespace CriticalFK.P223

/-- The least index with the property p, or zero. -/
def leastIndex (p : ℕ → Prop) : ℕ := if h : ∃ n, p n then Nat.find h else 0

theorem leastIndex_spec {p : ℕ → Prop} (h : ∃ n, p n) : p (leastIndex p) := by
  rw [leastIndex, dif_pos h]; exact Nat.find_spec h

theorem leastIndex_le {p : ℕ → Prop} {n : ℕ} (h : p n) : leastIndex p ≤ n := by
  rw [leastIndex, dif_pos ⟨n, h⟩]; exact Nat.find_min' _ h

theorem measurable_leastIndex {Ω : Type} [MeasurableSpace Ω] {E : ℕ → Ω → Prop}
    (hm : ∀ n, MeasurableSet {ω | E n ω}) :
    Measurable fun ω => leastIndex fun n => E n ω := by
  unfold leastIndex
  refine measurable_to_countable' fun j => ?_
  have he : (fun ω => if h : ∃ n, E n ω then Nat.find h else 0) ⁻¹' {j} =
      ({ω | E j ω} ∩ ⋂ i : Fin j, {ω | E i ω}ᶜ) ∪ ({_ω | j = 0} ∩ ⋂ n, {ω | E n ω}ᶜ) := by
    ext ω
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_iInter, mem_compl_iff]
    split_ifs with h
    · rw [Nat.find_eq_iff]
      constructor
      · rintro ⟨h1, h2⟩; exact Or.inl ⟨h1, fun i => h2 i i.2⟩
      · rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
        · exact ⟨h1, fun i hi => h2 ⟨i, hi⟩⟩
        · exact absurd h fun ⟨n, hn⟩ => h2 n hn
    · constructor
      · intro h1; exact Or.inr ⟨h1.symm, fun n hn => h ⟨n, hn⟩⟩
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩)
        · exact absurd ⟨j, h1⟩ h
        · exact h1.symm
  rw [he]
  exact ((hm j).inter (MeasurableSet.iInter fun i : Fin j => (hm i).compl)).union
    ((MeasurableSet.const _).inter (MeasurableSet.iInter fun n => (hm n).compl))

/-- One choice of roots defeats all indices v at once, if each of them has
infinitely many readings arbitrarily late. -/
theorem diagonal_roots {Y : Type} (A : ℕ → ℕ → ℕ → Set Y) (Sep : ℕ → ℕ → Prop) (y₀ : Y)
    (hsep : ∀ s, ∃ r, Sep s r) (hd : ∀ v s r, ¬ Sep s r → A v s r ⊆ {y₀})
    (H : ∀ roots : ℕ → ℕ, (∀ s, Sep s (roots s)) → ∃ v, (⋃ s, A v s (roots s)).Finite) :
    ∃ v N, (⋃ s, ⋃ r, A v (N + s) r).Finite := by
  by_contra hne
  push Not at hne
  have step (k N : ℕ) (F : Finset Y) : ∃ s r y, N ≤ s ∧ Sep s r ∧ y ∈ A k.unpair.1 s r ∧ y ∉ F := by
    obtain ⟨y, hy, hyF⟩ := (Set.Infinite.exists_notMem_finset (hne k.unpair.1 N) (insert y₀ F))
    obtain ⟨s, r, hyA⟩ := mem_iUnion₂.1 hy
    have h1 : y ≠ y₀ := fun h => hyF (by simp [h])
    have h2 : y ∉ F := fun h => hyF (by simp [h])
    refine ⟨N + s, r, y, Nat.le_add_right _ _, ?_, hyA, h2⟩
    by_contra hs
    exact h1 (hd _ _ _ hs hyA)
  choose S R Yy hS hR hY hF using step
  let st : ℕ → ℕ × Finset Y := fun k => Nat.rec (0, ∅)
    (fun k p => (S k p.1 p.2 + 1, insert (Yy k p.1 p.2) p.2)) k
  let σ : ℕ → ℕ := fun k => S k (st k).1 (st k).2
  let η : ℕ → Y := fun k => Yy k (st k).1 (st k).2
  have hst1 (k : ℕ) : (st (k + 1)).1 = σ k + 1 := rfl
  have hst2 (k : ℕ) : (st (k + 1)).2 = insert (η k) (st k).2 := rfl
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun k => by
    have : (st (k + 1)).1 ≤ σ (k + 1) := hS _ _ _
    rw [hst1] at this; omega
  have hmem (k j : ℕ) (h : j < k) : η j ∈ (st k).2 := by
    induction k with
    | zero => omega
    | succ k ih =>
      rw [hst2]
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
      · exact Finset.mem_insert_of_mem (ih h)
      · exact Finset.mem_insert_self _ _
  have hη : Function.Injective η := by
    intro j k hjk
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hF k _ _ (hjk ▸ hmem k j h)
    · exact hF j _ _ (hjk ▸ hmem j k h)
  choose r₀ hr₀ using hsep
  let roots : ℕ → ℕ := fun s => if h : ∃ k, σ k = s then
    R h.choose (st h.choose).1 (st h.choose).2 else r₀ s
  have hroots (k : ℕ) : roots (σ k) = R k (st k).1 (st k).2 := by
    have h : ∃ j, σ j = σ k := ⟨k, rfl⟩
    have he : h.choose = k := hσ.injective h.choose_spec
    simp only [roots, dif_pos h, he]
  obtain ⟨v, hv⟩ := H roots fun s => by
    by_cases h : ∃ k, σ k = s
    · obtain ⟨k, rfl⟩ := h
      rw [hroots]; exact hR _ _ _
    · simp only [roots, dif_neg h]; exact hr₀ s
  refine Set.infinite_range_of_injective (f := fun m => η (Nat.pair v m))
    (fun a b h => (Nat.pair_eq_pair.1 (hη h)).2) (hv.subset ?_)
  rintro _ ⟨m, rfl⟩
  refine mem_iUnion.2 ⟨σ (Nat.pair v m), ?_⟩
  rw [hroots]
  have := hY (Nat.pair v m) (st (Nat.pair v m)).1 (st (Nat.pair v m)).2
  rwa [Nat.unpair_pair] at this

section
variable {X A Y : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace Y]
  [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace Y]
  (f : ℕ → ℕ → ℕ → A → Y)

/-- All readings with index v from the copies N, N+1, ... -/
def readAll (v N : ℕ) (J : ℕ → A) (k : ℕ) : Y :=
  f v k.unpair.2.unpair.1 k.unpair.2.unpair.2 (J (N + k.unpair.1))

theorem range_readAll (v N : ℕ) (J : ℕ → A) :
    range (readAll f v N J) = ⋃ s, ⋃ r, range fun i => f v r i (J (N + s)) := by
  ext y
  simp only [mem_range, mem_iUnion]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨_, _, _, rfl⟩
  · rintro ⟨s, r, i, rfl⟩
    exact ⟨Nat.pair s (Nat.pair r i), by simp [readAll]⟩

variable {f}

theorem measurable_readAll (hf : ∀ v r i, Measurable (f v r i)) (v N : ℕ) :
    Measurable (readAll f v N) :=
  measurable_pi_iff.2 fun k => (hf _ _ _).comp (measurable_pi_apply _)

/-- Finitely many readings of an iid sample exhaust the law of every reading. -/
theorem finite_readings_exhaust (hf : ∀ v r i, Measurable (f v r i)) (ν : Measure A)
    [IsProbabilityMeasure ν] :
    ∀ᵐ J ∂Measure.infinitePi (fun _ : ℕ => ν), ∀ v N, (range (readAll f v N J)).Finite →
      ν {a | ∃ r i, f v r i a ∉ range (readAll f v N J)} = 0 := by
  have h1 (v N r i : ℕ) : ∀ᵐ J ∂Measure.infinitePi (fun _ : ℕ => ν),
      (range fun s => f v r i (J (N + s))).Finite →
        ν {a | f v r i a ∉ range fun s => f v r i (J (N + s))} = 0 := by
    let _ : IsProbabilityMeasure (ν.map (f v r i)) :=
      (Measure.isProbabilityMeasure_map_iff (hf v r i).aemeasurable).2 inferInstance
    have hZ (s : ℕ) : Measurable fun J : ℕ → A => f v r i (J (N + s)) :=
      (hf v r i).comp (measurable_pi_apply _)
    have hind : iIndepFun (fun s (J : ℕ → A) => f v r i (J (N + s)))
        (Measure.infinitePi (fun _ : ℕ => ν)) :=
      (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ y => f v r i y)
        (fun _ => hf v r i)).precomp (add_right_injective N)
    have hlaw (s : ℕ) : (Measure.infinitePi (fun _ : ℕ => ν)).map
        (fun J => f v r i (J (N + s))) = ν.map (f v r i) := by
      change (Measure.infinitePi (fun _ : ℕ => ν)).map (f v r i ∘ fun J => J (N + s)) = _
      rw [← Measure.map_map (hf v r i) (measurable_pi_apply _), Measure.infinitePi_map_eval]
    by_cases hs : ∃ s : Set Y, s.Finite ∧ (ν.map (f v r i)) s = 1
    · filter_upwards [iid_sampleGood _ _ _ hZ hind hlaw hs] with J hJ _
      have := hJ.2.1
      rw [Measure.map_apply (hf v r i) hJ.1.measurableSet.compl] at this
      exact this
    · filter_upwards [P04.iid_infinite_range _ _ _ hZ hind hlaw hs] with J hJ h
      exact absurd h hJ
  filter_upwards [ae_all_iff.2 fun v => ae_all_iff.2 fun N => ae_all_iff.2 fun r =>
    ae_all_iff.2 fun i => h1 v N r i] with J hJ v N hfin
  have hsub (r i : ℕ) : (range fun s => f v r i (J (N + s))) ⊆ range (readAll f v N J) := by
    rw [range_readAll]
    rintro _ ⟨s, rfl⟩
    exact mem_iUnion₂.2 ⟨s, r, i, rfl⟩
  have : {a | ∃ r i, f v r i a ∉ range (readAll f v N J)} ⊆
      ⋃ r, ⋃ i, {a | f v r i a ∉ range fun s => f v r i (J (N + s))} := by
    rintro a ⟨r, i, ha⟩
    exact mem_iUnion₂.2 ⟨r, i, fun h => ha (hsub r i h)⟩
  refine measure_mono_null this (measure_iUnion_null fun r => measure_iUnion_null fun i => ?_)
  exact hJ v N r i (hfin.subset (hsub r i))

theorem select_index_and_list (hf : ∀ v r i, Measurable (f v r i)) (μ : Measure X)
    [IsProbabilityMeasure μ] (ν : Kernel X A) [IsMarkovKernel ν] (X₀ : Set X)
    (Sep : ℕ → A → Prop) (y₀ : Y) (hd : ∀ v r i a, ¬ Sep r a → f v r i a = y₀)
    (hG : ∀ᵐ x ∂μ, x ∈ X₀ → ∀ᵐ a ∂ν x, ∃ r, Sep r a)
    (H : ∀ᵐ x ∂μ, x ∈ X₀ → ∀ᵐ J ∂Measure.infinitePi (fun _ : ℕ => ν x),
      ∀ roots : ℕ → ℕ, (∀ s, Sep (roots s) (J s)) →
        ∃ v, (⋃ s, range fun i => f v (roots s) i (J s)).Finite) :
    ∃ v : X → ℕ, Measurable v ∧ ∃ l : X → List Y, Measurable l ∧
      ∀ᵐ x ∂μ, x ∈ X₀ → ∀ᵐ a ∂ν x, ∀ r i, f (v x) r i a ∈ l x := by
  obtain ⟨j, hj, hjlaw⟩ := ν.exists_measurable_map_eq_unitInterval
  let R : Measure (ℕ → unitInterval) := Measure.infinitePi (fun _ : ℕ => volume)
  have : IsProbabilityMeasure R := by dsimp [R]; infer_instance
  let S : X × (ℕ → unitInterval) → ℕ → A := fun p s => j p.1 (p.2 s)
  have hS : Measurable S := measurable_pi_iff.2 fun s =>
    hj.comp (measurable_fst.prodMk ((measurable_pi_apply s).comp measurable_snd))
  have hlaw (x : X) : Measure.infinitePi (fun _ : ℕ => ν x) = R.map (fun u => S (x, u)) := by
    have := Measure.infinitePi_map_pi (fun _ : ℕ => (volume : Measure unitInterval))
      (f := fun _ => j x) (fun _ => hj.of_uncurry_left)
    simpa only [hjlaw] using this.symm
  let E : ℕ → X × (ℕ → unitInterval) → Prop := fun m p =>
    (range (readAll f m.unpair.1 m.unpair.2 (S p))).Finite ∧
      ν p.1 {a | ∃ r i, f m.unpair.1 r i a ∉ range (readAll f m.unpair.1 m.unpair.2 (S p))} = 0
  have hE (m : ℕ) : MeasurableSet {p | E m p} := by
    have hr : Measurable fun p => readAll f m.unpair.1 m.unpair.2 (S p) :=
      (measurable_readAll hf _ _).comp hS
    refine (hr measurableSet_finite_range).inter ?_
    let ν' : Kernel (X × (ℕ → unitInterval)) A := ν.comap Prod.fst measurable_fst
    have hs : MeasurableSet {q : (X × (ℕ → unitInterval)) × A |
        ∃ r i, f m.unpair.1 r i q.2 ∉ range (readAll f m.unpair.1 m.unpair.2 (S q.1))} := by
      have : {q : (X × (ℕ → unitInterval)) × A |
          ∃ r i, f m.unpair.1 r i q.2 ∉ range (readAll f m.unpair.1 m.unpair.2 (S q.1))} =
          ⋃ r, ⋃ i, ⋂ k, {q | readAll f m.unpair.1 m.unpair.2 (S q.1) k =
            f m.unpair.1 r i q.2}ᶜ := by
        ext q; simp
      rw [this]
      exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun i => MeasurableSet.iInter fun k =>
        (measurableSet_eq_fun ((measurable_pi_apply k).comp (hr.comp measurable_fst))
          ((hf _ r i).comp measurable_snd)).compl
    exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left (κ := ν') hs) measurable_const
  have hgood : ∀ᵐ x ∂μ, ∀ᵐ u ∂R, x ∈ X₀ → ∃ m, E m (x, u) := by
    filter_upwards [hG, H] with x h1 h2
    by_cases hx : x ∈ X₀
    swap
    · exact Eventually.of_forall fun _ h => absurd h hx
    have h3 : ∀ᵐ J ∂Measure.infinitePi (fun _ : ℕ => ν x), ∀ s, ∃ r, Sep r (J s) := by
      refine ae_all_iff.2 fun s => ?_
      refine ae_of_ae_map (f := fun J : ℕ → A => J s) (p := fun a => ∃ r, Sep r a)
        (measurable_pi_apply s).aemeasurable ?_
      rw [Measure.infinitePi_map_eval]; exact h1 hx
    have h4 := (h2 hx).and (h3.and (finite_readings_exhaust hf (ν x)))
    rw [hlaw x] at h4
    filter_upwards [ae_of_ae_map (hS.comp measurable_prodMk_left).aemeasurable h4]
      with u ⟨h5, h6, h7⟩ _
    obtain ⟨v, N, hfin⟩ := diagonal_roots (fun v s r => range fun i => f v r i (S (x, u) s))
      (fun s r => Sep r (S (x, u) s)) y₀ h6
      (fun v s r hs => by rintro _ ⟨i, rfl⟩; exact hd _ _ _ _ hs) h5
    rw [← range_readAll f v N] at hfin
    refine ⟨Nat.pair v N, ?_, ?_⟩
    · simpa only [Nat.unpair_pair] using hfin
    · have h8 := h7 v N hfin
      simpa only [Nat.unpair_pair, Function.comp_apply] using h8
  -- Fubini needs a measurable event, so the set X₀ is dropped on a full set of x.
  have hfix : ∃ u, ∀ᵐ x ∂μ, x ∈ X₀ → ∃ m, E m (x, u) := by
    let B : Set (X × (ℕ → unitInterval)) := {p | ∃ m, E m p}
    have hB : MeasurableSet B := by
      have : B = ⋃ m, {p | E m p} := by ext p; simp [B]
      rw [this]; exact MeasurableSet.iUnion hE
    let X₁ : Set X := {x | ∀ᵐ u ∂R, (x, u) ∈ B}
    have hX₁ : MeasurableSet X₁ := by
      have : X₁ = {x | R (Prod.mk x ⁻¹' Bᶜ) = 0} := rfl
      rw [this]
      exact measurableSet_eq_fun (measurable_measure_prodMk_left hB.compl) measurable_const
    have h8 : ∀ᵐ x ∂μ, ∀ᵐ u ∂R, x ∈ X₁ → (x, u) ∈ B := Eventually.of_forall fun x => by
      by_cases hx : x ∈ X₁
      · filter_upwards [show ∀ᵐ u ∂R, (x, u) ∈ B from hx] with u hu _ using hu
      · exact Eventually.of_forall fun _ h => absurd h hx
    have h9 : MeasurableSet {p : X × (ℕ → unitInterval) | p.1 ∈ X₁ → p ∈ B} := by
      have : {p : X × (ℕ → unitInterval) | p.1 ∈ X₁ → p ∈ B} = (Prod.fst ⁻¹' X₁)ᶜ ∪ B := by
        ext p; simp [imp_iff_not_or]
      rw [this]; exact (measurable_fst hX₁).compl.union hB
    obtain ⟨u, hu⟩ := ((Measure.ae_ae_comm h9).1 h8).exists
    refine ⟨u, ?_⟩
    filter_upwards [hu, hgood] with x h1 h2 hx
    exact h1 (by filter_upwards [h2] with u hu using hu hx)
  obtain ⟨u, hu⟩ := hfix
  let m : X → ℕ := fun x => leastIndex fun n => E n (x, u)
  have hm : Measurable m := measurable_leastIndex (E := fun n x => E n (x, u))
    fun n => measurable_prodMk_right (hE n)
  have hSu : Measurable fun x => S (x, u) := hS.comp measurable_prodMk_right
  refine ⟨fun x => (m x).unpair.1, (measurable_from_top (f := fun n : ℕ => n.unpair.1)).comp hm,
    fun x => finiteRangeList (readAll f (m x).unpair.1 (m x).unpair.2 (S (x, u))), ?_, ?_⟩
  · exact measurable_finiteRangeList.comp (IGBlueprint.Lib.N42_1Fin.measurable_cases
      (F := fun n x => readAll f n.unpair.1 n.unpair.2 (S (x, u))) hm
      fun n => (measurable_readAll hf _ _).comp hSu)
  · filter_upwards [hu] with x hx hx₀
    have h := hx hx₀
    have hmE : E (m x) (x, u) := leastIndex_spec h
    have h0 := hmE.2
    rw [measure_eq_zero_iff_ae_notMem] at h0
    filter_upwards [h0] with a ha r i
    rw [(finiteRangeList_spec _ hmE.1).2]
    by_contra hni
    exact ha ⟨r, i, hni⟩

end
end CriticalFK.P223
