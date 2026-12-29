import CriticalFK.P1118Block
import CriticalFK.P562Plan
import CriticalFK.I01TopSeparable

/-! P1118: the tapes of the retained disks are one of countably many injective reindexings of the
common tape (`P562.Gap5`). Hypothesis: no terminal belongs to two blocks. -/
noncomputable section
open Set MeasureTheory
open scoped Classical
namespace CriticalFK.P1118
open I01 P562

/-- A map with, for every block, the list of its disks by rank. There are countably many. -/
abbrev DiskLists (c : FiniteChartCode) := Σ k : ℕ, Σ M : ST1.F (ST4.size k),
  Fin c.blocks → List (Option (EmbeddedDisk (ST1.representative M)))

/-- The coordinate of a rank which has no disk with a tape of its own. -/
def rankKey (c : FiniteChartCode) (t : TapeIndex c) : SeedKey :=
  (5,[Encodable.encode c,t.1.val,t.2.1,t.2.2.1.val,Encodable.encode t.2.2.2.1],t.2.2.2.2)

theorem rankKey_injective (c : FiniteChartCode) : Function.Injective (rankKey c) := by
  rintro ⟨b, i, q⟩ ⟨b', i', q'⟩ h
  simp only [rankKey, Prod.mk.injEq, List.cons.injEq, true_and, and_true,
    Encodable.encode_inj, Fin.val_inj] at h
  obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
  exact Prod.ext h1 (Prod.ext h2 (Prod.ext h3 (Prod.ext h4 h5)))

/-- The coordinate which key `q` of rank `i` in block `b` reads, if the disk of this rank is `o`. -/
def readKey (c : FiniteChartCode) {n : ℕ+} {M : ST1.Decorated n} (o : Option (EmbeddedDisk M))
    (t : TapeIndex c) : SeedKey :=
  match o with
  | none => rankKey c t
  | some D => match joinedDisk D.filling.2 with
    | none => rankKey c t
    | some J => diskIndex D J t.2.2

def listIndex (c : FiniteChartCode) (l : DiskLists c) (t : TapeIndex c) : SeedKey :=
  readKey c ((l.2.2 t.1)[t.2.1]?).join t

theorem readKey_cases (c : FiniteChartCode) {n : ℕ+} {M : ST1.Decorated n}
    (o : Option (EmbeddedDisk M)) (t : TapeIndex c) : readKey c o t = rankKey c t ∨
      ∃ D J, o = some D ∧ joinedDisk D.filling.2 = some J ∧ readKey c o t = diskIndex D J t.2.2 := by
  cases o with
  | none => exact Or.inl rfl
  | some D =>
    cases hJ : joinedDisk D.filling.2 with
    | none => left; simp only [readKey, hJ]
    | some J => right; exact ⟨D, J, rfl, hJ, by simp only [readKey, hJ]⟩

/-- Disjoint disks at different ranks make the reading injective. -/
theorem readKey_injective (c : FiniteChartCode) {n : ℕ+} {M : ST1.Decorated n}
    (o : Fin c.blocks → ℕ → Option (EmbeddedDisk M))
    (hfit : ∀ b i D, o b i = some D → Fit D)
    (hdis : ∀ b i D b' i' E, o b i = some D → o b' i' = some E → (b,i) ≠ (b',i') →
      Disjoint (range D.dart) (range E.dart)) :
    Function.Injective fun t : TapeIndex c => readKey c (o t.1 t.2.1) t := by
  intro s t h
  dsimp only at h
  rcases readKey_cases c (o s.1 s.2.1) s with h1 | ⟨D, J, hD, hJ, h1⟩ <;>
    rcases readKey_cases c (o t.1 t.2.1) t with h2 | ⟨E, K, hE, hK, h2⟩ <;>
    rw [h1, h2] at h
  · exact rankKey_injective c h
  · exact absurd h.symm (diskIndex_rank _ _ _ _ _ _ _)
  · exact absurd h (diskIndex_rank _ _ _ _ _ _ _)
  · by_cases hr : (s.1,s.2.1) = (t.1,t.2.1)
    · obtain ⟨b, i, q⟩ := s
      obtain ⟨b', i', q'⟩ := t
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hr
      obtain rfl : D = E := Option.some.inj (hD.symm.trans hE)
      obtain rfl : J = K := Option.some.inj (hJ.symm.trans hK)
      have := diskIndex_injective (hfit _ _ _ hD) (joined_exact hJ) h
      dsimp only at this
      rw [this]
    · exact absurd h (diskIndex_separate (hfit _ _ _ hD) (hfit _ _ _ hE) (joined_pos hJ)
        (joined_pos hK) (hdis _ _ _ _ _ _ hD hE hr) _ _)

/-- The lists which one realization selects. -/
def listsOf (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) : DiskLists c :=
  ⟨x.1, x.2.1.1.1, fun b => (List.range (blockDisks (actualBlockAtom c b x P m)).length).map
    (actualBlockDiskRepaired c b x P m)⟩

theorem range_get {A : Type*} (n : ℕ) (f : ℕ → Option A) (hf : ∀ i, n ≤ i → f i = none) (i : ℕ) :
    (((List.range n).map f)[i]?).join = f i := by
  rw [List.getElem?_map]
  by_cases hi : i < n
  · rw [List.getElem?_range hi]; rfl
  · rw [List.getElem?_eq_none (by simpa using hi), hf i (by omega)]
    rfl

theorem listsOf_get (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks)
    (b : Fin c.blocks) (i : ℕ) :
    (((listsOf c x P m).2.2 b)[i]?).join = actualBlockDiskRepaired c b x P m i :=
  range_get _ _ (fun i hi => actualBlockDiskRepaired_outside c b x P m i hi) i

theorem listsOf_seeds (c : FiniteChartCode) (x : PalmSample) (P : ℝ) (m : MosaicMarks) :
    (fun b => actualBlockSeedsRepaired c b x P m) =
      reindexedTape c (listIndex c (listsOf c x P m)) (palmTape x) := by
  funext b i q
  unfold reindexedTape listIndex
  rw [listsOf_get]
  unfold actualBlockSeedsRepaired
  cases actualBlockDiskRepaired c b x P m i with
  | none => rfl
  | some D =>
    dsimp only [readKey]
    cases joinedDisk D.filling.2 with
    | none => rfl
    | some J => exact seeds_index x.2.1 D J q

theorem listsOf_injective {c : FiniteChartCode} (hc : c.Separable) (ht : TerminalsOnce c)
    {x : PalmSample} {P : ℝ} {m : MosaicMarks} (hx : c.Realized x P m) :
    Function.Injective (listIndex c (listsOf c x P m)) := by
  have he : listIndex c (listsOf c x P m) = fun t : TapeIndex c =>
      readKey c (actualBlockDiskRepaired c t.1 x P m t.2.1) t := by
    funext t
    unfold listIndex
    rw [listsOf_get]
    rfl
  rw [he]
  have hd : PiecesDisjoint x P c.key.requests m := hx.1.2.2.2.2.2.2.2.2.1
  refine readKey_injective c (fun b i => actualBlockDiskRepaired c b x P m i) ?_ ?_
  · intro b i D hD
    obtain ⟨s, -, hs⟩ := disk_place hx hD
    exact hs.fit
  · intro b i D b' i' E hD hE hne
    obtain ⟨s, hs, hs'⟩ := disk_place hx hD
    obtain ⟨t, ht1, ht2⟩ := disk_place hx hE
    refine hs'.disjoint hd ht2 fun hst => hne ?_
    subst hst
    obtain rfl := place_owner hc ht hs ht1
    rw [place_injective hs ht1]

/-- `P562.Gap5` for the charts in which no terminal is retained twice. -/
def Gap5_repaired : Prop :=
  ∀ (c : FiniteChartCode), c.Separable → TerminalsOnce c → ∀ P : ℝ,
    ∃ f : ℕ → TapeIndex c → SeedKey,
      (∀ n, Function.Injective (f n)) ∧
      ∀ (x : PalmSample) (m : MosaicMarks), c.Realized x P m → ∃ n,
        (fun b => actualBlockSeedsRepaired c b x P m) = reindexedTape c (f n) (palmTape x)

theorem Gap5_repaired_of : Gap5_repaired := by
  intro c hc ht P
  obtain ⟨x₀, P₀, m₀, -⟩ := P552.compilable_realized c hc.1
  have : Nonempty (DiskLists c) := ⟨listsOf c x₀ P₀ m₀⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat (DiskLists c)
  refine ⟨fun n => if Function.Injective (listIndex c (g n)) then listIndex c (g n)
    else rankKey c, fun n => ?_, fun x m hx => ?_⟩
  · dsimp only
    split_ifs with h
    · exact h
    · exact rankKey_injective c
  · obtain ⟨n, hn⟩ := hg (listsOf c x P m)
    refine ⟨n, ?_⟩
    dsimp only
    rw [hn, ite_eq_left (listsOf_injective hc ht hx)]
    exact listsOf_seeds c x P m

/-- The original text, from the clause which `Separable` lacks. -/
theorem Gap5_of_once (h : ∀ c : FiniteChartCode, c.Separable → TerminalsOnce c) : P562.Gap5 :=
  fun c hc => Gap5_repaired_of c hc (h c hc)

/-- `separable_index` with the new clause: retained codes of positive mass have it. -/
theorem separable_index_once (h₁ : U7_11a) (h₂ : U7_11a_first) (h₃ : U7_11b) {Ω : Type}
    [MeasurableSpace Ω] (p : PrimaryData Ω) {B : ℕ} (b : S12.PrivateBuffers B ST1.Sphere)
    (hb : b.Separated) (hp : IsMarkedPrimaryExtraction p) (h : ℕ)
    (hc : compiledChartLaw p b h ≠ 0) :
    (chartIndex h).1.Separable ∧ TerminalsOnce (chartIndex h).1 := by
  have hs := separable_index h₁ h₂ h₃ p b hb hp h hc
  refine ⟨hs, ?_⟩
  rw [compiledChartLaw_of p b h hs.1] at hc
  have hne : {z | (chartIndex h).1.Absorbs ∧ RetainedChart p b (chartIndex h).1 z}.Nonempty := by
    by_contra hn
    rw [Set.not_nonempty_iff_eq_empty.mp hn, Measure.restrict_empty] at hc
    exact hc rfl
  obtain ⟨z, hz⟩ := hne
  exact terminalsOnce_of_retained p b hs.1 hz.2

#print axioms Gap5_repaired_of
#print axioms Gap5_of_once
#print axioms separable_index_once
end CriticalFK.P1118
