import CriticalFK.P1893Class

/-! P1893. Sequences of charts: only finitely many kinds occur, and two sequences may be mixed. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1893
open I01 P1402
open P1302 (callers childStep)
open P1751 (requests)
open P965 (IsCut Fixed)

theorem finite_lists {α : Type*} {E : Set α} (hE : E.Finite) (n : ℕ) : {l : List α | l.length = n ∧ ∀ a ∈ l, a ∈ E}.Finite := by
  have : Finite E := hE
  refine ((List.finite_length_eq E n).image (List.map Subtype.val)).subset ?_
  rintro l ⟨h1, h2⟩
  exact ⟨l.attachWith (· ∈ E) h2, by simpa using h1, by simp⟩

/-- A sequence with finitely many values is constant along a subsequence. -/
theorem subseq_of_finite {α : Type*} (f : ℕ → α) {S : Set α} (hS : S.Finite) (h : ∀ i, f i ∈ S) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i j, f (φ i) = f (φ j) := by
  have : Finite S := hS
  obtain ⟨a, ha⟩ := Finite.exists_infinite_fiber fun i => (⟨f i, h i⟩ : S)
  have ha : (((fun i => (⟨f i, h i⟩ : S)) ⁻¹' {a}) : Set ℕ).Infinite := Set.infinite_coe_iff.1 ha
  have hφ : ∀ i, f (Nat.nth (· ∈ ((fun i => (⟨f i, h i⟩ : S)) ⁻¹' {a} : Set ℕ)) i) = a := fun i =>
    congrArg Subtype.val (Nat.nth_mem_of_infinite (p := (· ∈ ((fun i => (⟨f i, h i⟩ : S)) ⁻¹' {a} : Set ℕ))) ha i)
  exact ⟨_, Nat.nth_strictMono ha, fun i j => (hφ i).trans (hφ j).symm⟩

/-- The cuts of one clock are finitely many. -/
theorem cuts_finite (h : ℕ) (a : S12.Address) : {t | IsCut h a t}.Finite := by
  have h1 : {t : MosaicTime | ∃ r ∈ mosaicRequests h, t ∈ r.times}.Finite := by
    refine ((mosaicRequests h).flatMap MosaicRequest.times).finite_toSet.subset ?_
    rintro t ⟨r, hr, ht⟩
    exact List.mem_flatMap.2 ⟨r, hr, ht⟩
  have h2 := ((finite_lt_nat (mosaicRequests h).length).image MosaicTime.beforeJump).union
    ((finite_lt_nat (mosaicRequests h).length).image MosaicTime.afterJump)
  refine ((h1.union h2).union (finite_singleton MosaicTime.start)).subset ?_
  intro t ht
  cases ht with
  | start => exact .inr rfl
  | sweep_first h => exact .inl (.inl ⟨_, h, by simp [MosaicRequest.times]⟩)
  | sweep_last h => exact .inl (.inl ⟨_, h, by simp [MosaicRequest.times]⟩)
  | stop h => exact .inl (.inl ⟨_, h, by simp [MosaicRequest.times]⟩)
  | before h => exact .inl (.inr (.inl ⟨_, (List.getElem?_eq_some_iff.1 h).1, rfl⟩))
  | after h => exact .inl (.inr (.inr ⟨_, (List.getElem?_eq_some_iff.1 h).1, rfl⟩))

variable {c : FiniteChartCode}

theorem prefix_birth (x : PalmSample) (a : S12.Address) : poolBirth x a ∈ a.inits := by
  rw [List.mem_inits]
  unfold poolBirth
  split
  · exact List.prefix_refl a
  · exact List.take_prefix _ _

theorem side_small (P : ℝ) (m : MosaicMarks) (x : PalmSample) : ∀ l ∈ (H22.layout c P m x).map Prod.fst, l.length ≤ 1 := by
  intro l hl
  rw [H22.layout, List.map_map] at hl
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hl
  obtain ⟨⟨r, i⟩, -, rfl⟩ := List.mem_map.1 (show p ∈ finiteMosaicPieces x P c.key.requests m from hp)
  simp only [Function.comp_apply]
  split_ifs with h
  · rw [P562.readMosaicPiece_request] at h
    cases r with
    | fresh | sweep | terminal | central => simp [MosaicRequest.isJump] at h
    | bridge | face | chunk => simp only [readMosaicPiece]; split <;> simp
  · simp

instance : Finite F14.Side := Finite.of_surjective (fun b : Bool => if b then F14.Side.left else .right) fun s => by
  cases s
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

/-- **Along a subsequence all charts are of one kind.** -/
theorem kinds (bound : ℕ) (Q : ℕ → ℝ) (M : ℕ → MosaicMarks) (X : ℕ → PalmSample) (hM : ∀ i, boundedChartMarks c bound (M i)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i j, SameKind c (Q (φ i)) (M (φ i)) (X (φ i)) (Q (φ j)) (M (φ j)) (X (φ j)) := by
  let n := (requests c).length
  let D : ℕ → List ℕ × List (List F14.Side) × List S12.Address × Set (S12.Address × MosaicTime × MosaicTime) × Set (S12.Address × ℕ) := fun i =>
    ((M i).2, (H22.layout c (Q i) (M i) (X i)).map Prod.fst, (callers c).map (poolBirth (X i)),
      {q | (q.1 ∈ callers c ∧ IsCut c.key.requests q.1 q.2.1 ∧ IsCut c.key.requests q.1 q.2.2) ∧
        stp c (Q i) (M i) (X i) q.1 q.2.1 < stp c (Q i) (M i) (X i) q.1 q.2.2},
      {q | (q.1 ∈ callers c ∧ q.2 < n) ∧ childStep (X i) q.1 = designatedStep (X i) (Q i) (requests c) (M i) q.1.dropLast q.2})
  have f1 := finite_lists (finite_le_nat bound) n
  have f2 := finite_lists (List.finite_length_le F14.Side 1) n
  have f3 := finite_lists ((callers c).flatMap List.inits).finite_toSet (callers c).length
  have g4 : {q : S12.Address × MosaicTime × MosaicTime | q.1 ∈ callers c ∧ IsCut c.key.requests q.1 q.2.1 ∧ IsCut c.key.requests q.1 q.2.2}.Finite := by
    refine ((callers c).finite_toSet.biUnion fun a _ => (finite_singleton a).prod ((cuts_finite c.key.requests a).prod (cuts_finite c.key.requests a))).subset ?_
    rintro ⟨a, t, u⟩ ⟨h1, h2, h3⟩
    exact mem_biUnion (x := a) h1 ⟨rfl, h2, h3⟩
  have g5 : {q : S12.Address × ℕ | q.1 ∈ callers c ∧ q.2 < n}.Finite := (callers c).finite_toSet.prod (finite_lt_nat n)
  obtain ⟨φ, h1, h2⟩ := subseq_of_finite D (f1.prod (f2.prod (f3.prod (g4.finite_subsets.prod g5.finite_subsets)))) fun i =>
    ⟨⟨(hM i).1.1, (hM i).2⟩, ⟨by simp [D, H22.layout, P1751.piecesOf, finiteMosaicPieces, n, P1751.requests], side_small _ _ _⟩,
      ⟨by simp [D], fun b hb => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
        exact List.mem_flatMap.2 ⟨a, ha, prefix_birth _ _⟩⟩, fun _ h => h.1, fun _ h => h.1⟩
  refine ⟨φ, h1, fun i j => ?_⟩
  have h := h2 j i
  simp only [D, Prod.mk.injEq] at h
  obtain ⟨e1, e2, e3, e4, e5⟩ := h
  refine ⟨e1, e2, List.map_inj_left.1 e3, fun a ha t u ht hu => ?_, fun b hb _ _ i' hi' => ?_⟩
  · have := Set.ext_iff.1 e4 (a, t, u)
    simpa [ha, ht, hu] using this
  · have := Set.ext_iff.1 e5 (b, i')
    simpa [hb, show i' < n from hi'] using this

/-! Two sequences in turn. -/

section Inter
variable {α β : Type*} {f g : ℕ → α}

theorem inter_even (f g : ℕ → α) (i : ℕ) : inter f g (2 * i) = f i := by simp [inter]
theorem inter_odd (f g : ℕ → α) (i : ℕ) : inter f g (2 * i + 1) = g i := by
  have h1 : (2 * i + 1) % 2 = 1 := by omega
  have h2 : (2 * i + 1) / 2 = i := by omega
  simp [inter, h1, h2]

theorem inter_all {p : ℕ → Prop} (h1 : ∀ i, p (2 * i)) (h2 : ∀ i, p (2 * i + 1)) (n : ℕ) : p n := by
  rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
  · exact h1 i
  · exact h2 i

theorem inter_tendsto {l : Filter α} (h1 : Tendsto f atTop l) (h2 : Tendsto g atTop l) : Tendsto (inter f g) atTop l := by
  intro s hs
  obtain ⟨n1, h1⟩ := eventually_atTop.1 (h1 hs)
  obtain ⟨n2, h2⟩ := eventually_atTop.1 (h2 hs)
  refine mem_map.2 (eventually_atTop.2 ⟨2 * max n1 n2, fun n hn => ?_⟩)
  rcases Nat.even_or_odd' n with ⟨i, rfl | rfl⟩
  · exact (inter_even f g i).symm ▸ h1 i (by omega)
  · exact (inter_odd f g i).symm ▸ h2 i (by omega)

/-- If the mixed sequence settles, the two sequences agree from some index on. -/
theorem inter_fixed (h : Fixed (inter f g)) : ∀ᶠ i in atTop, f i = g i := by
  obtain ⟨t, h⟩ := h
  obtain ⟨n, h⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop n] with i hi
  rw [← inter_even f g i, ← inter_odd f g i, h _ (by omega), h _ (by omega)]

end Inter

variable {bound : ℕ} {P : ℕ → ℝ} {ok : ℕ → RawChartKey c → Prop} {s : ChartScales} {J J' : ℕ → ℕ} {M M' : ℕ → MosaicMarks} {X X' : ℕ → PalmSample}

theorem Approach.sub (h : Approach c bound P ok s J M X) {φ : ℕ → ℕ} (hφ : StrictMono φ) : Approach c bound P ok s (J ∘ φ) (M ∘ φ) (X ∘ φ) :=
  ⟨h.late.comp hφ.tendsto_atTop, fun i => h.good (φ i), h.near.comp hφ.tendsto_atTop⟩

theorem Approach.mix (h : Approach c bound P ok s J M X) (h' : Approach c bound P ok s J' M' X') :
    Approach c bound P ok s (inter J J') (inter M M') (inter X X') := by
  refine ⟨inter_tendsto h.late h'.late, inter_all (fun i => ?_) (fun i => ?_), ?_⟩
  · simp only [inter_even]; exact h.good i
  · simp only [inter_odd]; exact h'.good i
  · refine (inter_tendsto h.near h'.near).congr (inter_all (fun i => ?_) (fun i => ?_))
    · simp only [inter_even]
    · simp only [inter_odd]

theorem alike_mix {Q Q' : ℕ → ℝ} (h : ∀ i j, SameKind c (Q i) (M i) (X i) (Q j) (M j) (X j))
    (h' : ∀ i, SameKind c (Q i) (M i) (X i) (Q' i) (M' i) (X' i)) (i j : ℕ) :
    SameKind c (inter Q Q' i) (inter M M' i) (inter X X' i) (inter Q Q' j) (inter M M' j) (inter X X' j) := by
  have key : ∀ i, SameKind c (Q 0) (M 0) (X 0) (inter Q Q' i) (inter M M' i) (inter X X' i) :=
    inter_all (fun i => by simp only [inter_even]; exact h 0 i) fun i => by simp only [inter_odd]; exact (h 0 i).trans (h' i)
  exact (key i).symm.trans (key j)

end CriticalFK.P1893
