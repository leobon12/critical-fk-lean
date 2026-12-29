import CriticalFK.P1649All

/-! P1649: lists of labels whose ends are marked and on which places of marked labels settle (`Good`), and the three shapes of interfaces. -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace CriticalFK.P1649
open I01 S08 P965 P873 P1514

variable {X : ℕ → PalmSample} {P : ℕ → ℝ} {h : ℕ} {m : MosaicMarks} {N : Set S12.Address} {n : S12.Address} {t : MosaicTime} {v v' : ℕ → ℕ}

/-- What is needed of an interface along the stages. -/
structure Good (X : ℕ → PalmSample) (P : ℕ → ℝ) (h : ℕ) (m : MosaicMarks) (N : Set S12.Address) (I : ℕ → List ℕ) : Prop where
  nodup : ∀ᶠ j in atTop, (I j).Nodup
  mem : ∀ v, Tame X P h m N v → Settles fun j => v j ∈ I j
  ord : ∀ v v', Tame X P h m N v → Tame X P h m N v' → Settles fun j => Before (I j) (v j) (v' j)
  ends : ∀ b, (∀ᶠ j in atTop, endOf (I j) b = none) ∨ ∃ v, Tame X P h m N v ∧ ∀ᶠ j in atTop, endOf (I j) b = some (v j)

theorem Good.congr {I J : ℕ → List ℕ} (H : Good X P h m N I) (e : ∀ᶠ j in atTop, J j = I j) : Good X P h m N J :=
  ⟨(H.nodup.and e).mono fun j h => by rw [h.2]; exact h.1, fun v hv => (H.mem v hv).congr (e.mono fun j h => by rw [h]),
    fun v v' hv hv' => (H.ord v v' hv hv').congr (e.mono fun j h => by rw [h]), fun b => (H.ends b).imp
      (fun h => (h.and e).mono fun j h => by rw [h.2]; exact h.1) fun ⟨v, hv, h⟩ => ⟨v, hv, (h.and e).mono fun j h => by rw [h.2]; exact h.1⟩⟩

theorem Good.nil : Good X P h m N fun _ => [] :=
  ⟨.of_forall fun _ => List.nodup_nil, fun _ _ => .inr (.of_forall fun _ => by simp), fun _ _ _ _ => .inr (.of_forall fun _ => by simp [Before]),
    fun b => .inl (.of_forall fun _ => by cases b <;> rfl)⟩

/-- A list given by its entries `f A, f (A+1), ..., f (B-1)`, for integers `A`, `B`. -/
def run (f : ℤ → ℕ) (A B : ℤ) : List ℕ := (List.range (B - A).toNat).map fun k : ℕ => f (A + k)

theorem mem_run {f : ℤ → ℕ} {A B : ℤ} {w : ℕ} : w ∈ run f A B ↔ ∃ y, A ≤ y ∧ y < B ∧ f y = w := by
  simp only [run, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, h1, h2⟩; exact ⟨A + k, by omega, by omega, h2⟩
  · rintro ⟨y, h1, h2, h3⟩; exact ⟨(y - A).toNat, by omega, by rw [show A + ((y - A).toNat : ℤ) = y by omega]; exact h3⟩

theorem run_nodup {f : ℤ → ℕ} {A B : ℤ} (hf : ∀ y y', A ≤ y → y < B → A ≤ y' → y' < B → f y = f y' → y = y') : (run f A B).Nodup :=
  List.Nodup.map_on (fun a ha b hb e => by
    have := hf _ _ (by omega) (by have := List.mem_range.1 ha; omega) (by omega) (by have := List.mem_range.1 hb; omega) e; omega) List.nodup_range

theorem run_before {f : ℤ → ℕ} {A B : ℤ} (hf : ∀ y y', A ≤ y → y < B → A ≤ y' → y' < B → f y = f y' → y = y') {w w' : ℕ} :
    Before (run f A B) w w' ↔ ∃ y y', A ≤ y ∧ y < B ∧ A ≤ y' ∧ y' < B ∧ y < y' ∧ f y = w ∧ f y' = w' := by
  have hn := run_nodup hf
  have key : ∀ y, A ≤ y → y < B → (run f A B).idxOf (f y) = (y - A).toNat := by
    intro y h1 h2
    have h3 : (y - A).toNat < (run f A B).length := by simp [run]; omega
    have h4 : (run f A B)[(y - A).toNat] = f y := by simp only [run, List.getElem_map, List.getElem_range]; congr 1; omega
    rw [← h4]; exact hn.idxOf_getElem _ h3
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨y, a1, a2, rfl⟩ := mem_run.1 h1
    obtain ⟨y', b1, b2, rfl⟩ := mem_run.1 h2
    rw [key y a1 a2, key y' b1 b2] at h3
    exact ⟨y, y', a1, a2, b1, b2, by omega, rfl, rfl⟩
  · rintro ⟨y, y', a1, a2, b1, b2, h3, rfl, rfl⟩
    refine ⟨mem_run.2 ⟨y, a1, a2, rfl⟩, mem_run.2 ⟨y', b1, b2, rfl⟩, ?_⟩
    rw [key y a1 a2, key y' b1 b2]; omega

theorem run_first {f : ℤ → ℕ} {A B : ℤ} : (run f A B).head? = if A < B then some (f A) else none := by
  split_ifs with h
  · obtain ⟨k, hk⟩ : ∃ k, (B - A).toNat = k + 1 := ⟨(B - A).toNat - 1, by omega⟩
    simp [run, hk, List.range_succ_eq_map]
  · simp [run, show (B - A).toNat = 0 by omega]

theorem run_last {f : ℤ → ℕ} {A B : ℤ} : (run f A B).getLast? = if A < B then some (f (B - 1)) else none := by
  split_ifs with h
  · obtain ⟨k, hk⟩ : ∃ k, (B - A).toNat = k + 1 := ⟨(B - A).toNat - 1, by omega⟩
    rw [run, hk, List.range_succ, List.map_append, List.map_singleton, List.getLast?_append]
    simp; congr 1; omega
  · simp [run, show (B - A).toNat = 0 by omega]

theorem Good.reverse {I : ℕ → List ℕ} (H : Good X P h m N I) : Good X P h m N fun j => (I j).reverse := by
  refine ⟨H.nodup.mono fun _ h => List.nodup_reverse.2 h, fun v hv => (H.mem v hv).congr (.of_forall fun _ => List.mem_reverse),
    fun v v' hv hv' => (H.ord v' v hv' hv).congr (H.nodup.mono fun j hn => ?_), fun b => (H.ends (!b)).imp (fun h => h.mono fun j h => ?_)
      fun ⟨v, hv, h⟩ => ⟨v, hv, h.mono fun j h => ?_⟩⟩
  · have key : ∀ {w}, w ∈ I j → (I j).reverse.idxOf w + (I j).idxOf w + 1 = (I j).length := by
      intro w hw
      have h1 := List.idxOf_lt_length_iff.2 hw
      have h2 : (I j).reverse[(I j).length - 1 - (I j).idxOf w]'(by rw [List.length_reverse]; omega) = w := by
        rw [List.getElem_reverse]
        simp only [show (I j).length - 1 - ((I j).length - 1 - (I j).idxOf w) = (I j).idxOf w by omega]
        exact List.getElem_idxOf h1
      have h3 := (List.nodup_reverse.2 hn).idxOf_getElem ((I j).length - 1 - (I j).idxOf w) (by rw [List.length_reverse]; omega)
      rw [h2] at h3; omega
    simp only [Before, List.mem_reverse]
    constructor
    · rintro ⟨a, b, c⟩; exact ⟨b, a, by have := key a; have := key b; omega⟩
    · rintro ⟨b, a, c⟩; exact ⟨a, b, by have := key a; have := key b; omega⟩
  · cases b <;> simpa [endOf] using h
  · cases b <;> simpa [endOf] using h

/-- Explicit lists of marked labels. -/
theorem Good.single (C : Ctx X P h m N) (hv : Tame X P h m N v) : Good X P h m N fun j => [v j] := by
  refine ⟨.of_forall fun _ => List.nodup_singleton _, fun w hw => (hw.eq C hv).congr (.of_forall fun _ => List.mem_singleton),
    fun w w' _ _ => .inr (.of_forall fun j => ?_), fun b => .inr ⟨v, hv, .of_forall fun _ => by cases b <;> rfl⟩⟩
  rintro ⟨a, b, c⟩
  rw [List.mem_singleton.1 a, List.mem_singleton.1 b] at c; exact lt_irrefl _ c

theorem Good.pair (C : Ctx X P h m N) (hv : Tame X P h m N v) (hv' : Tame X P h m N v') (hne : ∀ᶠ j in atTop, v j ≠ v' j) :
    Good X P h m N fun j => [v j, v' j] := by
  refine ⟨hne.mono fun _ h => by simpa using h, fun w hw => ((hw.eq C hv).or (hw.eq C hv')).congr (.of_forall fun _ => by simp),
    fun w w' hw hw' => ((hw.eq C hv).and (hw'.eq C hv')).congr (hne.mono fun j h => ?_), fun b => ?_⟩
  · constructor
    · rintro ⟨a, b, c⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at a b
      rcases a with a | a <;> rcases b with b | b <;> rw [a, b] at c
      · exact absurd c (lt_irrefl _)
      · exact ⟨a, b⟩
      · simp [h] at c
      · exact absurd c (lt_irrefl _)
    · rintro ⟨a, b⟩
      rw [a, b]; simp [Before, h]
  · cases b
    · exact .inr ⟨v, hv, .of_forall fun _ => rfl⟩
    · exact .inr ⟨v', hv', .of_forall fun _ => rfl⟩

/-- Lists of the shape `run`. -/
theorem Good.of_run {f : ℕ → ℤ → ℕ} {A B : ℕ → ℤ} {R : ℤ → ℕ → ℕ → Prop} (hR : ∀ᶠ j in atTop, ∀ y, A j ≤ y → y < B j → ∀ w, f j y = w ↔ R y w j)
    (hi : ∀ᶠ j in atTop, ∀ y y' w, A j ≤ y → y < B j → A j ≤ y' → y' < B j → R y w j → R y' w j → y = y')
    (hmem : ∀ v, Tame X P h m N v → Settles fun j => ∃ y, A j ≤ y ∧ y < B j ∧ R y (v j) j)
    (hord : ∀ v v', Tame X P h m N v → Tame X P h m N v' → Settles fun j => ∃ y y', A j ≤ y ∧ y < B j ∧ A j ≤ y' ∧ y' < B j ∧ y < y' ∧ R y (v j) j ∧ R y' (v' j) j)
    (hAB : Settles fun j => A j < B j)
    (e1 : (∀ᶠ j in atTop, A j < B j) → ∃ v, Tame X P h m N v ∧ ∀ᶠ j in atTop, R (A j) (v j) j)
    (e2 : (∀ᶠ j in atTop, A j < B j) → ∃ v, Tame X P h m N v ∧ ∀ᶠ j in atTop, R (B j - 1) (v j) j) : Good X P h m N fun j => run (f j) (A j) (B j) := by
  have inj : ∀ᶠ j in atTop, ∀ y y', A j ≤ y → y < B j → A j ≤ y' → y' < B j → f j y = f j y' → y = y' := by
    filter_upwards [hR, hi] with j a b y y' h1 h2 h3 h4 e
    exact b y y' _ h1 h2 h3 h4 ((a y h1 h2 _).1 rfl) ((a y' h3 h4 _).1 e.symm)
  refine ⟨inj.mono fun j h => run_nodup h, fun v hv => (hmem v hv).congr (hR.mono fun j a => ?_), fun v v' hv hv' => (hord v v' hv hv').congr ((hR.and inj).mono fun j ⟨a, b⟩ => ?_), fun b => ?_⟩
  · rw [mem_run]
    exact ⟨fun ⟨y, h1, h2, h3⟩ => ⟨y, h1, h2, (a y h1 h2 _).1 h3⟩, fun ⟨y, h1, h2, h3⟩ => ⟨y, h1, h2, (a y h1 h2 _).2 h3⟩⟩
  · rw [run_before b]
    exact ⟨fun ⟨y, y', h1, h2, h3, h4, h5, h6, h7⟩ => ⟨y, y', h1, h2, h3, h4, h5, (a y h1 h2 _).1 h6, (a y' h3 h4 _).1 h7⟩,
      fun ⟨y, y', h1, h2, h3, h4, h5, h6, h7⟩ => ⟨y, y', h1, h2, h3, h4, h5, (a y h1 h2 _).2 h6, (a y' h3 h4 _).2 h7⟩⟩
  · rcases hAB with q | q
    · cases b
      · obtain ⟨v, hv, e⟩ := e1 q
        refine .inr ⟨v, hv, (e.and (q.and hR)).mono fun j ⟨e, q, a⟩ => ?_⟩
        exact run_first.trans ((ite_eq_left q).trans (congrArg some ((a _ le_rfl q _).2 e)))
      · obtain ⟨v, hv, e⟩ := e2 q
        refine .inr ⟨v, hv, (e.and (q.and hR)).mono fun j ⟨e, q, a⟩ => ?_⟩
        exact run_last.trans ((ite_eq_left q).trans (congrArg some ((a _ (by dsimp only at q; omega) (by omega) _).2 e)))
    · refine .inl (q.mono fun j q => ?_)
      cases b
      · exact run_first.trans (ite_eq_right q)
      · exact run_last.trans (ite_eq_right q)

end CriticalFK.P1649
