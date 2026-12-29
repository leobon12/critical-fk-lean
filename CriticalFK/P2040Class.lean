import CriticalFK.P2040Meet

/-! P2040, part 6: **finitely many classes**. All copies together have finitely many states at reference times (`states_finite`): the list of the pasts and pictures is Gap 7, and for each picture there are
finitely many ways to hang together outside (`ways_finite`, with Gap 3). So the copies fall into finitely many classes with equal lists of states (`classes`). -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2040
open CriticalFK.I01
open K13 (Data)
open P1552
open P598 (Inside)

section one
variable {O₁ O₂ X : Window} {w : Full} {V : Visits} {n j : ℕ} {a : ℝ≥0}

/-- The large loops of a list are finitely many. -/
theorem list_finite (L : LoopFacts w V) (hn : Visited V n) (h12 : Inside O₁ O₂) (𝒮 : Set (Set Sph)) : {A | A ∈ bigs O₁ O₂ w.2 n ∧ A ∩ onSphere X ∈ 𝒮}.Finite :=
  (L.few n hn O₁ O₂ h12).subset fun _ h => h.1

theorem rest_open (L : LoopFacts w V) (K : CutFacts w V) (hn : Visited V n) (h12 : Inside O₁ O₂) (ha : (a : ℝ≥0∞) < life w.2 n j) (𝒮 : Set (Set Sph)) :
    IsOpen (rest O₁ O₂ X w.2 n j a 𝒮) :=
  (K.isOpen n hn j a ha).sdiff ((list_finite L hn h12 𝒮).isClosed_biUnion fun _ _ => isClosed_closure)

/-- The picture of what is left. -/
theorem rest_picture {𝒮 : Set (Set Sph)} (h𝒮 : 𝒮 ⊆ (· ∩ onSphere X) '' bigs O₁ O₂ w.2 n) {C : Set Sph} : rest O₁ O₂ X w.2 n j a 𝒮 ∩ (onSphere X \ C) =
    ((info O₁ O₂ X w.2 n j a).1 \ (info O₁ O₂ X w.2 n j a).2.1) \ ((⋃ B ∈ 𝒮, closure B) ∪ C) := by
  have tr : ∀ {A : Set Sph} {z}, z ∈ onSphere X → (z ∈ closure (A ∩ onSphere X) ↔ z ∈ closure A) := fun {A z} hz =>
    closure_same (open_on X) (by rw [inter_assoc, inter_self]) hz
  ext z
  simp only [rest, free, info, mem_inter_iff, Set.mem_sdiff, mem_iUnion, exists_prop, not_and, not_exists, mem_union, not_or, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
    refine ⟨⟨⟨h1, h4⟩, fun h => absurd h h2⟩, fun B hB hz => ?_, h5⟩
    obtain ⟨A, hA, rfl⟩ := h𝒮 hB
    exact h3 A ⟨hA, hB⟩ ((tr h4).1 hz)
  · rintro ⟨⟨⟨h1, h4⟩, h2⟩, h3, h5⟩
    exact ⟨⟨⟨h1, fun h => h2 h h4⟩, fun A hA hz => h3 _ hA.2 ((tr h4).2 hz)⟩, h4, h5⟩

/-- Only the pictures of large loops count. -/
theorem rest_cap (𝒮 : Set (Set Sph)) : rest O₁ O₂ X w.2 n j a 𝒮 = rest O₁ O₂ X w.2 n j a (𝒮 ∩ (info O₁ O₂ X w.2 n j a).2.2) := by
  have e : {A | A ∈ bigs O₁ O₂ w.2 n ∧ A ∩ onSphere X ∈ 𝒮} = {A | A ∈ bigs O₁ O₂ w.2 n ∧ A ∩ onSphere X ∈ 𝒮 ∩ (info O₁ O₂ X w.2 n j a).2.2} := by
    ext A
    exact ⟨fun h => ⟨h.1, h.2, A, h.1, rfl⟩, fun h => ⟨h.1, h.2.1⟩⟩
  unfold rest
  rw [e]
end one

section all
variable {M : Set Sph} {P O₁ O₂ O₃ O X W : Window} {ω : ℕ → Full}

/-- For one picture there are finitely many ways to hang together outside. -/
theorem ways_of_info (c : Wins P O₁ O₂ O₃ O X W) (hW : closure (onSphere W) ⊆ onSphere X) (i : Set Sph × Set Sph × Set (Set Sph)) :
    {f | ∃ (w : Full) (V : Visits) (n j : ℕ) (a : ℝ≥0), LoopFacts w V ∧ CutFacts w V ∧ TameFacts w V ∧ Visited V n ∧ (a : ℝ≥0∞) < life w.2 n j ∧
      info O₁ O₂ X w.2 n j a = i ∧ f = ways O₁ O₂ O₃ O X W w.2 n j a}.Finite := by
  rcases Set.eq_empty_or_nonempty {f | ∃ (w : Full) (V : Visits) (n j : ℕ) (a : ℝ≥0), LoopFacts w V ∧ CutFacts w V ∧ TameFacts w V ∧ Visited V n ∧ (a : ℝ≥0∞) < life w.2 n j ∧
      info O₁ O₂ X w.2 n j a = i ∧ f = ways O₁ O₂ O₃ O X W w.2 n j a} with h0 | ⟨-, w₀, V₀, n₀, j₀, a₀, L₀, -, -, hn₀, -, hi₀, -⟩
  · rw [h0]; exact finite_empty
  have hB : i.2.2.Finite := by rw [← hi₀]; exact (L₀.few n₀ hn₀ O₁ O₂ c.h2).image _
  have fI : Finite {𝒮 : Set (Set Sph) // 𝒮 ⊆ i.2.2} := hB.finite_subsets.to_subtype
  let Y : Set Sph := (onSphere O ∪ onSphere W) \ closure (onSphere O₃)
  let N : Set Sph := onSphere X \ closure (onSphere O₂)
  let K : Set Sph := closure (onSphere O ∪ onSphere W) \ onSphere O₃
  have hK : IsCompact K := (isClosed_closure.sdiff (open_on O₃)).isCompact
  have hKN : K ⊆ N := fun z hz => ⟨by
    have h := hz.1; rw [closure_union] at h
    exact h.elim (fun h => closure_on c.h5 h) fun h => hW h, fun h => hz.2 (closure_on c.h3 h)⟩
  have hYK : Y ⊆ K := fun z hz => ⟨subset_closure hz.1, fun h => hz.2 (subset_closure h)⟩
  let R : {𝒮 : Set (Set Sph) // 𝒮 ⊆ i.2.2} → Set (Set (Sph × Sph)) := fun 𝒮 =>
    {R | ∃ Ω : Set Sph, IsOpen Ω ∧ Tame Ω ∧ Ω ∩ N = (i.1 \ i.2.1) \ ((⋃ B ∈ 𝒮.1, closure B) ∪ closure (onSphere O₂)) ∧ R = Way Y (Ω \ closure (onSphere O₂))}
  have fR : ∀ 𝒮, (R 𝒮).Finite := fun 𝒮 => ways_finite _ N K _ Y ((open_on X).sdiff isClosed_closure) hK hKN hYK disjoint_sdiff_left isClosed_closure
  refine ((Set.Finite.pi' fR).image fun g 𝒮 => g ⟨𝒮 ∩ i.2.2, inter_subset_right⟩).subset ?_
  rintro f ⟨w, V, n, j, a, L, C, T, hn, ha, hi, rfl⟩
  refine ⟨fun 𝒮 => ways O₁ O₂ O₃ O X W w.2 n j a 𝒮.1, fun 𝒮 => ?_, ?_⟩
  · have h : 𝒮.1 ⊆ (info O₁ O₂ X w.2 n j a).2.2 := hi ▸ 𝒮.2
    have hp := rest_picture (j := j) (a := a) (C := closure (onSphere O₂)) h
    rw [hi] at hp
    exact ⟨rest O₁ O₂ X w.2 n j a 𝒮.1, rest_open L C hn c.h2 ha _, T n hn j a ha _ (list_finite L hn c.h2 _) fun A hA => hA.1.1, hp, rfl⟩
  · funext 𝒮
    change Way _ (rest O₁ O₂ X w.2 n j a (𝒮 ∩ i.2.2) \ _) = Way _ (rest O₁ O₂ X w.2 n j a 𝒮 \ _)
    rw [rest_cap 𝒮, hi]

/-- **All copies together have finitely many states.** -/
theorem states_finite (c : Wins P O₁ O₂ O₃ O X W) (hW : closure (onSphere W) ⊆ onSphere X) (hM : M.Finite) (hMO : M ⊆ onSphere O) (hL : Listed P O₁ O₂ O X ω)
    (h : ∀ s V, Tour (ω s) V → LoopFacts (ω s) V ∧ CutFacts (ω s) V ∧ TameFacts (ω s) V) :
    {q | ∃ s V, Tour (ω s) V ∧ q ∈ states M P O₁ O₂ O₃ O X W (ω s) V}.Finite := by
  refine ((hL M hM hMO).biUnion fun p _ => (ways_of_info (P := P) (O₁ := O₁) (O₂ := O₂) (O₃ := O₃) (O := O) (X := X) (W := W) c hW p.2).image fun f => ((p.1, p.2, f) : State)).subset ?_
  rintro q ⟨s, V, hV, n, j, a, hn, hr, rfl⟩
  obtain ⟨h1, h2, h3⟩ := h s V hV
  exact mem_iUnion₂.2 ⟨_, ⟨s, V, n, j, a, hV, hn, hr, rfl⟩, _, ⟨ω s, V, n, j, a, h1, h2, h3, hn, hr.1, rfl, rfl⟩, rfl⟩

/-- Finitely many values give finitely many classes. -/
theorem classes_of {A B : Type} {ω : ℕ → A} (f : A → Set B) {Q : Set B} (hQ : Q.Finite) (h : ∀ s, f (ω s) ⊆ Q) : Classes (fun x y => f x = f y) ω := by
  have : Finite {S : Set B // S ⊆ Q} := hQ.finite_subsets.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin {S : Set B // S ⊆ Q}
  exact ⟨m, fun s => e ⟨f (ω s), h s⟩, fun s t hst => congrArg Subtype.val (e.injective hst)⟩

/-- **The classes.** -/
theorem classes (c : Wins P O₁ O₂ O₃ O X W) (hW : closure (onSphere W) ⊆ onSphere X) (hM : M.Finite) (hM1 : M ⊆ onSphere O₁) (hMP : Disjoint M (onSphere P))
    (hq : ∀ s V, Tour (ω s) V → Marked M P O₁ (ω s) V) (hL : Listed P O₁ O₂ O X ω) (hu : ∀ s V V', Tour (ω s) V → Tour (ω s) V' → V = V')
    (hS : ∀ s V, Tour (ω s) V → Good (ω s) V → Sound (ω s) V) (hF : ∀ s V, Tour (ω s) V → LoopFacts (ω s) V ∧ CutFacts (ω s) V ∧ TameFacts (ω s) V)
    (hT : Classes (fun w w' => ∀ V V', Tour w V → Tour w' V' → SameLoops O₁ O X w V w' V') ω) :
    Classes (fun w w' => ∀ V V', Tour w V → Tour w' V' → Good w V → Good w' V' → Jumps W P O w V w' V') ω := by
  obtain ⟨m, d, hd⟩ := hT.and (classes_of (ω := ω) (fun w => {q | ∃ V, Tour w V ∧ q ∈ states M P O₁ O₂ O₃ O X W w V})
    (states_finite c hW hM (hM1.trans c.o1) hL hF) fun s q ⟨V, hV, hq⟩ => ⟨s, V, hV, hq⟩)
  have one : ∀ s V, Tour (ω s) V → {q | ∃ V, Tour (ω s) V ∧ q ∈ states M P O₁ O₂ O₃ O X W (ω s) V} = states M P O₁ O₂ O₃ O X W (ω s) V := fun s V hV => by
    ext q
    exact ⟨fun ⟨V', h1, h2⟩ => hu s V V' hV h1 ▸ h2, fun h => ⟨V, hV, h⟩⟩
  refine ⟨m, d, fun s t e V V' hV hV' hG hG' => Both.jumps (M := M) (O₁ := O₁) (O₂ := O₂) (O₃ := O₃) (X := X)
    ⟨c, hM, hM1, hMP, hS s V hV hG, hS t V' hV' hG', hq s V hV, hq t V' hV', (hd s t e).1 V V' hV hV', (hd t s e.symm).1 V' V hV' hV, ?_⟩⟩
  rw [← one s V hV, ← one t V' hV']
  exact (hd s t e).2

end all
end CriticalFK.P2040
#print axioms CriticalFK.P2040.classes
