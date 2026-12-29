import CriticalFK.P1973Tree

/-! P1973: the tapes of one map with the asked tree are exactly the tapes in the box. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1973
open I01 S03 S08 S48 P490 P656 P659 F14 P952 P1595
open P1302 (CallerCode codeOf stepCaller targetIndex)
open P1920 (slotsOf)

variable {k : ℕ} {y : ST1.Sample (ST4.size k)} {u : Seeds}
variable {A : Finset (List ℕ)} {En : List ℕ → List ℕ} {L : List ℕ → ℕ} {src tgt φ : List ℕ → Bool}
  {o : List ℕ → CallerCode} {π : List ℕ → List ℕ} {β : List ℕ → List ℕ}
variable {R : EmbeddedDisk (ST1.representative y.1)} {u₀ : Seeds} {d₀ : List ℕ → FanCaller (ST1.representative y.1)}

theorem birth_same {src' φ' : Bool} {d : FanCaller (ST1.representative y.1)} {D b} (hd : d = freshCaller (k:=k) (y,u₀) D b)
    (hf : φ' = true) (hs : src' = true → (freshCaller (k:=k) (y,u) D b).sourceIndex = d.sourceIndex) :
    Same y src' φ' u u₀ (freshCaller (k:=k) (y,u) D b) d := by
  cases h : src' with
  | true => exact .inl ((fresh_eq (v := u₀) ((hs h).trans (by rw [hd]))).trans hd.symm)
  | false => exact .inr ⟨hf, rfl, D, b, hd, rfl⟩

variable (S : Setup A En L src tgt φ o π β) (G : Good (k:=k) A En L src tgt o (y,u₀) R d₀)
  (hφ : ∀ a ∈ A, (d₀ a).fresh = φ a) (hπ : ∀ a ∈ A, φ a = true → slotsOf (k:=k) (y,u₀) (d₀ a) (π a).length = π a)
include S G hφ hπ

/-- A tape with the asked tree lies in the box. -/
theorem box_of {d : List ℕ → FanCaller (ST1.representative y.1)} (G' : Good (k:=k) A En L src tgt o (y,u) R d)
    (hφ' : ∀ a ∈ A, (d a).fresh = φ a) (hπ' : ∀ a ∈ A, φ a = true → slotsOf (k:=k) (y,u) (d a) (π a).length = π a) :
    ∀ a ∈ A, BoxAt y src φ o π d₀ u a := by
  have hsrc : ∀ a ∈ A, src a = true → φ a = true → (d a).sourceIndex = (d₀ a).sourceIndex := by
    intro a ha h1 h2
    have h3 := congrArg CallerCode.source ((G'.code a ha).trans (G.code a ha).symm)
    simpa [codeOf, h1, hφ a ha, hφ' a ha, h2] using h3
  have node : ∀ a ∈ A, Same y (src a) (φ a) u u₀ (d a) (d₀ a) → BoxAt y src φ o π d₀ u a := by
    intro a ha h
    refine ⟨fun h1 h2 => ?_, fun h1 => (list_iff S G hφ ha h h1).1 (hπ' a ha h1), ?_⟩
    · have h3 : d a = d₀ a := by
        rcases h with h | ⟨-, h, -⟩
        · exact h
        · rw [h1] at h; cases h
      have h4 := ((G'.shape a ha).1 ((hφ' a ha).trans h2)).1
      rw [h3, per_eq S G hφ ha] at h4
      exact (getD_cell (S.size a ha).1).1 h4.symm
    · rcases Nat.eq_zero_or_pos (L a) with h0 | h0
      · intro i p b _ hb
        rw [(S.size a ha).2, List.length_eq_zero_iff] at h0
        simp [h0] at hb
      · have h3 := same_loud S G hφ ha h (S.aim a ha h0)
        obtain ⟨hv, hl⟩ := G'.valid S.tree a ha
        have := coins_self (y := y) (v := u) hv hl (L a)
        rwa [← G'.steps ha, h3] at this
  suffices H : ∀ a, a ∈ A → Same y (src a) (φ a) u u₀ (d a) (d₀ a) ∧ BoxAt y src φ o π d₀ u (β a) from
    fun a ha => node a ha (H a ha).1
  intro a
  induction a using List.reverseRecOn with
  | nil =>
    intro ha
    have hf : φ [] = true := by rw [← hφ _ ha, G.root]; rfl
    have h : Same y (src []) (φ []) u u₀ (d []) (d₀ []) := by
      have := hsrc [] ha
      rw [G'.root] at this ⊢
      exact birth_same G.root hf fun h => this h hf
    exact ⟨h, by rw [S.self _ ha hf]; exact node _ ha h⟩
  | append_singleton a i ih =>
    intro ha
    have hpa := S.tree.parent ha
    obtain ⟨h1, h2⟩ := ih hpa
    have h0 : 0 < L a := (Nat.zero_le i).trans_lt (S.tree.few a hpa i ((S.tree.step a i).1 ha).2)
    have h3 := same_loud S G hφ hpa h1 (S.aim a hpa h0)
    have ht := trace_same S G hφ hπ hpa (h2.list (birth_at S G hφ a hpa).2.1) (node a hpa h1).coins
    obtain ⟨e, he, hc⟩ := child_same S G hφ hπ ha ht
    obtain ⟨e', he', hd'⟩ := G'.child a i ha
    rw [h3] at he' hd'
    obtain rfl := Option.some.inj (he.symm.trans he')
    have h : Same y (src (a ++ [i])) (φ (a ++ [i])) u u₀ (d (a ++ [i])) (d₀ (a ++ [i])) := by
      rcases hc with hc | ⟨hf, D, b, g1, g2⟩
      · exact .inl (hd'.trans hc)
      · have g3 := hsrc _ ha
        rw [hd'.trans g2] at g3 ⊢
        exact birth_same g1 hf fun h => g3 h hf
    refine ⟨h, ?_⟩
    cases hf : φ (a ++ [i]) with
    | true => rw [S.self _ ha hf]; exact node _ ha h
    | false => rw [S.up a i ha hf]; exact h2

/-- A tape in the box has the asked tree. -/
theorem of_box (hb : ∀ a ∈ A, BoxAt y src φ o π d₀ u a) : ∀ a ∈ A, ∃ d,
    stepCaller (k:=k) (y,u) (freshCaller (k:=k) (y,u) R true) a = some d ∧
      NodeOk y (L a) (En a) (src a) (tgt a) (φ a) (o a) (π a) u d := by
  have hl : ∀ a ∈ A, ∀ j (h : j < (π (β a)).length), u (2, (d₀ (β a)).disk.key, j) ∈ cell (o (β a)).size (π (β a))[j] := fun a ha =>
    (hb _ (birth_at S G hφ a ha).1).list (birth_at S G hφ a ha).2.1
  have hs : ∀ a ∈ A, ∀ D b, d₀ a = freshCaller (k:=k) (y,u₀) D b → φ a = true → src a = true →
      (freshCaller (k:=k) (y,u) D b).sourceIndex = (d₀ a).sourceIndex := by
    intro a ha D b h1 h2 h3
    have h4 := (hb a ha).source h3 h2
    have h5 := per_eq S G hφ ha
    refine Eq.trans ?_ ((getD_cell (S.size a ha).1).2 h4)
    rw [← h5, h1]; rfl
  suffices H : ∀ a, a ∈ A → ∃ d, stepCaller (k:=k) (y,u) (freshCaller (k:=k) (y,u) R true) a = some d ∧
      Same y (src a) (φ a) u u₀ d (d₀ a) by
    intro a ha
    obtain ⟨d, h1, h2⟩ := H a ha
    exact ⟨d, h1, node_ok S G hφ hπ ha h2 (hl a ha) (hb a ha).coins⟩
  intro a
  induction a using List.reverseRecOn with
  | nil =>
    intro ha
    have hf : φ [] = true := by rw [← hφ _ ha, G.root]; rfl
    exact ⟨_, rfl, birth_same G.root hf fun h => hs _ ha _ _ G.root hf h⟩
  | append_singleton a i ih =>
    intro ha
    have hpa := S.tree.parent ha
    obtain ⟨d, h1, h2⟩ := ih hpa
    have h0 : 0 < L a := (Nat.zero_le i).trans_lt (S.tree.few a hpa i ((S.tree.step a i).1 ha).2)
    obtain rfl := same_loud S G hφ hpa h2 (S.aim a hpa h0)
    obtain ⟨e, he, hc⟩ := child_same S G hφ hπ ha (trace_same S G hφ hπ hpa (hl a hpa) (hb a hpa).coins)
    refine ⟨detachedCaller (k:=k) (y,u) (d₀ a) e, by rw [stepCaller_append, h1, Option.bind_some, he, Option.map_some], ?_⟩
    rcases hc with hc | ⟨hf, D, b, g1, g2⟩
    · exact .inl hc
    · rw [g2]; exact birth_same g1 hf fun h => hs _ ha _ _ g1 hf h

end CriticalFK.P1973
