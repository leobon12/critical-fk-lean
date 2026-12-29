import CriticalFK.P1799Node

/-! P1799: the tree of charts with ways (`P1629.Gap3`, both inductions). In a small disk only bridges are cut, until every way has reached its depth;
in a large disk the slices of the rings start new ways. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal
namespace CriticalFK.P1799
open I01 P873 P865 P1629
open P872 (Cut InteriorSeeds ringBlock)

abbrev WayData := (ℕ → S12.Address) × ℕ

/-- The rest of a way after one step. -/
def shift (q : WayData) : WayData := (fun k => q.1 (k + 1), q.2 - 1)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω}

theorem Way.shift {a : S12.Address} {q : WayData} (h : Way p ω a q) {i : ℕ} (hi : q.1 1 = child a i) : Way p ω (child a i) (shift q) :=
  ⟨hi, fun k => h.present (k + 1), fun k => h.step (k + 1)⟩

/-- The charts below the caller `n`. Every way of the list `W` ends in a leaf, and every slice of a ring is caught by a leaf below the child of the ring. -/
structure Tree (p : PrimaryData Ω) (ω : Ω) (δ : ℝ) {B : ℕ} (F : Fin B → Set ST1.Sphere) (n : S12.Address) (W : List WayData) (L : List Named) : Prop where
  forest : Forest p ω δ n L
  grown : Grown (fun n κ κ' => ∀ᶠ j in atTop, SameCut (p.finite j ω) (p.scale j) n κ κ') n L
  ways : ∀ q ∈ W, ∃ k ≥ q.2, ∃ m, (m, leaf m) ∈ L ∧ Under n m ∧ Follows p ω m (q.1 k)
  rings : ∀ e ∈ L, ∀ (i : ℕ) (r : MosaicRequest), e.2.q[i]? = some r → isRing r = true → ∃ m s, (m, leaf m) ∈ L ∧ Under (child e.1 s) m ∧
    ∀ u, InteriorSeeds u → Catches p ω F (fun j => P875.sliceLabels (e.2.piece (p.finite j ω) (p.scale j) u i r) false) m

variable {δ : ℝ} {B : ℕ} {F : Fin B → Set ST1.Sphere}

/-- One chart and the trees of its children. -/
theorem Tree.node {n a : S12.Address} {κ κ' : ℚ} {D : ℕ} {cuts : List Cut} {num : ℕ → ℕ} (hC : Chart p ω n a κ κ' D cuts num)
    (hf : FineBlock p ω δ (keyedBlock (ownKeys n) n κ D cuts)) {W : List WayData} {W' : ℕ → List WayData} {L : ℕ → List Named}
    (hL : ∀ s ∈ kidLabels κ' cuts, Tree p ω δ F (child n s) (W' s) (L s))
    (hold : ∀ q ∈ W, ∃ s ∈ kidLabels κ' cuts, shift q ∈ W' s)
    (hnew : ∀ (i : ℕ) (r : MosaicRequest), (keyedBlock (ownKeys n) n κ D cuts).q[i]? = some r → isRing r = true → ∃ s ∈ kidLabels κ' cuts, ∃ q ∈ W' s,
      ∀ k ≥ q.2, ∀ m, Follows p ω m (q.1 k) → ∀ u, InteriorSeeds u →
        Catches p ω F (fun j => P875.sliceLabels ((keyedBlock (ownKeys n) n κ D cuts).piece (p.finite j ω) (p.scale j) u i r) false) m) :
    Tree p ω δ F n W (graft n (keyedBlock (ownKeys n) n κ D cuts) (kidLabels κ' cuts) L) where
  forest := Forest.graft (keyed_named ..) (keyed_marks ..) hf hC.chart fun s hs => (hL s hs).forest
  grown := .node hC.pos.1 hC.pos.2.1 hC.pos.2.2 hC.nodup hC.same fun s hs => (hL s hs).grown
  ways q hq := by
    obtain ⟨s, hs, h⟩ := hold q hq
    obtain ⟨k, hk, m, h1, h2, h3⟩ := (hL s hs).ways _ h
    have hk : k ≥ q.2 - 1 := hk
    exact ⟨k + 1, by omega, m, mem_graft.2 (.inr ⟨s, hs, h1⟩), .head ⟨s, rfl⟩ h2, h3⟩
  rings e he i r hr hring := by
    rcases mem_graft.1 he with rfl | ⟨s, hs, he⟩
    · obtain ⟨s, hs, q, hq, h⟩ := hnew i r hr hring
      obtain ⟨k, hk, m, h1, h2, h3⟩ := (hL s hs).ways _ hq
      exact ⟨m, s, mem_graft.2 (.inr ⟨s, hs, h1⟩), h2, h k hk m h3⟩
    · obtain ⟨m, t, h1, h2⟩ := (hL s hs).rings e he i r hr hring
      exact ⟨m, t, mem_graft.2 (.inr ⟨s, hs, h1⟩), h2⟩

/-- The ways which go through the child `s`. -/
def through (a : S12.Address) (W : List WayData) (i : ℕ) : List WayData := (W.filter fun q => q.1 1 = child a i).map shift

theorem mem_through {a : S12.Address} {W : List WayData} {i : ℕ} {q : WayData} : q ∈ through a W i ↔ ∃ q' ∈ W, q'.1 1 = child a i ∧ shift q' = q := by
  simp [through, and_assoc]

/-- The next steps of finitely many ways. -/
theorem next_steps {a : S12.Address} {W : List WayData} (hW : ∀ q ∈ W, Way p ω a q) : ∃ I : Finset ℕ,
    (∀ i ∈ I, Present p ω (child a i) ∧ Kid p ω false a i) ∧ ∀ q ∈ W, ∃ i ∈ I, q.1 1 = child a i := by
  have h : ∀ q ∈ W, ∃ i, q.1 1 = child a i ∧ Kid p ω false a i := fun q hq => by
    obtain ⟨i, h1, h2⟩ := (hW q hq).step 0
    rw [(hW q hq).zero] at h1 h2
    exact ⟨i, h1, h2⟩
  choose! f hf using h
  refine ⟨(W.map f).toFinset, fun i hi => ?_, fun q hq => ⟨f q, List.mem_toFinset.2 (List.mem_map_of_mem hq), (hf q hq).1⟩⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hi)
  exact ⟨(hf q hq).1 ▸ (hW q hq).present 1, (hf q hq).2⟩

/-- **(A) A small disk with ways.** -/
theorem tree_small (H : Sample p ω) (hB : BridgeSupply p ω) : ∀ (M : ℕ) (a n : S12.Address) (W : List WayData), Present p ω a → Follows p ω n a →
    (∀ᶠ j in atTop, Small δ (finitePrimaryCell p ω j a)) → (∀ q ∈ W, Way p ω a q ∧ q.2 ≤ M) → ∃ L, Tree p ω δ F n W L
  | 0, a, n, W, ha, hn, hs, hW => by
    obtain ⟨κ, κ', cuts, num, hC, -⟩ := hB a ha ∅ (by simp) n hn
    have hl : ∀ᶠ j in atTop, Live (p.finite j ω) n := by
      filter_upwards [hn, H.alive ha] with j j1 ⟨c, j2, j3⟩
      exact ⟨c, j1.trans j2, j3⟩
    have hg : Grown (fun n κ κ' => ∀ᶠ j in atTop, SameCut (p.finite j ω) (p.scale j) n κ κ') n [(n, leaf n)] := by
      have h := Grown.node (Q := fun n κ κ' => ∀ᶠ j in atTop, SameCut (p.finite j ω) (p.scale j) n κ κ') (D := 1) (cuts := []) (B := fun _ => [])
        hC.pos.1 hC.pos.2.1 one_pos (by simp) hC.same (by simp [kidLabels])
      have e : graft n (keyedBlock (ownKeys n) n κ 1 []) (kidLabels κ' []) (fun _ => []) = [(n, leaf n)] := by
        simp [graft, keyedBlock, schedule, ranks, leaf]
      rwa [e] at h
    refine ⟨_, leaf_forest H.scale0 hn hl hs, hg, fun q hq => ⟨0, (hW q hq).2, n, by simp, .refl, (hW q hq).1.zero ▸ hn⟩, fun e he i r hr hring => ?_⟩
    rw [List.mem_singleton] at he
    subst he
    obtain ⟨-, rfl⟩ := leaf_get hr
    simp [isRing] at hring
  | M + 1, a, n, W, ha, hn, hs, hW => by
    obtain ⟨I, hI, hIW⟩ := next_steps fun q hq => (hW q hq).1
    obtain ⟨κ, κ', cuts, num, hC, hcuts, hkeep⟩ := hB a ha I hI n hn
    have hrec : ∀ s ∈ kidLabels κ' cuts, ∃ L, Tree p ω δ F (child n s) (through a W (num s)) L := by
      intro s hs'
      obtain ⟨h1, h2⟩ := hC.kids s hs'
      obtain ⟨_, f, ρ, -, rfl⟩ := kid_label hs'
      refine tree_small H hB M _ _ _ h1 h2 (Kid.small (Chart_kid H hn hC ha hs') hs) fun q hq => ?_
      obtain ⟨q', q1, q2, rfl⟩ := mem_through.1 hq
      have := (hW q' q1).2
      exact ⟨(hW q' q1).1.shift q2, show q'.2 - 1 ≤ M by omega⟩
    choose! L hL using hrec
    refine ⟨_, Tree.node hC (bridge_fine hn hcuts hs ((alive_trace H ha).mono fun _ ⟨c, h, _⟩ => ⟨c, h⟩)) hL (fun q hq => ?_) fun i r hr hring => ?_⟩
    · obtain ⟨i, hi, h1⟩ := hIW q hq
      obtain ⟨s, hs', rfl⟩ := hkeep i hi
      exact ⟨s, hs', mem_through.2 ⟨q, hq, h1, rfl⟩⟩
    · obtain ⟨ρ, k, θ, h1, -⟩ := schedule_chunk cuts .start 0 0 i r hr hring
      obtain ⟨_, h⟩ := hcuts _ h1
      cases h

/-- **(B) Any disk with ways.** -/
theorem tree_any (H : Sample p ω) (hδ : 0 < δ) (hN : NodeSupply p ω) (hB : BridgeSupply p ω) (hP : PathSupply p ω) (hQ : CoreSupply p ω)
    (hF : ∀ a, IsClosed (F a)) {T : Finset S12.Address} (hT : ∀ a, Present p ω a → a ∉ T → ∀ᶠ j in atTop, Small δ (finitePrimaryCell p ω j a)) :
    ∀ (k : ℕ) (a n : S12.Address) (W : List WayData), T.sup List.length < a.length + k → Present p ω a → Follows p ω n a →
      (∀ q ∈ W, Way p ω a q) → ∃ L, Tree p ω δ F n W L := by
  have small : ∀ (a n : S12.Address) (W : List WayData), a ∉ T → Present p ω a → Follows p ω n a → (∀ q ∈ W, Way p ω a q) → ∃ L, Tree p ω δ F n W L :=
    fun a n W haT ha hn hW => tree_small H hB ((W.map Prod.snd).toFinset.sup id) a n W ha hn (hT a ha haT) fun q hq =>
      ⟨hW q hq, Finset.le_sup (f := id) (List.mem_toFinset.2 (List.mem_map_of_mem hq))⟩
  intro k
  induction k with
  | zero => exact fun a n W hk => small a n W fun haT => absurd (Finset.le_sup (f := List.length) haT) (not_le.2 hk)
  | succ k ih =>
    intro a n W hk ha hn hW
    by_cases haT : a ∈ T
    swap
    · exact small a n W haT ha hn hW
    obtain ⟨I, hI, hIW⟩ := next_steps hW
    obtain ⟨κ, κ', D, cuts, num, hC, hfine, hkeep⟩ := hN δ hδ a ha I n hn
    set b := keyedBlock (ownKeys n) n κ D cuts with hb
    -- one new way for every slice
    have hnew : ∀ i : ℕ, ∃ (s : ℕ) (q : WayData), ∀ r, b.q[i]? = some r → isRing r = true → s ∈ kidLabels κ' cuts ∧ Way p ω (child a (num s)) q ∧
        ∀ k ≥ q.2, ∀ m, Follows p ω m (q.1 k) → ∀ u, InteriorSeeds u →
          Catches p ω F (fun j => P875.sliceLabels (b.piece (p.finite j ω) (p.scale j) u i r) false) m := by
      intro i
      by_cases h : ∃ r, b.q[i]? = some r ∧ isRing r = true
      · obtain ⟨r, h1, h2⟩ := h
        obtain ⟨s, hs, q, q1, q2⟩ := slice_way H hP hQ hF hn ha hC h1 h2
        refine ⟨s, q, fun r' h1' _ => ?_⟩
        cases h1.symm.trans h1'
        exact ⟨hs, q1, q2⟩
      · exact ⟨0, (fun _ => [], 0), fun r h1 h2 => absurd ⟨r, h1, h2⟩ h⟩
    choose σ w hw using hnew
    let W' : ℕ → List WayData := fun s => through a W (num s) ++
      ((List.range b.q.length).filter fun i => σ i = s ∧ ∃ r, b.q[i]? = some r ∧ isRing r = true).map w
    have hrec : ∀ s ∈ kidLabels κ' cuts, ∃ L, Tree p ω δ F (child n s) (W' s) L := by
      intro s hs
      obtain ⟨h1, h2⟩ := hC.kids s hs
      refine ih _ _ _ (by rw [child_length]; omega) h1 h2 fun q hq => ?_
      rcases List.mem_append.1 hq with hq | hq
      · obtain ⟨q', q1, q2, rfl⟩ := mem_through.1 hq
        exact (hW q' q1).shift q2
      · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
        obtain ⟨rfl, r, h3, h4⟩ := of_decide_eq_true (List.mem_filter.1 hi).2
        exact (hw i r h3 h4).2.1
    choose! L hL using hrec
    refine ⟨_, Tree.node hC hfine hL (fun q hq => ?_) fun i r hr hring => ?_⟩
    · obtain ⟨i, hi, h1⟩ := hIW q hq
      obtain ⟨s, hs, rfl⟩ := hkeep i hi (hI i hi).1
      exact ⟨s, hs, List.mem_append_left _ (mem_through.2 ⟨q, hq, h1, rfl⟩)⟩
    · obtain ⟨h1, -, h3⟩ := hw i r hr hring
      exact ⟨σ i, h1, w i, List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2
        ⟨List.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1, decide_eq_true ⟨rfl, r, hr, hring⟩⟩)), h3⟩

end CriticalFK.P1799
#print axioms CriticalFK.P1799.tree_any
