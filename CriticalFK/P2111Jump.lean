import CriticalFK.P2111Cores
import CriticalFK.P2111Rise
import CriticalFK.P2066Names

/-! P2111, part 4 (one good sample): which child of the tree a designated jump of an ARBITRARY list of requests cuts off, if one knows the limit of its disk (`jump_is`). Nothing is asked of the cutoff: a cutoff ε ≤ 0 selects one of the first
steps (`early`), long before any fixed child is born, and then the disk stays out of the cell of this child (`off_limit`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P2111
open I01 S03 S08 S48 P1587 P1761 P1153 P1374
open P594 (perimOf)
open P2036 (nd jmp)
open P1822 (Node limitCell)

/-- What is used of one sample. -/
structure Ok {Ω : Type} [MeasurableSpace Ω] (x : RawSurfaceData Ω) (ω : Ω) : Prop where
  fit : P1860.Fit x ω
  sound : Sound x ω
  both : Both x.primary ω

theorem ok_ae (h1 : CriticalFK.S48.TreeExists) (h3 : CriticalFK.S48.FanTheorem) (hC : CriticalFK.S02.T1_1) (h9 : CriticalFK.S08.P5_9) {Ω : Type} [MeasurableSpace Ω]
    {κ : SurfaceKind} {x : RawSurfaceData Ω} (hx : IsSurface κ x) : ∀ᵐ ω ∂x.primary.law, Ok x ω := by
  filter_upwards [P1860.fit_ae h1 h3 hx, P1473.sound_ae h1 h3 hC h9 hx, both_ae h1 h3 hx] with ω a1 a2 a3
  exact ⟨a1.1, a2, a3⟩

theorem sub_order {l₁ l₂ : List ℕ} (h : l₁.Sublist l₂) (h2 : l₂.Pairwise (· < ·)) {r ρ a b : ℕ} (ha : l₁[r]? = some a) (hb : l₂[ρ]? = some b) (hr : ρ < r) : b < a := by
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.1 h
  rw [hf r] at ha
  have h3 : ρ < f r := hr.trans_le (f.strictMono.le_apply)
  obtain ⟨h4, rfl⟩ := List.getElem?_eq_some_iff.1 ha
  obtain ⟨h5, rfl⟩ := List.getElem?_eq_some_iff.1 hb
  exact List.pairwise_iff_getElem.1 h2 _ _ _ _ h3

/-- A smaller cutoff selects more steps. -/
theorem jumps_sub (x : PalmSample) (a : S12.Address) {P : ℝ} (hP : 0 ≤ P) {κ κ' : ℚ} (h : κ' ≤ κ) (f : Bool) : (jumpIndices x a P κ f).Sublist (jumpIndices x a P κ' f) := by
  have h1 : (κ' : ℝ) * P ≤ κ * P := mul_le_mul_of_nonneg_right (by exact_mod_cast h) hP
  unfold jumpIndices
  refine List.monotone_filter_right _ fun i hi => ?_
  cases he : ((requestTrace x a)[i]?).map (fun e => e.step) with
  | none => simp [he] at hi
  | some s =>
    cases s <;> simp only [he, Bool.decide_and, Bool.and_eq_true, decide_eq_true_eq] at hi ⊢ <;> exact ⟨hi.1, h1.trans_lt hi.2⟩

theorem jumps_sorted (x : PalmSample) (a : S12.Address) (P : ℝ) (κ : ℚ) (f : Bool) : (jumpIndices x a P κ f).Pairwise (· < ·) := by
  unfold jumpIndices
  exact List.pairwise_lt_range.filter _

section sample
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

theorem tree_at (O : Ok x ω) (a : S12.Address) : (x.primary.limit ω).tree a = .inr (nd (surfaceInput x ω) a) := (P2066.facts_of O.fit).tree.node a

/-- Many jumps of one sign before a jump. -/
theorem many (O : Ok x ω) (a : S12.Address) (f : Bool) {τ : ℝ≥0} (h0 : G (path (nd (surfaceInput x ω) a)) τ ≠ 0) : ∀ N : ℕ, ∃ F : Finset ℝ≥0, F.card = N ∧
    ∀ σ ∈ F, σ < τ ∧ G (path (nd (surfaceInput x ω) a)) σ ≠ 0 ∧ decide (0 < G (path (nd (surfaceInput x ω) a)) σ) = f := by
  have F := P2066.facts_of O.fit
  have hτ : 0 < τ := pos_iff_ne_zero.2 fun e => h0 (e ▸ G_zero _)
  have hl := F.tree.last a τ h0
  have hl' : (τ : ℝ) ≤ (life (nd (surfaceInput x ω) a)).toReal := by
    rw [← ENNReal.coe_toReal]; exact ENNReal.toReal_mono (O.fit.sam.fine.base.life a _ (tree_at O a)) hl.le
  intro N
  induction N with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ N ih =>
    obtain ⟨K, h1, h2⟩ := ih
    have h3 : K.sup id < τ := (Finset.sup_lt_iff (by simpa using hτ)).2 fun σ hσ => (h2 σ hσ).1
    obtain ⟨σ, h4, h5, h6⟩ := O.both a _ (tree_at O a) f _ _ h3 hl'
    have h7 : σ ∉ K := fun h => absurd h4.1 (not_lt.2 (Finset.le_sup (f := id) h))
    refine ⟨insert σ K, by rw [Finset.card_insert_of_notMem h7, h1], fun s hs => ?_⟩
    rcases Finset.mem_insert.1 hs with rfl | hs
    · exact ⟨h4.2, h5, h6⟩
    · exact h2 s hs

/-- **A cutoff ε ≤ 0 selects a step before every fixed jump of the limit.** -/
theorem early (O : Ok x ω) {a : S12.Address} {τ : ℝ≥0} {I : ℕ → ℕ} (hI : At x.primary ω a (nd (surfaceInput x ω) a) I τ) (h0 : G (path (nd (surfaceInput x ω) a)) τ ≠ 0)
    {ε : ℚ} (hε : ε ≤ 0) (ρ : ℕ) : ∀ᶠ j in atTop, ∀ i, (jumpIndices (x.primary.finite j ω) a (x.primary.scale j) ε (decide (0 < G (path (nd (surfaceInput x ω) a)) τ)))[ρ]? = some i → i < I j := by
  have F := P2066.facts_of O.fit
  have g := O.fit.sam.fine.base
  have hv := tree_at O a
  set v := nd (surfaceInput x ω) a
  have hfin : ∀ η : ℝ, 0 < η → {τ | τ ≤ top v ∧ η ≤ |G (path v) τ|}.Finite := fun η hη => finite_big _ _ hη
  have hτ := P2066.top_life (F.tree.top a) (F.tree.last a τ h0)
  obtain ⟨K, k1, k2⟩ := many O a (decide (0 < G (path v) τ)) h0 (ρ + 1)
  obtain ⟨s, s1, s2⟩ := margin (insert τ K) fun σ => |G (path v) σ|
  obtain ⟨κ, hκ, hle, hne⟩ := cutoff_exists hfin s1
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists hfin hκ' hne
  have hJ : ∀ σ ∈ insert τ K, σ ∈ J := fun σ hσ => by
    refine ((hS _ le_rfl).mem σ).2 ⟨?_, hle.trans_lt (s2 σ hσ (abs_pos.2 ?_))⟩
    · rcases Finset.mem_insert.1 hσ with rfl | h
      · exact hτ
      · exact (k2 σ h).1.le.trans hτ
    · rcases Finset.mem_insert.1 hσ with rfl | h
      · exact h0
      · exact (k2 σ h).2.1
  have hr : ρ < rk (G (path v)) J τ := by
    rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, ← k1]
    exact Finset.card_le_card fun σ hσ => Finset.mem_filter.2 ⟨hJ σ (Finset.mem_insert_of_mem hσ), (k2 σ hσ).1, (k2 σ hσ).2.2⟩
  obtain ⟨ε₁, e1, e2⟩ := hI
  filter_upwards [e2 _ (min_le_left ε₁ ε₀), base_ev g hv (lt_min e1 hε₀), g.scale.eventually_gt_atTop 0] with j h1 ⟨R, M⟩ hP i hi
  have h2 := jump_rank M (hS _ (min_le_right ε₁ ε₀)) hP (h1 R M) (hJ τ (Finset.mem_insert_self _ _))
  exact sub_order (jumps_sub _ _ hP.le (hε.trans hκ.le) _) (jumps_sorted _ _ _ _ _) h2 hi hr

/-- From some size on the jump J at the caller a is the birth of the child k. -/
def Kid (x : RawSurfaceData Ω) (ω : Ω) (J : ∀ j, Option (ℕ × PeelEvent (ST1.representative (x.primary.finite j ω).2.1.1.1))) (a : S12.Address) (k : ℕ) : Prop :=
  ∃ (I : ℕ → ℕ) (τ : ℝ≥0), G (path (nd (surfaceInput x ω) a)) τ ≠ 0 ∧ perimOf ((x.primary.limit ω).tree (P873.child a k)) = |G (path (nd (surfaceInput x ω) a)) τ| ∧
    At x.primary ω a (nd (surfaceInput x ω) a) I τ ∧ ∀ᶠ j in atTop, ∃ e c, J j = some (I j, e) ∧ (requestTrace (x.primary.finite j ω) a)[I j]? = some e ∧ finiteCaller (x.primary.finite j ω) a = some c ∧
      finiteCaller (x.primary.finite j ω) (P873.child a k) = some (detachedCaller (x.primary.finite j ω).2.1 c e)

/-- Limit of the disks behind the jumps J, in the uniformized sphere. -/
def cutOff (x : RawSurfaceData Ω) (ω : Ω) (J : ∀ j, Option (ℕ × PeelEvent (ST1.representative (x.primary.finite j ω).2.1.1.1))) : Set ST1.Sphere :=
  spatialUpperLimit fun j => x.primary.placement ω j '' ((J j).map (·.2.child.cell)).getD ∅

theorem Kid.cell (O : Ok x ω) {J} {a : S12.Address} {k : ℕ} (h : Kid x ω J a k) : cutOff x ω J = rawCore (surfaceInput x ω) (P873.child a k) := by
  obtain ⟨I, τ, -, -, -, h⟩ := h
  rw [← P1473.limit_core O.sound]
  refine upper_congr ?_
  filter_upwards [h] with j ⟨e, c, h1, _, _, h4⟩
  unfold finitePrimaryCell
  rw [h1, h4]
  simp only [Option.map_some, Option.getD_some, P505.detachedCaller_disk]

/-- The steps which a jump request selects at the caller named n. -/
def pick (x : RawSurfaceData Ω) (ω : Ω) (n : S12.Address) (f : Bool) (ε : ℚ) (ρ : ℕ) (j : ℕ) : Option (ℕ × PeelEvent (ST1.representative (x.primary.finite j ω).2.1.1.1)) :=
  mosaicJump (x.primary.finite j ω) n (x.primary.scale j) ε f ρ

theorem pick_eq {n a : S12.Address} {j : ℕ} (h : mosaicCaller (x.primary.finite j ω) n = finiteCaller (x.primary.finite j ω) a) {f ε ρ i e} (hp : pick x ω n f ε ρ j = some (i,e)) :
    (jumpIndices (x.primary.finite j ω) a (x.primary.scale j) ε f)[ρ]? = some i ∧ (requestTrace (x.primary.finite j ω) a)[i]? = some e := by
  unfold pick mosaicJump at hp
  rw [jumps_same h, trace_same h] at hp
  obtain ⟨i', h1, hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨e', h2, hp⟩ := Option.bind_eq_some_iff.1 hp
  cases hp
  exact ⟨h1, h2⟩

/-- A positive node at or below a child, in the sense of the finite maps. -/
theorem below_node (O : Ok x ω) (a : S12.Address) (k : ℕ) : ∃ m, Node (x.primary.limit ω).tree m ∧ rawCore (surfaceInput x ω) m ⊆ rawCore (surfaceInput x ω) (P873.child a k) ∧
    ∀ (y : PalmSample) c d, finiteCaller y m = some c → finiteCaller y (P873.child a k) = some d → range c.disk.dart ⊆ range d.disk.dart := by
  obtain ⟨n, w, h1, h2⟩ := O.fit.sam.kid (P873.child a k)
  obtain ⟨s, l, rfl⟩ : ∃ s l, a = sideAddress s l := ⟨_, _, (P661.sideAddress_sideOf a).symm⟩
  rw [P1479.child_address, P1479.child_address] at h1
  rw [P1479.child_address]
  refine ⟨_, ⟨?_, ?_, w, h1, h2⟩, core_sub O.sound _ _ _, fun y c d hc hd => ?_⟩
  · cases s <;> cases l <;> simp [sideAddress]
  · cases s <;> cases l <;> simp [sideAddress]
  · rw [← P1479.child_address, P873.finiteCaller_child] at hc
    obtain ⟨d', h3, h4⟩ := Option.bind_eq_some_iff.1 hc
    cases hd.symm.trans h3
    exact (P913.children_split d).2 c (List.mem_of_getElem? h4)

/-- A positive cutoff selects a child of the tree. -/
theorem kid_select (O : Ok x ω) {n a : S12.Address} (hf : P873.Follows x.primary ω n a) {f : Bool} {ε : ℚ} {ρ : ℕ} (hj : ∀ᶠ j in atTop, (pick x ω n f ε ρ j).isSome = true) (hε : 0 < ε) :
    ∃ k, Kid x ω (pick x ω n f ε ρ) a k ∧ P1995.Picks (surfaceInput x ω) a f ε ρ k := by
  have F := P2066.facts_of O.fit
  obtain ⟨I', τ', k', q1, q2, q3, q4, q5⟩ := P2066.select O.fit a hε (cut := (ε : ℝ)) (by exact_mod_cast hε.le) (fun _ _ => Iff.rfl) (f := f) (r := ρ) (by
    refine (hj.and hf).frequently.mono fun j ⟨h1, h2⟩ => ?_
    obtain ⟨⟨i, e⟩, he⟩ := Option.isSome_iff_exists.1 h1
    rw [(pick_eq h2 he).1]; rfl)
  refine ⟨k', ⟨I', τ', ?_, q4, q1, ?_⟩, q5⟩
  · obtain ⟨σ, h1, h2⟩ := F.tree.kid a k'
    exact abs_pos.1 ((q4.symm.trans h2) ▸ abs_pos.2 h1)
  · filter_upwards [hj, hf, q2, q3] with j h1 h2 h3 ⟨e, c, h4, h5, h6⟩
    obtain ⟨⟨i, e'⟩, he⟩ := Option.isSome_iff_exists.1 h1
    obtain ⟨h7, h8⟩ := pick_eq h2 he
    cases h7.symm.trans h3
    cases h8.symm.trans h4
    exact ⟨e, c, he, h4, h5, h6⟩

/-- **The jump behind a limit cell.** -/
theorem jump_is (O : Ok x ω) {n a : S12.Address} (hf : P873.Follows x.primary ω n a) {f : Bool} {ε : ℚ} {ρ : ℕ} (hj : ∀ᶠ j in atTop, (pick x ω n f ε ρ j).isSome = true) {k : ℕ}
    (hs : (nd (surfaceInput x ω) (P873.child a k)).2.1 = f) (hc : cutOff x ω (pick x ω n f ε ρ) = rawCore (surfaceInput x ω) (P873.child a k)) : Kid x ω (pick x ω n f ε ρ) a k := by
  have F := P2066.facts_of O.fit
  have H := O.fit.sam.fine
  have hv := tree_at O a
  obtain ⟨I, τ, h0, hI, hk⟩ := P1483.kid_step H.base H.full hv k
  have hp := P1848.kid_perim H hv hI hk
  have hf' := F.sign a k τ h0 hp.symm
  rw [hs] at hf'
  have hε : 0 < ε := by
    by_contra hε
    obtain ⟨m, hm, hsub, hd⟩ := below_node O a k
    obtain ⟨z, hz⟩ := inner_ne O.sound hm
    refine disjoint_left.1 (off_limit O.sound hm (A := fun j => ((pick x ω n f ε ρ j).map (·.2.child.cell)).getD ∅) ?_) hz (hc.symm.subset (hsub (interior_subset hz)))
    subst hf'
    filter_upwards [early O hI h0 (not_lt.1 hε) ρ, hj, hf, hk, ringed_ev O.sound hm] with j h1 h2 h3 ⟨e', c, h4, h5, h6⟩ ⟨cm, L, h7, h8⟩ cm' h9
    cases h7.symm.trans h9
    obtain ⟨⟨i, e⟩, he⟩ := Option.isSome_iff_exists.1 h2
    obtain ⟨h10, h11⟩ := pick_eq h3 he
    rw [he]
    rw [← trace_same h3] at h4 h11
    refine off_steps (h3.trans h5) h11 h4 (h1 i h10).ne h8 ?_
    have := hd _ _ _ h7 h6
    rwa [P505.detachedCaller_disk] at this
  obtain ⟨k', hK, -⟩ := kid_select O hf hj hε
  have h1 := core_inj O.sound O.fit.sam.kid ((hK.cell O).symm.trans hc)
  obtain rfl : k' = k := by
    unfold P873.child at h1
    split_ifs at h1 <;> simpa using h1
  exact hK

end sample
end CriticalFK.P2111
