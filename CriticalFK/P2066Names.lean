import CriticalFK.P2066Side

/-! P2066, part 2: at one good sample a mosaic address which has a caller from some size on names one address of the tree (`names`), and a jump request names one child (`select`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2066
open S08 I01 P1153 P1374
open P594 (perimOf)
open P2036 (nd)
open P1995 (Picks TreeName)

/-! Addresses. -/

theorem follows_snoc (v : SurfaceInput) (u : ℝ) (s : ℕ) (b : S12.Address) : ∀ (l a : S12.Address),
    P1995.Follows v u a (l ++ [s]) b ↔ ∃ c, P1995.Follows v u a l c ∧ P1995.Follows v u c [s] b
  | [], a => ⟨fun h => ⟨a, rfl, h⟩, fun ⟨_, h, h'⟩ => by cases h; exact h'⟩
  | i :: l, a => by
    constructor
    · rintro ⟨f, κ, r, n, h1, h2, h3, h4⟩
      obtain ⟨c, h5, h6⟩ := (follows_snoc v u s b l _).1 h4
      exact ⟨c, ⟨f, κ, r, n, h1, h2, h3, h5⟩, h6⟩
    · rintro ⟨c, ⟨f, κ, r, n, h1, h2, h3, h5⟩, h6⟩
      exact ⟨f, κ, r, n, h1, h2, h3, (follows_snoc v u s b l _).2 ⟨c, h5, h6⟩⟩

/-- Perimeter of the blue root. -/
def unit (v : SurfaceInput) : ℝ := ((P598.nodeAt v []).map P598.perimOf).getD 0

/-- One more letter. -/
theorem name_child {v : SurfaceInput} {n a : S12.Address} {s : ℕ} (h : TreeName v n a) {f : Bool} {κ : ℚ} {r m : ℕ}
    (hd : Encodable.decode (α := Bool × ℚ × ℕ) s = some (f, κ, r)) (hκ : 0 < κ) (hp : Picks v a f (κ * unit v) r m) :
    TreeName v (P873.child n s) (P873.child a m) := by
  have h1 : P1995.Follows v (unit v) a [s] (P873.child a m) := ⟨f, κ, r, m, hd, hκ, hp, (kid_child a m).symm⟩
  match n, h with
  | [], h => cases h; exact h1
  | 0 :: t, h => exact (follows_snoc v (unit v) s _ t [0]).2 ⟨a, h, h1⟩
  | (i+1) :: t, h => exact (follows_snoc v (unit v) s _ (i :: t) []).2 ⟨a, h, h1⟩

section sample
variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω}

theorem unit_eq (F : Facts (surfaceInput x ω)) : unit (surfaceInput x ω) = (x.primary.limit ω).perimeter [] := by
  have h : (x.primary.limit ω).tree [] = .inr (nd (surfaceInput x ω) []) := F.tree.node []
  unfold unit PrimaryLimit.perimeter PrimaryLimit.node
  rw [F.node_at, h]; rfl

/-- **The child which a cutoff and a rank select.** `cut` is a real cutoff which separates the jumps in the same way as κ. -/
theorem select (S : P1860.Fit x ω) (a : S12.Address) {κ : ℚ} (hκ : 0 < κ) {cut : ℝ} (h00 : 0 ≤ cut)
    (hcut : ∀ τ ≤ top (nd (surfaceInput x ω) a), (κ : ℝ) < |G (path (nd (surfaceInput x ω) a)) τ| ↔ cut < |G (path (nd (surfaceInput x ω) a)) τ|)
    {f : Bool} {r : ℕ} (h : ∃ᶠ j in atTop, ((jumpIndices (x.primary.finite j ω) a (x.primary.scale j) κ f)[r]?).isSome) :
    ∃ (I : ℕ → ℕ) (τ : ℝ≥0) (n : ℕ), At x.primary ω a (nd (surfaceInput x ω) a) I τ ∧
      (∀ᶠ j in atTop, (jumpIndices (x.primary.finite j ω) a (x.primary.scale j) κ f)[r]? = some (I j)) ∧
      (∀ᶠ j in atTop, ∃ e c, (requestTrace (x.primary.finite j ω) a)[I j]? = some e ∧ finiteCaller (x.primary.finite j ω) a = some c ∧
        finiteCaller (x.primary.finite j ω) (P873.child a n) = some (detachedCaller (x.primary.finite j ω).2.1 c e)) ∧
      perimOf ((x.primary.limit ω).tree (P873.child a n)) = |G (path (nd (surfaceInput x ω) a)) τ| ∧ Picks (surfaceInput x ω) a f cut r n := by
  have F := facts_of S
  have H := S.sam.fine
  have g := H.base
  have hv : (x.primary.limit ω).tree a = .inr (nd (surfaceInput x ω) a) := F.tree.node a
  set v := nd (surfaceInput x ω) a with hvd
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  have hfin : ∀ η : ℝ, 0 < η → {τ | τ ≤ top v ∧ η ≤ |G (path v) τ|}.Finite := fun η hη => finite_big _ _ hη
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists hfin hκ' fun τ _ => (g.free a v hv κ hκ τ).1
  obtain ⟨τ, hτ, hd, hr⟩ : ∃ τ ∈ J, decide (0 < G (path v) τ) = f ∧ rk (G (path v)) J τ = r := by
    obtain ⟨j, hj, ⟨R, M⟩, hP⟩ := (h.and_eventually ((base_ev g hv hε₀).and (g.scale.eventually_gt_atTop 0))).exists
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp hj
    obtain ⟨τ, h1, -, h2, h3⟩ := of_rank M (hS _ le_rfl) hP hi
    exact ⟨τ, h1, h2, h3⟩
  obtain ⟨h1, h2⟩ := ((hS _ le_rfl).mem τ).1 hτ
  have h0 : G (path v) τ ≠ 0 := abs_pos.1 (hκ'.trans h2)
  have hA := at_of (a := a) g hε₀ hS hτ
  obtain ⟨I', n, hI', hk⟩ := jump_kid g hv h1 h0
  have hp := P1848.kid_perim H hv hI' hk
  refine ⟨_, τ, n, hA, ?_, ?_, hp.symm, ?_⟩
  · filter_upwards [base_ev g hv hε₀, g.scale.eventually_gt_atTop 0] with j ⟨R, M⟩ hP
    obtain ⟨i, hi⟩ := M.find τ h1 ((hS _ le_rfl).small.trans h2)
    have := jump_rank M (hS _ le_rfl) hP hi hτ
    rw [hd, hr] at this ⊢
    rw [this]; rfl
  · filter_upwards [hk, hA.same g hv hI'] with j h3 h4
    rw [h4]; exact h3
  · have := F.picks_of (a := a) (n := n) h0 hp.symm h00 ((hcut τ h1).1 h2) (J := J) fun σ => by
      rw [(hS _ le_rfl).mem σ]
      exact and_congr_right fun h => hcut σ h
    rwa [← hvd, hd, hr] at this

/-- A cutoff in the unit of the blue root selects the same steps as one in the unit of the scale, and separates the same jumps. -/
theorem blue_cut (g : Base x.primary ω) {a : S12.Address} {v} (hv : (x.primary.limit ω).tree a = .inr v) {q : ℚ} (hq : 0 < q) :
    ∃ κ : ℚ, 0 < κ ∧ (∀ τ ≤ top v, (κ : ℝ) < |G (path v) τ| ↔ q * (x.primary.limit ω).perimeter [] < |G (path v) τ|) ∧ ∀ᶠ j in atTop, ∀ f,
      jumpIndices (x.primary.finite j ω) a (palmBlue (x.primary.finite j ω)) q f = jumpIndices (x.primary.finite j ω) a (x.primary.scale j) κ f := by
  set L := (x.primary.limit ω).perimeter []
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hqL : 0 < q * L := mul_pos hq' g.len
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists (g := G (path v)) (K := top v) (fun η hη => finite_big _ _ hη) hqL
    fun τ _ => (g.free a v hv q hq τ).2
  have S := hS _ le_rfl
  obtain ⟨κ, k1, k2⟩ := exists_rat_btwn (show q * L - ε₀ / 4 < q * L by linarith)
  have hκ : (0:ℝ) < κ := by linarith [S.small]
  refine ⟨κ, by exact_mod_cast hκ, fun τ hτ => ⟨fun h => ?_, fun h => k2.trans h⟩, ?_⟩
  · rcases lt_abs.mp (S.gap τ hτ) with h5 | h5 <;> linarith
  have hb := g.blue.const_mul (q : ℝ)
  filter_upwards [base_ev g hv (show 0 < ε₀ / 4 by positivity), hb.eventually_const_lt (show q * L - ε₀ / 4 < q * L by linarith),
    hb.eventually_lt_const (show q * L < q * L + ε₀ / 4 by linarith), g.scale.eventually_gt_atTop 0] with j ⟨R, M⟩ h1 h2 hP f
  refine P873.jumpIndices_congr (fun e he => ?_) f
  obtain ⟨i, hi⟩ := List.getElem?_of_mem he
  obtain ⟨τ, hτ⟩ := M.all i (List.getElem?_eq_some_iff.mp hi).1
  have h3 := abs_le.mp (M.size hτ hi)
  have h4 := S.gap τ (M.dom hτ).2
  rw [← mul_div_assoc] at h1 h2
  rw [← div_lt_div_iff_of_pos_right hP, ← div_lt_div_iff_of_pos_right hP (a := (κ : ℝ) * x.primary.scale j), mul_div_cancel_right₀ _ hP.ne']
  rcases lt_abs.mp h4 with h5 | h5 <;> constructor <;> intro h6 <;> linarith

/-- One step down. -/
theorem name_step (S : P1860.Fit x ω) {n : S12.Address} {s : ℕ} {a : S12.Address} (hf : P873.Follows x.primary ω n a) (hn : TreeName (surfaceInput x ω) n a)
    (h : ∀ᶠ j in atTop, ∃ c, mosaicCaller (x.primary.finite j ω) (P873.child n s) = some c) :
    ∃ a', P873.Follows x.primary ω (P873.child n s) a' ∧ TreeName (surfaceInput x ω) (P873.child n s) a' := by
  have F := facts_of S
  have g := S.sam.fine.base
  have hv : (x.primary.limit ω).tree a = .inr (nd (surfaceInput x ω) a) := F.tree.node a
  have h' : ∀ᶠ j in atTop, ∃ d c, finiteCaller (x.primary.finite j ω) a = some d ∧
      descendMosaicCaller (x.primary.finite j ω) d [s] = some c ∧ mosaicCaller (x.primary.finite j ω) (P873.child n s) = some c := by
    filter_upwards [h, hf] with j ⟨c, hc⟩ hj
    have hc' := hc
    rw [P873.mosaicCaller_child, hj] at hc
    obtain ⟨d, h1, h2⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨d, c, h1, h2, hc'⟩
  obtain ⟨j₀, d₀, c₀, -, h1, -⟩ := h'.exists
  obtain ⟨f, κ, r, hdec, hκ, -⟩ := descend_letter h1
  obtain ⟨κ₂, hκ₂, hcut, hsame⟩ := blue_cut g hv hκ
  have key : ∀ᶠ j in atTop, ∃ d i e, finiteCaller (x.primary.finite j ω) a = some d ∧
      (jumpIndices (x.primary.finite j ω) a (x.primary.scale j) κ₂ f)[r]? = some i ∧ (requestTrace (x.primary.finite j ω) a)[i]? = some e ∧
      mosaicCaller (x.primary.finite j ω) (P873.child n s) = some (detachedCaller (x.primary.finite j ω).2.1 d e) := by
    filter_upwards [h', hsame] with j ⟨d, c, q1, q2, q3⟩ hj
    obtain ⟨f', κ', r', q4, -, q5⟩ := descend_letter q2
    cases hdec.symm.trans q4
    obtain ⟨i, e, q6, q7, rfl⟩ := q5 a q1
    exact ⟨d, i, e, q1, hj f ▸ q6, q7, q3⟩
  obtain ⟨I, τ, m, hI, hsel, hm, -, hp⟩ := select S a hκ₂ (mul_pos (by exact_mod_cast hκ) g.len).le hcut (f := f) (r := r)
    (key.frequently.mono fun j ⟨d, i, e, _, q, _⟩ => by rw [q]; rfl)
  refine ⟨P873.child a m, ?_, name_child hn hdec hκ (by rwa [unit_eq F])⟩
  filter_upwards [key, hsel, hm] with j ⟨d, i, e, q1, q2, q3, q4⟩ r1 ⟨e', c', r2, r3, r4⟩
  cases q1.symm.trans r3
  cases q2.symm.trans r1
  cases q3.symm.trans r2
  rw [q4, r4]

/-- **Chronological names in the tree.** -/
theorem names (S : P1860.Fit x ω) (n : S12.Address) (h : ∀ᶠ j in atTop, ∃ c, mosaicCaller (x.primary.finite j ω) n = some c) :
    ∃ a, P873.Follows x.primary ω n a ∧ TreeName (surfaceInput x ω) n a := by
  have up : ∀ {n s}, (∀ᶠ j in atTop, ∃ c, mosaicCaller (x.primary.finite j ω) (P873.child n s) = some c) →
      ∀ᶠ j in atTop, ∃ c, mosaicCaller (x.primary.finite j ω) n = some c := fun h => h.mono fun j ⟨c, hc⟩ => by
    rw [P873.mosaicCaller_child] at hc
    obtain ⟨d, hd, -⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨d, hd⟩
  induction n using P964.name_induction with
  | h0 => exact ⟨[], (P873.follows_root _ _).1, rfl⟩
  | h1 => exact ⟨[0], (P873.follows_root _ _).2, rfl⟩
  | h2 n s ih =>
    obtain ⟨a, h1, h2⟩ := ih (up h)
    exact name_step S h1 h2 h

end sample
end CriticalFK.P2066
