import CriticalFK.P2137Arc
import CriticalFK.P2036Births
import CriticalFK.P2067Names

/-! P2137, part 4: **names of callers and of jumps, from the limit tree to the finite maps, for ALL names**: `follows_name`: a caller which has the mosaic address A in the tree is the one which the finite maps have at A, from some size on;
`pick_step`: a child which a cutoff and a rank pick in the tree is cut off at the step with this rank in the finite list. (`P1374.follow`, `P1374.jump_selected` go the other way.) -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2137
open I01 P1153 P1374
open K13 (Data Visit)
open P594 (perimOf)
open P2036 (nd Ready)
open P2067 (Toured)

variable {Ω : Type} [MeasurableSpace Ω] {x : RawSurfaceData Ω} {ω : Ω} {D : Data} {V : S12.Address → Visit}

theorem ready (S : P1860.Fit x ω) (T : Toured (surfaceInput x ω) D V) : Ready (surfaceInput x ω) D V := ⟨P2036.facts_of S, tour_of T⟩

section births
variable (S : P1860.Fit x ω) (R : Ready (surfaceInput x ω) D V)
include S R

theorem node_nd (a : S12.Address) : (x.primary.limit ω).tree a = .inr (nd (surfaceInput x ω) a) := R.facts.node a

/-- A birth is a jump by the perimeter of the child. -/
theorem jump_of_born {a : S12.Address} {n : ℕ} {k : Fin 2} {τ : ℝ≥0} (h : P598.BornAt (surfaceInput x ω) a n k τ) :
    G (path (nd (surfaceInput x ω) a)) τ ≠ 0 ∧ |G (path (nd (surfaceInput x ω) a)) τ| = perimOf ((x.primary.limit ω).tree (P873.child a n)) ∧ τ ≤ P1374.top (nd (surfaceInput x ω) a) := by
  have hc := (R.born a n k τ).1 h
  have h1 := R.size hc.1
  rw [add_tsub_cancel_left, R.cut_size hc] at h1
  have h0 : G (path (nd (surfaceInput x ω) a)) τ ≠ 0 := fun h => by
    rw [h, abs_zero] at h1; exact (R.perim_pos a n).ne h1
  exact ⟨h0, h1, P1848.le_top_of_life (ENNReal.toReal_mono (R.facts.top a) (R.facts.last a τ h0).le)⟩

theorem child_inj {a : S12.Address} {n m : ℕ} (h : perimOf ((x.primary.limit ω).tree (P873.child a n)) = perimOf ((x.primary.limit ω).tree (P873.child a m))) : n = m :=
  (P1860.kids_anti S.sam.fine S.apart a).injective h

/-- Every jump is a birth. -/
theorem born_of_jump {a : S12.Address} {τ : ℝ≥0} (h : G (path (nd (surfaceInput x ω) a)) τ ≠ 0) : ∃ n k, P598.BornAt (surfaceInput x ω) a n k τ := by
  obtain ⟨n, hn⟩ := R.facts.jump a τ h
  obtain ⟨⟨t, s⟩, h1, -⟩ := R.tour.cut a n
  have h2 : t = (V a).start + τ := R.time h1 h hn
  subst h2
  refine ⟨n, if s = .left then 0 else 1, (R.born a n _ τ).2 ?_⟩
  convert h1 using 2
  cases s <;> simp [P1552.sideIx]

/-- **The step of a birth**, and the sign of the child. -/
theorem step_of_born {a : S12.Address} {n : ℕ} {k : Fin 2} {τ : ℝ≥0} (h : P598.BornAt (surfaceInput x ω) a n k τ) :
    (∃ I : ℕ → ℕ, At x.primary ω a (nd (surfaceInput x ω) a) I τ ∧ ∀ᶠ j in atTop, ∃ e c, (requestTrace (x.primary.finite j ω) a)[I j]? = some e ∧
      finiteCaller (x.primary.finite j ω) a = some c ∧ finiteCaller (x.primary.finite j ω) (P873.child a n) = some (detachedCaller (x.primary.finite j ω).2.1 c e)) ∧
    decide (0 < G (path (nd (surfaceInput x ω) a)) τ) = (nd (surfaceInput x ω) (P873.child a n)).2.1 := by
  have H := S.sam.fine
  have hv := node_nd S R a
  obtain ⟨h0, h1, h2⟩ := jump_of_born S R h
  obtain ⟨I, m, hI, hm⟩ := P1374.jump_kid H.base hv h2 h0
  obtain rfl : m = n := child_inj S R ((P1848.kid_perim H hv hI hm).symm.trans h1)
  refine ⟨⟨I, hI, hm⟩, ?_⟩
  obtain ⟨ε₀, h3, h4⟩ := hI
  have h5 : 0 < |G (path (nd (surfaceInput x ω) a)) τ| / 2 := half_pos (abs_pos.2 h0)
  obtain ⟨j, ⟨e, c, he, hc, hk⟩, h6, ⟨Q, M⟩, h7⟩ := (hm.and ((h4 _ (min_le_left ε₀ _)).and ((base_ev H.base hv (lt_min h3 h5)).and
    (P1587.signs_ev (node_nd S R _) (H.base.node _))))).exists
  have h8 := M.kind (h6 Q M) he ((min_le_right _ _).trans_lt (half_lt_self (abs_pos.2 h0)))
  rw [← h8, ← (h7 _ hk).1]
  unfold detachedCaller
  cases e.step with
  | face s runs => rfl
  | bridge s i => dsimp only; split_ifs <;> rfl

/-- **A child which a cutoff and a rank pick is cut off at the step with this rank.** θ is the cutoff in the tree, κ the one in the finite maps. -/
theorem pick_step {a : S12.Address} {f : Bool} {θ : ℝ} {κ : ℚ} {r n : ℕ} (hκ : 0 < κ)
    (hθ : ∀ τ ≤ P1374.top (nd (surfaceInput x ω) a), θ < |G (path (nd (surfaceInput x ω) a)) τ| ↔ (κ : ℝ) < |G (path (nd (surfaceInput x ω) a)) τ|)
    (h : P1995.Picks (surfaceInput x ω) a f θ r n) :
    ∃ (I : ℕ → ℕ) (τ : ℝ≥0), (∃ k, P598.BornAt (surfaceInput x ω) a n k τ) ∧ At x.primary ω a (nd (surfaceInput x ω) a) I τ ∧
      ∀ᶠ j in atTop, (jumpIndices (x.primary.finite j ω) a (x.primary.scale j) κ f)[r]? = some (I j) ∧ ∃ e c, (requestTrace (x.primary.finite j ω) a)[I j]? = some e ∧
        finiteCaller (x.primary.finite j ω) a = some c ∧ finiteCaller (x.primary.finite j ω) (P873.child a n) = some (detachedCaller (x.primary.finite j ω).2.1 c e) := by
  have H := S.sam.fine
  have hv := node_nd S R a
  set v := nd (surfaceInput x ω) a with hvd
  have hκ' : (0:ℝ) < κ := by exact_mod_cast hκ
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists (g := G (path v)) (K := P1374.top v) (fun η hη => finite_big _ _ hη) hκ' fun τ _ => (H.base.free a v hv κ hκ τ).1
  -- a big child, read in the jumps
  have big : ∀ i σ, (∃ k c, P598.BornAt (surfaceInput x ω) a i k σ ∧ P598.nodeAt (surfaceInput x ω) (P598.kid a i) = some c ∧ c.2.1 = f ∧ θ < P598.perimOf c) ↔
      (∃ k, P598.BornAt (surfaceInput x ω) a i k σ) ∧ σ ∈ J ∧ decide (0 < G (path v) σ) = f := by
    intro i σ
    have e2 : P598.nodeAt (surfaceInput x ω) (P598.kid a i) = some (nd (surfaceInput x ω) (P873.child a i)) := by
      rw [show P598.kid a i = P873.child a i from P1860.kid_child a i]; exact R.at_nd _
    have hp := R.perim_kid a i
    constructor
    · rintro ⟨k, c, b1, b2, b3, b4⟩
      cases Option.some.inj (e2.symm.trans b2)
      obtain ⟨j0, j1, j2⟩ := jump_of_born S R b1
      refine ⟨⟨k, b1⟩, ((hS _ le_rfl).mem σ).2 ⟨j2, (hθ σ j2).1 ?_⟩, (step_of_born S R b1).2.trans b3⟩
      rw [j1]; exact b4.trans_eq hp
    · rintro ⟨⟨k, b1⟩, b2, b3⟩
      obtain ⟨j0, j1, j2⟩ := jump_of_born S R b1
      refine ⟨k, _, b1, e2, (step_of_born S R b1).2.symm.trans b3, ?_⟩
      have := (hθ σ j2).2 (((hS _ le_rfl).mem σ).1 b2).2
      rw [j1] at this; exact this.trans_eq hp.symm
  obtain ⟨τ, hτ, hr⟩ := h
  obtain ⟨⟨k, b1⟩, b2, b3⟩ := (big n τ).1 hτ
  -- the rank
  have hrk : rk (G (path v)) J τ = r := by
    set Fs := J.filter fun σ => σ < τ ∧ decide (0 < G (path v) σ) = decide (0 < G (path v) τ) with hFs
    have hb : ∀ σ ∈ Fs, ∃ i k, P598.BornAt (surfaceInput x ω) a i k σ := fun σ hσ =>
      born_of_jump S R (abs_pos.1 (hκ'.trans (((hS _ le_rfl).mem σ).1 (Finset.mem_filter.1 hσ).1).2))
    have hg : ∃ g : ℝ≥0 → ℕ, ∀ σ ∈ Fs, ∃ k, P598.BornAt (surfaceInput x ω) a (g σ) k σ :=
      ⟨fun σ => if h : ∃ i k, P598.BornAt (surfaceInput x ω) a i k σ then h.choose else 0, fun σ hσ => by
        dsimp only; rw [dite_eq_left (hb σ hσ)]; exact (hb σ hσ).choose_spec⟩
    obtain ⟨g, hg⟩ := hg
    have e : {i | ∃ σ < τ, ∃ k c, P598.BornAt (surfaceInput x ω) a i k σ ∧ P598.nodeAt (surfaceInput x ω) (P598.kid a i) = some c ∧ c.2.1 = f ∧ θ < P598.perimOf c} = g '' (Fs : Set ℝ≥0) := by
      ext i
      constructor
      · rintro ⟨σ, h1, h2⟩
        obtain ⟨⟨k', q1⟩, q2, q3⟩ := (big i σ).1 h2
        have hm : σ ∈ Fs := Finset.mem_filter.2 ⟨q2, h1, q3.trans b3.symm⟩
        obtain ⟨k'', q4⟩ := hg σ hm
        exact ⟨σ, hm, child_inj S R ((jump_of_born S R q4).2.1.symm.trans (jump_of_born S R q1).2.1)⟩
      · rintro ⟨σ, hm, rfl⟩
        obtain ⟨q1, q2, q3⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hm)
        exact ⟨σ, q2, (big _ σ).2 ⟨hg σ hm, q1, q3.trans b3⟩⟩
    have hi : InjOn g (Fs : Set ℝ≥0) := fun σ hσ σ' hσ' h => by
      obtain ⟨k1, q1⟩ := hg σ hσ
      obtain ⟨k2, q2⟩ := hg σ' hσ'
      rw [h] at q1
      exact R.facts.ties a σ σ' (jump_of_born S R q1).1 ((jump_of_born S R q1).2.1.trans (jump_of_born S R q2).2.1.symm)
    have hr' := hr
    rw [e, hi.encard_image, Set.encard_coe_eq_coe_finsetCard] at hr'
    exact_mod_cast hr'
  obtain ⟨I, hI, hk⟩ := (step_of_born S R b1).1
  refine ⟨I, τ, ⟨k, b1⟩, hI, ?_⟩
  obtain ⟨ε₁, h1, h2⟩ := hI
  filter_upwards [hk, h2 _ (min_le_left ε₁ ε₀), base_ev H.base hv (lt_min h1 hε₀), H.base.scale.eventually_gt_atTop 0] with j q1 q2 ⟨Q, M⟩ hP
  have := jump_rank M (hS _ (min_le_right _ _)) hP (q2 Q M) b2
  rw [b3, hrk] at this
  exact ⟨this, q1⟩

/-- A cutoff in the unit of the finite blue root, against one in the unit of the scale: same steps, and same jumps of the limit. (The proof is that of `P1374.blue_same`.) -/
theorem blue_both (a : S12.Address) {q : ℚ} (hq : 0 < q) : ∃ κ : ℚ, 0 < κ ∧
    (∀ᶠ j in atTop, ∀ f, jumpIndices (x.primary.finite j ω) a (palmBlue (x.primary.finite j ω)) q f = jumpIndices (x.primary.finite j ω) a (x.primary.scale j) κ f) ∧
    ∀ τ ≤ P1374.top (nd (surfaceInput x ω) a), (q : ℝ) * (x.primary.limit ω).perimeter [] < |G (path (nd (surfaceInput x ω) a)) τ| ↔ (κ : ℝ) < |G (path (nd (surfaceInput x ω) a)) τ| := by
  have g := S.sam.fine.base
  have hv := node_nd S R a
  set v := nd (surfaceInput x ω) a
  set L := (x.primary.limit ω).perimeter []
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have hqL : 0 < q * L := mul_pos hq' g.len
  obtain ⟨J, ε₀, hε₀, hS⟩ := sep_exists (g := G (path v)) (K := P1374.top v) (fun η hη => finite_big _ _ hη) hqL
    fun τ _ => (g.free a v hv q hq τ).2
  have S₀ := hS _ le_rfl
  obtain ⟨κ, k1, k2⟩ := exists_rat_btwn (show q * L - ε₀ / 4 < q * L by linarith)
  have hκ : (0:ℝ) < κ := by linarith [S₀.small]
  have hb := g.blue.const_mul (q : ℝ)
  refine ⟨κ, by exact_mod_cast hκ, ?_, fun τ hτ => ?_⟩
  · filter_upwards [base_ev g hv (show 0 < ε₀ / 4 by positivity),
      hb.eventually_const_lt (show q * L - ε₀ / 4 < q * L by linarith),
      hb.eventually_lt_const (show q * L < q * L + ε₀ / 4 by linarith), g.scale.eventually_gt_atTop 0]
      with j ⟨Q, M⟩ h1 h2 hP f
    refine P873.jumpIndices_congr (fun e he => ?_) f
    obtain ⟨i, hi⟩ := List.getElem?_of_mem he
    obtain ⟨τ, hτ⟩ := M.all i (List.getElem?_eq_some_iff.mp hi).1
    have h3 := abs_le.mp (M.size hτ hi)
    have h4 := S₀.gap τ (M.dom hτ).2
    rw [← mul_div_assoc] at h1 h2
    rw [← div_lt_div_iff_of_pos_right hP, ← div_lt_div_iff_of_pos_right hP (a := (κ : ℝ) * x.primary.scale j),
      mul_div_cancel_right₀ _ hP.ne']
    rcases lt_abs.mp h4 with h5 | h5 <;> constructor <;> intro h6 <;> linarith
  · rcases lt_abs.mp (S₀.gap τ hτ) with h5 | h5 <;> constructor <;> intro h6 <;> linarith

/-- One letter of a name. -/
theorem follows_step {A a b : S12.Address} {i : ℕ} (hf : P873.Follows x.primary ω A a) (h : P2067.Step (surfaceInput x ω) a i b) : P873.Follows x.primary ω (P873.child A i) b := by
  obtain ⟨f, q, r, n, h1, h2, h3, rfl⟩ := h
  obtain ⟨κ, k1, k2, k3⟩ := blue_both S R a h2
  obtain ⟨I, τ, -, -, hI⟩ := pick_step S R k1 k3 h3
  filter_upwards [hf, k2, hI] with j j1 j2 ⟨j3, e, c, e1, e2, e3⟩
  rw [show P598.kid a n = P873.child a n from P1860.kid_child a n, e3, P873.mosaicCaller_child, j1, e2, Option.bind_some]
  have ht : requestTrace (x.primary.finite j ω) a = callerTrace (x.primary.finite j ω).2.1 c := by simp [requestTrace, e2]
  rw [← j2 f] at j3
  unfold jumpIndices at j3
  rw [ht] at j3 e1
  simp only [descendMosaicCaller, h1, Option.bind_eq_bind, Option.bind_some, not_le.2 h2, ite_false]
  refine Option.bind_eq_some_iff.2 ⟨I j, j3, ?_⟩
  rw [e1]; rfl

/-- **Names of callers.** -/
theorem follows_name (A : S12.Address) : ∀ {b : S12.Address}, P1995.TreeName (surfaceInput x ω) A b → P873.Follows x.primary ω A b := by
  induction A using List.reverseRecOn with
  | nil => intro b h; rw [P2067.name_nil.1 h]; exact (P873.follows_root _ _).1
  | append_singleton A i ih =>
    intro b h
    obtain ⟨c, h1, h2⟩ := P2067.name_snoc.1 h
    have h3 := ih h1
    unfold P2067.Letter at h2
    split_ifs at h2 with hA
    · subst hA
      cases i with
      | zero => rw [show b = [0] from h2]; exact (P873.follows_root _ _).2
      | succ i =>
        rw [P2067.name_nil.1 h1] at h3
        exact follows_step S R h3 h2
    · have := follows_step S R h3 h2
      unfold P873.child at this
      rwa [ite_eq_right hA] at this

end births
end CriticalFK.P2137
#print axioms CriticalFK.P2137.follows_name
#print axioms CriticalFK.P2137.pick_step
