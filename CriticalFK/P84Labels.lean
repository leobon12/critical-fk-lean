import CriticalFK.P84Fiber

/-! The flags of the two fillings and of the loop: adjacency across the three
sides of a flag. -/
noncomputable section
open scoped Classical
namespace CriticalFK.P84
open Equiv ST1 S03 RingData

abbrev Occ {n : ℕ+} (M : Decorated n) (u : Flag n) : Prop := u.1.1 ∈ M.2

/-- `A` the flags beyond the loop on the blue side, `B` those on the red side;
`bl u` says that the monochromatic side of the triangle of `u` is blue-sided. -/
structure Sides {n : ℕ+} (M : Decorated n) (L : Interface M.1.val M.2) (A B bl : Flag n → Prop) :
    Prop where
  cover : ∀ u, A u ∨ B u ∨ comp M u = L
  ab : ∀ u, A u → ¬ B u
  al : ∀ u, A u → comp M u ≠ L
  bL : ∀ u, B u → comp M u ≠ L
  a1 : ∀ u, A u → A (across M.1.val 1 u)
  b1 : ∀ u, B u → B (across M.1.val 1 u)
  aS : ∀ u, A u → A (seam M u)
  bS : ∀ u, B u → B (seam M u)
  other : ∀ u, bl (P70.otherSeam M u) ↔ bl u
  abl : ∀ u, A u → bl u
  bbl : ∀ u, B u → ¬ bl u
  lbl : ∀ u, comp M u = L → (bl u ↔ Occ M u)

theorem next_cases {n : ℕ+} (M : Decorated n) (u : Flag n) :
    (tutteNext M (.inl u) = .inl (seam M u) ∧
      tutteNext M (.inl (seam M u)) = .inr (triangleOf M u)) ∨
    (tutteNext M (.inl u) = .inr (triangleOf M u) ∧
      tutteNext M (.inr (triangleOf M u)) = .inl (seam M u)) := by
  by_cases h : P70.firstFlag M u
  · refine Or.inl ⟨P70.tutteNext_first M u h, ?_⟩
    rw [P70.tutteNext_second M _ (by simpa only [P70.firstFlag_seam, not_not] using h),
      P70.triangleOf_seam]
  · refine Or.inr ⟨P70.tutteNext_second M u h, ?_⟩
    change Sum.inl (triangleFlag M (triangleOf M u)) = _
    rw [P70.triangleFlag_of_second M u h]

theorem base_color {n : ℕ+} (M : Decorated n) (u : Flag n) :
    P70.sideColor M (.inr (triangleOf M u)) = decide (Occ M u) := by
  change (!(triangleFlag M (triangleOf M u)).2) = _
  by_cases h : P70.firstFlag M u
  · rw [P70.triangleFlag_of_first M u h]
    have h' : u.2 = decide (u.1.1 ∉ M.2) := h
    rw [h']; simp [Occ]
  · rw [P70.triangleFlag_of_second M u h, P70.seam_bit, Bool.not_not]
    have h' : ¬ u.2 = decide (u.1.1 ∉ M.2) := h
    by_cases ho : u.1.1 ∈ M.2 <;> cases hb : u.2 <;> simp_all [Occ]

theorem Col.xor {X : Type} {a p : X → X} {cr : X → Prop} {c : X → Bool} (h : Col a p cr c)
    (b : Bool) : Col a p cr (fun x => b ^^ c x) := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · change (b ^^ c (a x)) = (b ^^ c (p x)); rw [h.1]
  · rw [h.2]
    change c x ≠ c (a x) ↔ (b ^^ c x) ≠ (b ^^ c (a x))
    cases b <;> cases c x <;> cases c (a x) <;> simp

theorem crossed_card {k : ℕ} (D : Disk k) :
    Nat.card {d : DiskDart D // diskCrossed D d} = 2 * diskVolume D := by
  cases D with
  | inl u =>
    have : IsEmpty {d : DiskDart (.inl u : Disk k) // diskCrossed (.inl u) d} :=
      ⟨fun d => Fin.elim0 d.1⟩
    rw [Nat.card_of_isEmpty]; rfl
  | inr T =>
    obtain ⟨-, -, h2, h3, -⟩ := T.2.property
    set U := representative T.2.val with hU
    change Nat.card {d : Dart T.1 // d.1 ∈ U.2} = 2 * (Fintype.card (Face U.1.val) - 1)
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype,
      Finset.card_eq_sum_card_fiberwise (f := faceOf U.1) (t := Finset.univ)
        (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ (faceOf U.1 (root T.1)))]
    have h4 : ∀ f, ((Finset.univ.filter (fun d : Dart T.1 => d.1 ∈ U.2)).filter
        (fun a => faceOf U.1 a = f)).card = crossedDegree U f := by
      intro f
      unfold crossedDegree faceDarts
      congr 1; ext a; simp [and_comm]
    rw [h4, h2, Finset.sum_congr rfl fun f hf =>
      (h4 f).trans (h3 f (Finset.ne_of_mem_erase hf)).2, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, smul_eq_mul]
    omega

theorem base_left {k l : ℕ} {w : RingWord k l} {D : Disk k} {E : Disk l}
    {x : DiskDart D ⊕ DiskDart E} {i : Fin (k+l)} (h : ringBase w D E i = some (.inl x)) :
    x.isLeft = w.val i := by
  cases hi : w.val i
  · obtain ⟨d, -, rfl⟩ := base_red h hi; rfl
  · obtain ⟨d, -, rfl⟩ := base_blue h hi; rfl

/-- Loop flags sorted by the letter of their triangle. -/
theorem ring_count {F R I : Type} [Finite I] (g : F → R ⊕ (I × Bool)) (hi : Function.Injective g)
    (hs : ∀ y, ∃ u, g u = .inr y) (w : I → Bool) (K bl : F → Prop)
    (hK : ∀ u, K u ↔ ∃ y, g u = .inr y)
    (hb : ∀ u i b, g u = .inr (i, b) → (bl u ↔ w i = true)) (σ : Bool) (Q : F → Prop)
    (hQ : ∀ u, Q u ↔ (bl u ↔ σ = true)) :
    Nat.card {u // K u ∧ Q u} = 2 * Nat.card {i // w i = σ} := by
  have h2 : Nat.card ({i // w i = σ} × Bool) = 2 * Nat.card {i // w i = σ} := by
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
  rw [← h2]
  choose f hf using fun y : {i // w i = σ} × Bool => hs (y.1.1, y.2)
  refine (Nat.card_congr (Equiv.ofBijective (fun y => (⟨f y, (hK _).mpr ⟨_, hf y⟩,
    (hQ _).mpr (by rw [hb _ _ _ (hf y), y.1.2])⟩ : {u // K u ∧ Q u})) ⟨?_, ?_⟩)).symm
  · intro y y' hyy
    have h1 : f y = f y' := congrArg Subtype.val hyy
    have h3 := Sum.inr.inj ((hf y).symm.trans ((congrArg g h1).trans (hf y')))
    obtain ⟨e1, e2⟩ := Prod.ext_iff.mp h3
    exact Prod.ext (Subtype.ext e1) e2
  · rintro ⟨u, hu, hq⟩
    obtain ⟨⟨i, b⟩, hy⟩ := (hK u).mp hu
    have h1 := (hb u i b hy).symm.trans ((hQ u).mp hq)
    have h3 : w i = σ := by
      revert h1
      cases w i <;> cases σ <;> simp
    exact ⟨(⟨i, h3⟩, b), Subtype.ext (hi ((hf _).trans hy.symm))⟩

theorem sides_of_cut (ht : U3_tutte) {n : ℕ+} {M : ST1.F n} {t : Flag n} {k l : ℕ}
    {w : RingWord k l} {D : Disk k} {E : Disk l} (h : CutAt M t w D E) :
    ∃ A B bl : Flag n → Prop, Nat.card {u // A u} = 2 * diskVolume D ∧
      Nat.card {u // B u} = 2 * diskVolume E ∧
      Nat.card {u // comp (representative M) u = comp (representative M) t ∧ bl u} = 2 * k ∧
      Nat.card {u // comp (representative M) u = comp (representative M) t ∧ ¬ bl u} = 2 * l ∧
      (t.2 = false → Sides (representative M) (comp (representative M) t) A B bl) ∧
      (t.2 = true → Sides (representative M) (comp (representative M) t) B A (fun u => ¬ bl u)) := by
  have hkl := cut_pos h
  have hSF := side_facts ht M
  unfold CutAt at h
  generalize representative M = N at h hSF ⊢
  obtain ⟨g, hg, i₀, hi₀, h0⟩ := h
  obtain ⟨G, ga, gp, gw, gs, gb, gf, gn⟩ := glue_exists hkl w D E
  obtain ⟨al, ph, c, hal, hph, hc, hS⟩ := glue_sphere hkl w D E
  have hcol : Col G.gFlip G.gNext (ringCrossed D E) c := by
    have h1 := (hS (.inr (⟨0, hkl⟩, true)) trivial (hc _ _)).col
    rwa [show (al : RingDart D E → RingDart D E) = G.gFlip from
      funext fun y => (hal y).trans (gf y).symm,
      show (ph : RingDart D E → RingDart D E) = G.gNext from
      funext fun y => (hph y).trans (gn y).symm] at h1
  have hgG : Iso (tutteFlip N) (tutteNext N) (linkSide N) G.gFlip G.gNext (ringCrossed D E) g :=
    ⟨fun y => (hg.flip y).trans (gf _).symm, fun y => (hg.face y).trans (gn _).symm, hg.cross⟩
  have hcolor : ∀ y, P70.sideColor N y = (t.2 ^^ c (g y)) := by
    refine congrFun (col_unique hSF.conn (side_col N) ((hcol.pull hgG).xor t.2)
      (x := .inl t) ?_)
    change (!t.2) = (t.2 ^^ c (g (.inl t)))
    rw [h0, hc]; cases t.2 <;> rfl
  have hbx : ∀ i, ¬ ringCrossed D E (.inl (G.base i)) := fun i => base_uncrossed (gb i)
  have hcb : ∀ i, c (.inl (G.base i)) = w.val i := by
    intro i
    have h1 := hcol.1 (.inr (i, !G.w i))
    rw [G.gNext_diff] at h1
    rw [← h1, ← gw]
    cases G.w i <;> exact hc _ _
  have hcr : ∀ u, ringCrossed D E (g (.inl u)) := fun u => (hg.cross _).mp ⟨u, rfl⟩
  have hncr : ∀ q, ¬ ringCrossed D E (g (.inr q)) := fun q h => by
    obtain ⟨u, hu⟩ := (hg.cross _).mpr h; cases hu
  have hpl : ∀ x, (G.p x).isLeft = x.isLeft := by rw [gp]; rintro (x | x) <;> rfl
  have hal' : ∀ x, (G.a x).isLeft = x.isLeft := by rw [ga]; rintro (x | x) <;> rfl
  have hout : ∀ u x, g (.inl u) = .inl x →
      (∃ x', g (.inl (seam N u)) = .inl x' ∧ x'.isLeft = x.isLeft) ∧
      ∃ x', g (.inr (triangleOf N u)) = .inl x' ∧ x'.isLeft = x.isLeft := by
    intro u x hx
    have h1 : ∀ i, G.base i ≠ x := by
      rintro i rfl; exact hbx i (hx ▸ hcr u)
    have e1 : g (tutteNext N (.inl u)) = .inl (G.p x) := by
      rw [hgG.face, hx, G.gNext_out x h1]
    have e2 : g (tutteNext N (tutteNext N (.inl u))) = .inl (G.p (G.p x)) := by
      rw [hgG.face, e1, G.gNext_out _ (G.p_out x h1)]
    rcases next_cases N u with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [h2] at e1 e2; rw [h3] at e2
      exact ⟨⟨_, e1, hpl _⟩, _, e2, by rw [hpl, hpl]⟩
    · rw [h2] at e1 e2; rw [h3] at e2
      exact ⟨⟨_, e2, by rw [hpl, hpl]⟩, _, e1, hpl _⟩
  have hin : ∀ u i b, g (.inl u) = .inr (i, b) →
      (∃ b', g (.inl (seam N u)) = .inr (i, b')) ∧ g (.inr (triangleOf N u)) = .inl (G.base i) := by
    intro u i b hx
    have e1 : g (tutteNext N (.inl u)) = G.gNext (.inr (i, b)) := by rw [hgG.face, hx]
    have e2 : g (tutteNext N (tutteNext N (.inl u))) = G.gNext (G.gNext (.inr (i, b))) := by
      rw [hgG.face, e1]
    have hb : b = G.w i ∨ b = !G.w i := by cases b <;> cases G.w i <;> simp
    rcases next_cases N u with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2] at e1 e2 <;> rw [h3] at e2 <;>
      rcases hb with rfl | rfl
    · rw [G.gNext_same] at e1 e2; rw [G.gNext_diff] at e2; exact ⟨⟨_, e1⟩, e2⟩
    · rw [G.gNext_diff] at e1; exact (hbx i (e1 ▸ hcr _)).elim
    · rw [G.gNext_same] at e1; exact (hncr _ (by rw [e1]; trivial)).elim
    · rw [G.gNext_diff] at e1 e2; rw [G.gNext_base] at e2; exact ⟨⟨_, e2⟩, e1⟩
  let ring : Flag n → Prop := fun u => ∃ y, g (.inl u) = .inr y
  have r1 : ∀ u, ring u → ring (across N.1.val 1 u) := by
    rintro u ⟨⟨i, b⟩, hy⟩
    have h1 := hgG.flip (.inl u)
    rw [hy] at h1
    change g (.inl (across N.1.val 1 u)) = _ at h1
    cases b
    · exact ⟨_, h1⟩
    · exact ⟨_, h1⟩
  have rS : ∀ u, ring u → ring (seam N u) := by
    rintro u ⟨⟨i, b⟩, hy⟩
    obtain ⟨⟨b', h1⟩, -⟩ := hin u i b hy
    exact ⟨_, h1⟩
  have hring : ∀ u, comp N u = comp N t ↔ ring u := by
    intro u
    constructor
    · intro hu
      have h1 := P70.reachable_invariant (interfaceGraph N.1.val N.2) ring (fun a b hab => ?_)
        (SimpleGraph.ConnectedComponent.exact hu)
      · rw [h1]; exact ⟨_, h0⟩
      · have h2 : ∀ a, ring (across N.1.val 1 a) = ring a := fun a => propext
          ⟨fun h => by have := r1 _ h; rwa [P70.across_involutive] at this, r1 a⟩
        have h3 : ∀ a, ring (seam N a) = ring a := fun a => propext
          ⟨fun h => by have := rS _ h; rwa [P70.seam_involutive] at this, rS a⟩
        rcases hab.2 with (h | h) | (h | h)
        · rw [← h, h2]
        · rw [← h]; exact (h3 a).symm
        · rw [← h, h2]
        · rw [← h]; exact h3 b
    · have hstep : ∀ i u, g (.inl u) = .inr (i, true) → comp N u = comp N t →
          ∀ b u', g (.inl u') = .inr (G.s i, b) → comp N u' = comp N t := by
        intro i u hu hc1 b u' hu'
        have e1 : g (.inl (across N.1.val 1 u)) = .inr (G.s i, false) := by
          have h1 := hgG.flip (.inl u)
          rw [hu] at h1; exact h1
        have e2 : comp N (across N.1.val 1 u) = comp N t := by
          rw [← hc1]
          exact SimpleGraph.ConnectedComponent.sound
            (SimpleGraph.Adj.reachable ⟨P70.across_ne _ _ _, Or.inr (Or.inl rfl)⟩)
        cases b
        · rwa [Sum.inl.inj (g.injective (hu'.trans e1.symm))]
        · obtain ⟨⟨b', e3⟩, -⟩ := hin _ _ _ e1
          have hb' : b' = true := by
            by_contra hb
            rw [Bool.not_eq_true] at hb
            rw [hb, ← e1] at e3
            exact P70.seam_ne N _ (Sum.inl.inj (g.injective e3))
          rw [hb', ← hu'] at e3
          rw [← Sum.inl.inj (g.injective e3)]
          exact (P70.seam_component N _).trans e2
      have hall : ∀ i u, g (.inl u) = .inr (i, true) → comp N u = comp N t := by
        intro i
        refine G.ind_fwd (Q := fun i => ∀ u, g (.inl u) = .inr (i, true) → comp N u = comp N t)
          (j := i₀) (fun i hi u hu => ?_) (fun u hu => ?_) i
        · obtain ⟨v, hv⟩ := (hg.cross (g.symm (.inr (i, true)))).mpr (by rw [Equiv.apply_symm_apply]; trivial)
          have hv' : g (.inl v) = .inr (i, true) := by rw [← hv, Equiv.apply_symm_apply]
          exact hstep i v hv' (hi v hv') true u hu
        · rw [Sum.inl.inj (g.injective (hu.trans h0.symm))]
      rintro ⟨⟨i, b⟩, hy⟩
      obtain ⟨j, rfl⟩ := G.s.surjective i
      obtain ⟨v, hv⟩ := (hg.cross (g.symm (.inr (j, true)))).mpr (by rw [Equiv.apply_symm_apply]; trivial)
      have hv' : g (.inl v) = .inr (j, true) := by rw [← hv, Equiv.apply_symm_apply]
      exact hstep j v hv' (hall j v hv') b u hy
  let P : Bool → Flag n → Prop := fun σ u => ∃ x, g (.inl u) = .inl x ∧ x.isLeft = σ
  let bl : Flag n → Prop := fun u => ∃ x, g (.inr (triangleOf N u)) = .inl x ∧ x.isLeft = true
  have hP1 : ∀ σ u, P σ u → P σ (across N.1.val 1 u) := by
    rintro σ u ⟨x, hx, hs⟩
    have h1 := hgG.flip (.inl u)
    rw [hx] at h1
    exact ⟨_, h1, (hal' x).trans hs⟩
  have hPS : ∀ σ u, P σ u → P σ (seam N u) := by
    rintro σ u ⟨x, hx, hs⟩
    obtain ⟨⟨x', h1, h2⟩, -⟩ := hout u x hx
    exact ⟨x', h1, h2.trans hs⟩
  have hPr : ∀ σ u, P σ u → ¬ ring u := by
    rintro σ u ⟨x, hx, -⟩ ⟨y, hy⟩; rw [hx] at hy; cases hy
  have hbo : ∀ u, bl u → bl (P70.otherSeam N u) := by
    rintro u ⟨x, hx, hs⟩
    have h1 := hgG.flip (.inr (triangleOf N u))
    rw [hx, P70.tutteFlip_triangleOf] at h1
    exact ⟨_, h1, (hal' x).trans hs⟩
  have hPb : ∀ σ u, P σ u → (bl u ↔ σ = true) := by
    rintro σ u ⟨x, hx, hs⟩
    obtain ⟨-, x', h1, h2⟩ := hout u x hx
    constructor
    · rintro ⟨x'', h3, h4⟩
      rw [h1] at h3
      rw [← hs, ← h2, Sum.inl.inj h3, h4]
    · intro h; exact ⟨x', h1, by rw [h2, hs, h]⟩
  have hrb : ∀ u, ring u → ((bl u ↔ c (g (.inr (triangleOf N u))) = true)) := by
    rintro u ⟨⟨i, b⟩, hy⟩
    obtain ⟨-, h1⟩ := hin u i b hy
    rw [h1, hcb, ← base_left (gb i)]
    constructor
    · rintro ⟨x, h2, h3⟩; rw [h1] at h2; rwa [Sum.inl.inj h2]
    · intro h2; exact ⟨_, h1, h2⟩
  have hocc : ∀ u, decide (Occ N u) = (t.2 ^^ c (g (.inr (triangleOf N u)))) :=
    fun u => (base_color N u).symm.trans (hcolor _)
  have hcov : ∀ u, P true u ∨ P false u ∨ ring u := by
    intro u
    rcases hy : g (.inl u) with x | y
    · cases hs : x.isLeft
      · exact Or.inr (Or.inl ⟨x, hy, hs⟩)
      · exact Or.inl ⟨x, hy, hs⟩
    · exact Or.inr (Or.inr ⟨y, hy⟩)
  have hdis : ∀ u, P true u → ¬ P false u := by
    rintro u ⟨x, h1, h2⟩ ⟨x', h3, h4⟩
    rw [h1] at h3; rw [Sum.inl.inj h3, h4] at h2; cases h2
  have hbo' : ∀ u, bl (P70.otherSeam N u) ↔ bl u := fun u =>
    ⟨fun h => by have := hbo _ h; rwa [P70.otherSeam_involutive] at this, hbo u⟩
  have hcard : ∀ {j : ℕ} (F : Disk j) (σ : Bool) (ι : DiskDart F → DiskDart D ⊕ DiskDart E),
      Function.Injective ι → (∀ x, x.isLeft = σ ↔ ∃ d, x = ι d) →
      (∀ d, ringCrossed D E (.inl (ι d)) ↔ diskCrossed F d) →
      Nat.card {u // P σ u} = 2 * diskVolume F := by
    intro j F σ ι hι hσ hx
    rw [← crossed_card F]
    have hd : ∀ d : {d // diskCrossed F d}, ∃ u, g (.inl u) = .inl (ι d.1) := by
      intro d
      obtain ⟨v, hv⟩ := (hg.cross (g.symm (.inl (ι d.1)))).mpr (by
        rw [Equiv.apply_symm_apply]; exact (hx d.1).mpr d.2)
      exact ⟨v, by rw [← hv, Equiv.apply_symm_apply]⟩
    choose f hf using hd
    refine (Nat.card_congr (Equiv.ofBijective
      (fun d => (⟨f d, ι d.1, hf d, (hσ _).mpr ⟨_, rfl⟩⟩ : {u // P σ u})) ⟨?_, ?_⟩)).symm
    · intro d d' hdd
      have h1 : f d = f d' := congrArg Subtype.val hdd
      have h2 := (hf d).symm.trans ((congrArg (fun u => g (.inl u)) h1).trans (hf d'))
      exact Subtype.ext (hι (Sum.inl.inj h2))
    · rintro ⟨u, x, hu, hs⟩
      obtain ⟨d, rfl⟩ := (hσ x).mp hs
      refine ⟨⟨d, (hx d).mp (hu ▸ hcr u)⟩, Subtype.ext ?_⟩
      exact Sum.inl.inj (g.injective ((hf _).trans hu.symm))
  have hrw : ∀ u i b, g (.inl u) = .inr (i, b) → (bl u ↔ w.val i = true) := by
    intro u i b hy
    rw [hrb u ⟨_, hy⟩, (hin u i b hy).2, hcb]
  have hs' : ∀ y : Fin (k+l) × Bool, ∃ u, g (.inl u) = .inr y := by
    intro y
    obtain ⟨v, hv⟩ := (hg.cross (g.symm (.inr y))).mpr (by rw [Equiv.apply_symm_apply]; trivial)
    exact ⟨v, by rw [← hv, Equiv.apply_symm_apply]⟩
  have hper := ring_count (fun u => g (.inl u)) (g.injective.comp Sum.inl_injective) hs' w.val
    (fun u => comp N u = comp N t) bl hring hrw
  have hk : Nat.card {i // w.val i = true} = k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact w.property
  have hl : Nat.card {i // w.val i = false} = l := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; exact word_false w
  refine ⟨P true, P false, bl, hcard D true Sum.inl Sum.inl_injective ?_ (fun _ => Iff.rfl),
    hcard E false Sum.inr Sum.inr_injective ?_ (fun _ => Iff.rfl),
    (hper true _ (fun _ => by simp)).trans (by rw [hk]),
    (hper false _ (fun _ => by simp)).trans (by rw [hl]), fun hb => ?_, fun hb => ?_⟩
  · rintro (x | x) <;> simp
  · rintro (x | x) <;> simp
  · refine ⟨fun u => by rw [hring]; exact hcov u, hdis, fun u h h' => hPr _ u h ((hring u).mp h'),
      fun u h h' => hPr _ u h ((hring u).mp h'), hP1 _, hP1 _, hPS _, hPS _, hbo',
      fun u h => (hPb _ u h).mpr rfl, fun u h h' => by simpa using (hPb _ u h).mp h', fun u h => ?_⟩
    rw [hrb u ((hring u).mp h)]
    have := hocc u
    rw [hb, Bool.false_xor] at this
    rw [← this, decide_eq_true_iff]
  · refine ⟨fun u => by
        rw [hring]
        rcases hcov u with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h), fun u h h' => hdis u h' h,
      fun u h h' => hPr _ u h ((hring u).mp h'),
      fun u h h' => hPr _ u h ((hring u).mp h'), hP1 _, hP1 _, hPS _, hPS _,
      fun u => not_congr (hbo' u), fun u h h' => by simpa using (hPb _ u h).mp h',
      fun u h h' => h' ((hPb _ u h).mpr rfl), fun u h => ?_⟩
    rw [hrb u ((hring u).mp h)]
    have := hocc u
    rw [hb, Bool.true_xor] at this
    rw [← decide_eq_true_iff (p := Occ N u), this, Bool.not_eq_true, Bool.not_eq_true']

#print axioms sides_of_cut
end CriticalFK.P84
