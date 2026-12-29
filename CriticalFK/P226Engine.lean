import CriticalFK.P226Patch
import CriticalFK.P226Restart

/-!
# P226: the engine

`Ridden`: the data of one ordinary path (its stage, its clock, its tests). `Common`: a common piece of two paths, with the change of the
time. `engine`: two ridden paths with a common piece which restart at a common time of this piece go on together after its end, when the
piece since the restart stays in a ball in which the two fields agree.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace CriticalFK.P226

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg)
open IGBlueprint.Lib.N62_8Fin (Sample later)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)
open QuantumZipper (Hbar)

/-- The word of the ordinary path. -/
abbrev wd : Word := Word.adjacent (-1) (-1)

theorem wd_ordered : wd.ordered := (N5_2.ready_of_legal ordinaryWord_legal).1

theorem wd_marks : ∀ m ∈ wd.marks, m = 0 := by
  intro m hm
  rcases (N7_1H.mem_marks _ _).1 hm with h | ⟨a, h1, h2⟩ | ⟨a, h1, h2⟩
  · exact h
  · simp only [Word.adjacent, List.mem_singleton] at h1; rw [← h2, h1]
  · simp only [Word.adjacent, List.mem_singleton] at h1; rw [← h2, h1]

/-- One ordinary path with its clock and its tests. -/
structure Ridden (C : Set Sample) (φ : SphereMap) (X : Stage) (g : HField) (E : ℕ → Set Sph) (p : Curve) (κ : ℝ → ℝ≥0) : Prop where
  path : p = X.path.map φ
  simple : p.Simple
  clk : Clk p φ X 0 1 κ
  test : Tested 4 C wd X g fun i => closure half ∩ φ ⁻¹' E i

variable {C : Set Sample} {φ ψ : SphereMap} {R S V : Set Sph} {X Y : Stage} {gA gB : HField} {F : ℕ → Set Sph} {p q : Curve} {κ ν : ℝ → ℝ≥0}
  {s t τ u σ : ℝ} {χ : ℝ → ℝ}

theorem eta_mem (A : Ridden C φ X gA F p κ) (r : ℝ≥0) : X.η r ∈ Hbar ∧ pt (X.η r) ∈ closure half := by
  have h := N4_1.trace_path_subset A.test.reg.gen (N42_1Fin.mem_path A.test.reg.gen r)
  exact ⟨N1_1.mem_closure_half h, h⟩

theorem Ridden.run (A : Ridden C φ X gA F p κ) (h0 : 0 ≤ t) (h1 : t < 1) : p.run t = φ (pt (X.η (κ t))) := A.clk.run t ⟨h0, h1.le⟩ h1

theorem Ridden.mono (A : Ridden C φ X gA F p κ) (h0 : 0 ≤ s) (hst : s < t) (h1 : t < 1) : κ s < κ t :=
  A.clk.mono s ⟨h0, (hst.trans h1).le⟩ t ⟨h0.trans hst.le, h1.le⟩ hst h1

theorem Ridden.onto (A : Ridden C φ X gA F p κ) (T : ℝ≥0) : ∃ t ∈ Ico (0 : ℝ) 1, κ t = T :=
  A.clk.surj T (A.test.life ▸ ENNReal.coe_lt_top)

/-- The past of the stage is the past of the path. -/
theorem Ridden.past_iff (A : Ridden C φ X gA F p κ) (hφ : InjOn φ (closure half)) (h0 : 0 ≤ t) (h1 : t < 1) {z : ℂ} (hz : z ∈ Hbar) :
    z ∈ X.η '' Icc 0 (κ t) ↔ φ (pt z) ∈ p.run '' Icc 0 t := by
  rw [A.clk.image ⟨h0, h1.le⟩ h1]
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨_, ⟨r, hr, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, he⟩
    exact ⟨r, hr, OnePoint.coe_injective (hφ (eta_mem A r).2 (N27_4Fin.pt_bar hz) he)⟩

/-- A common piece with the change of the time. -/
structure Common (p q : Curve) (s τ u σ : ℝ) (χ : ℝ → ℝ) : Prop where
  s0 : 0 ≤ s
  st : s < τ
  t1 : τ < 1
  u0 : 0 ≤ u
  us : u < σ
  s1 : σ < 1
  mono : StrictMonoOn χ (Icc s τ)
  zero : χ s = u
  one : χ τ = σ
  run : ∀ t ∈ Icc s τ, q.run (χ t) = p.run t
  onto : ∀ v ∈ Icc u σ, ∃ t ∈ Icc s τ, χ t = v

theorem exists_common (hp : p.Simple) (hq : q.Simple) (s0 : 0 ≤ s) (st : s < τ) (t1 : τ < 1) (u0 : 0 ≤ u) (us : u < σ) (s1 : σ < 1)
    (h : p.part s τ = q.part u σ) : ∃ χ, Common p q s τ u σ χ := by
  obtain ⟨φ₁, h1⟩ := part_param hp s0 st t1.le
  obtain ⟨φ₂, h2⟩ := part_param hq u0 us s1.le
  have hsurj : ∀ t : ℝ, ∃ r, t ∈ Icc s τ → r ∈ Icc (0 : ℝ) 1 ∧ φ₁ r = t := fun t => by
    by_cases ht : t ∈ Icc s τ
    · obtain ⟨r, h3, h4⟩ := h1.surj ht; exact ⟨r, fun _ => ⟨h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose ω hω using hsurj
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e0 : ω s = 0 := by
    obtain ⟨h3, h4⟩ := hω s ⟨le_rfl, st.le⟩; exact h1.mono.injOn h3 h01 (h4.trans h1.zero.symm)
  have e1 : ω τ = 1 := by
    obtain ⟨h3, h4⟩ := hω τ ⟨st.le, le_rfl⟩; exact h1.mono.injOn h3 h11 (h4.trans h1.one.symm)
  refine ⟨fun t => φ₂ (ω t), s0, st, t1, u0, us, s1, fun a ha b hb hab => ?_, ?_, ?_, fun t ht => ?_, fun v hv => ?_⟩
  · refine h2.mono (hω a ha).1 (hω b hb).1 ?_
    by_contra hn
    have := h1.mono.monotoneOn (hω b hb).1 (hω a ha).1 (not_lt.1 hn)
    rw [(hω a ha).2, (hω b hb).2] at this
    exact absurd hab (not_lt.2 this)
  · show φ₂ (ω s) = u
    rw [e0, h2.zero]
  · show φ₂ (ω τ) = σ
    rw [e1, h2.one]
  · show q.run (φ₂ (ω t)) = p.run t
    obtain ⟨h3, h4⟩ := hω t ht
    rw [h2.run _ h3, ← h, ← h1.run _ h3, h4]
  · obtain ⟨r, h3, h4⟩ := h2.surj hv
    have h5 : φ₁ r ∈ Icc s τ := by
      constructor
      · rw [← h1.zero]; exact h1.mono.monotoneOn h01 h3 h3.1
      · rw [← h1.one]; exact h1.mono.monotoneOn h3 h11 h3.2
    refine ⟨φ₁ r, h5, ?_⟩
    show φ₂ (ω (φ₁ r)) = v
    rw [h1.mono.injOn (hω _ h5).1 h3 (hω _ h5).2, h4]

namespace Common

variable (c : Common p q s τ u σ χ)
include c

theorem mem (ht : t ∈ Icc s τ) : χ t ∈ Icc u σ := by
  constructor
  · rw [← c.zero]; exact c.mono.monotoneOn ⟨le_rfl, c.st.le⟩ ht ht.1
  · rw [← c.one]; exact c.mono.monotoneOn ht ⟨c.st.le, le_rfl⟩ ht.2

theorem t0 (ht : t ∈ Icc s τ) : 0 ≤ t ∧ t < 1 := ⟨c.s0.trans ht.1, ht.2.trans_lt c.t1⟩

theorem v0 (ht : t ∈ Icc s τ) : 0 ≤ χ t ∧ χ t < 1 := ⟨c.u0.trans (c.mem ht).1, (c.mem ht).2.trans_lt c.s1⟩

/-- The two pasts agree off the pieces before the common piece. -/
theorem past_iff (ht : t ∈ Icc s τ) {x : Sph} (hp : x ∉ p.run '' Icc 0 s) (hq : x ∉ q.run '' Icc 0 u) :
    x ∈ p.run '' Icc 0 t ↔ x ∈ q.run '' Icc 0 (χ t) := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    have h1 : s ≤ r := by by_contra hn; exact hp ⟨r, ⟨hr.1, (not_le.1 hn).le⟩, rfl⟩
    have h2 : r ∈ Icc s τ := ⟨h1, hr.2.trans ht.2⟩
    exact ⟨χ r, ⟨(c.v0 h2).1, c.mono.monotoneOn h2 ht hr.2⟩, c.run r h2⟩
  · rintro ⟨v, hv, rfl⟩
    have h1 : u ≤ v := by by_contra hn; exact hq ⟨v, ⟨hv.1, (not_le.1 hn).le⟩, rfl⟩
    obtain ⟨r, hr, rfl⟩ := c.onto v ⟨h1, hv.2.trans (c.mem ht).2⟩
    refine ⟨r, ⟨(c.t0 hr).1, ?_⟩, (c.run r hr).symm⟩
    by_contra hn
    exact absurd (c.mono ht hr (not_le.1 hn)) (not_lt.2 hv.2)

end Common

variable {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {Q : ∀ _ : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}
  {M : ℂ → ℂ} {η : ℂ → ℝ} {a₀ : ℂ} {ρ ρ' : ℝ}

/-- The points of the common piece in the two half-planes. -/
theorem match_pt (h : Two φ ψ R S V) (A : Ridden C φ X gA F p κ) (B : Ridden C ψ Y gB F q ν) (c : Common p q s τ u σ χ)
    (hb : ∀ z ∈ ball a₀ ρ, z ∈ Hbar → φ (pt z) ∈ V ∧ M z ∈ Hbar ∧ pt (M z) = tr φ ψ (pt z) ∧ ψ (pt (M z)) = φ (pt z))
    (ht : t ∈ Icc s τ) (hz : X.η (κ t) ∈ ball a₀ ρ) : M (X.η (κ t)) = Y.η (ν (χ t)) := by
  obtain ⟨-, h1, -, h2⟩ := hb _ hz (eta_mem A _).1
  refine OnePoint.coe_injective (h.B.inj (N27_4Fin.pt_bar h1) (eta_mem B _).2 (h2.trans ?_))
  exact (A.run (c.t0 ht).1 (c.t0 ht).2).symm.trans ((c.run t ht).symm.trans (B.run (c.v0 ht).1 (c.v0 ht).2))

/-- After the restart the path is off its past. -/
theorem Ridden.aft (A : Ridden C φ X gA F p κ) (hφ : InjOn φ (closure half)) {t₁ : ℝ} (h0 : 0 ≤ t₁) (h1 : t₁ < t) (h2 : t < 1) :
    X.η (κ t) ∉ X.η '' Icc 0 (κ t₁) := by
  rw [A.past_iff hφ h0 (h1.trans h2) (eta_mem A _).1, ← A.run (h0.trans h1.le) h2]
  rintro ⟨r, hr, e⟩
  exact absurd (A.simple ⟨hr.1, (hr.2.trans_lt (h1.trans h2)).le⟩ ⟨h0.trans h1.le, h2.le⟩ e) (hr.2.trans_lt h1).ne

/-- **The engine.** -/
theorem engine (hC : Loaded 4 C G Q E) (h : Two φ ψ R S V) (A : Ridden C φ X gA F p κ) (B : Ridden C ψ Y gB F q ν)
    (c : Common p q s τ u σ χ) {t₁ : ℝ} (ht₁ : t₁ ∈ Icc s τ) (RA : Re 4 C wd X gA (κ t₁)) (RB : Re 4 C wd Y gB (ν (χ t₁)))
    (hM : Patch M η a₀ ρ) (hf : restrictField (upWin (isOpen_ball (x := a₀) (ε := ρ))) gA = coordField (upWin isOpen_ball) M η (chi 4) gB)
    (hb : ∀ z ∈ ball a₀ ρ, z ∈ Hbar → φ (pt z) ∈ V ∧ M z ∈ Hbar ∧ pt (M z) = tr φ ψ (pt z) ∧ ψ (pt (M z)) = φ (pt z))
    (avA : ∀ z ∈ ball a₀ ρ, z ∈ Hbar → φ (pt z) ∉ p.run '' Icc 0 s) (avB : ∀ z ∈ ball a₀ ρ, z ∈ Hbar → φ (pt z) ∉ q.run '' Icc 0 u)
    (hρ : ρ' < ρ) (near : ∀ t ∈ Icc t₁ τ, ‖X.η (κ t) - a₀‖ ≤ ρ')
    (tip : TipCond M (zipMap X (κ t₁)) (zipMap Y (ν (χ t₁))) (X.η '' Icc 0 (κ t₁)) (Y.η '' Icc 0 (ν (χ t₁))) a₀ (Y.η (ν (χ t₁))) ρ)
    (germ : (∀ z ∈ ball a₀ ρ, z ∈ Hbar → (z ∈ X.η '' Icc 0 (κ t₁) ↔ M z ∈ Y.η '' Icc 0 (ν (χ t₁)))) → ∀ δ > 0, ∃ z ∈ ball (0 : ℂ) δ, z ∈ H ∧
      (zipMap X (κ t₁) z ∈ ball a₀ ρ → M (zipMap X (κ t₁) z) ∈ zipMap Y (ν (χ t₁)) '' H))
    {e m : ℝ} (he : e * e = 1) (hm : 0 ≤ m)
    (hYr : ∀ t ∈ Ioc t₁ τ, ∀ x : ℝ, zipMap X (κ t₁) x = X.η (κ t) → e * x ∈ Icc 0 m)
    (hr : ∀ x : ℝ, e * x ∈ Icc 0 m → ‖zipMap X (κ t₁) x - a₀‖ ≤ ρ' ∧ (x ≠ 0 → zipMap X (κ t₁) x ∉ X.η '' Icc 0 (κ t₁))) :
    Ahead p q τ σ := by
  have inB : ∀ {z : ℂ}, ‖z - a₀‖ ≤ ρ' → z ∈ ball a₀ ρ := fun h => by rw [mem_ball, dist_eq_norm]; exact h.trans_lt hρ
  have mt : ∀ {t : ℝ}, t ∈ Icc t₁ τ → t ∈ Icc s τ := fun ht => ⟨ht₁.1.trans ht.1, ht.2⟩
  have I1 : t₁ ∈ Icc t₁ τ := ⟨le_rfl, ht₁.2⟩
  have I2 : τ ∈ Icc t₁ τ := ⟨ht₁.2, le_rfl⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨ξ, hξ, kξ⟩ := restart_clock A.clk A.simple A.test.reg A.test.life h.A.cont h.A.inj RA (c.t0 ht₁) rfl
  obtain ⟨ζ, hζ, kζ⟩ := restart_clock B.clk B.simple B.test.reg B.test.life h.B.cont h.B.inj RB (c.v0 ht₁) rfl
  obtain ⟨τ₁, hτ₁, e1⟩ := hξ.surj (t := τ) ⟨ht₁.2, c.t1.le⟩
  obtain ⟨τ₂, hτ₂, e2⟩ := hζ.surj (t := σ) ⟨(c.mem ht₁).2, c.s1.le⟩
  have l1 : τ₁ < 1 := lt_of_le_of_ne hτ₁.2 fun e => c.t1.ne (by rw [← e1, e, hξ.one])
  have l2 : τ₂ < 1 := lt_of_le_of_ne hτ₂.2 fun e => c.s1.ne (by rw [← e2, e, hζ.one])
  have mξ : ∀ s ∈ Icc 0 τ₁, ξ s ∈ Icc t₁ τ := fun s hs => by
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.trans hτ₁.2⟩
    constructor
    · rw [← hξ.zero]; exact hξ.mono.monotoneOn h01 hs' hs.1
    · rw [← e1]; exact hξ.mono.monotoneOn hs' hτ₁ hs.2
  have hT : ∀ z ∈ ball a₀ ρ, z ∈ Hbar → (z ∈ X.η '' Icc 0 (κ t₁) ↔ M z ∈ Y.η '' Icc 0 (ν (χ t₁))) := fun z hz hz' => by
    obtain ⟨-, h1, -, h2⟩ := hb z hz hz'
    rw [A.past_iff h.A.inj (c.t0 ht₁).1 (c.t0 ht₁).2 hz', B.past_iff h.B.inj (c.v0 ht₁).1 (c.v0 ht₁).2 h1, h2]
    exact c.past_iff ht₁ (avA z hz hz') (avB z hz hz')
  have hS := strand_of A.test.reg A.test.life wd_ordered wd_marks RA
  have hS' := strand_of B.test.reg B.test.life wd_ordered wd_marks RB
  refine go_on hC hS hS' hM hf hT (match_pt h A B c hb ht₁ (inB (near _ I1))) tip (germ hT) ⟨hτ₁.1, l1⟩ ⟨hτ₂.1, l2⟩ hρ (fun s hs => ?_) he hm
    (fun s hs x hx => ?_) hr (fun v hv hv0 => ?_) (ΦA := φ) (ΦB := ψ) h.A.cont h.B.cont (fun z hz hz' => (hb z hz hz').2.2.2.symm) A.simple B.simple l1 l2
    hξ.cont hξ.mono (fun s hs => ?_) hζ.cont hζ.mono (fun s hs => ?_) (fun s hs => (hξ.run s hs).symm) (fun s hs => (hζ.run s hs).symm) e1 e2 ?_
  · obtain ⟨h1, -, h2⟩ := kξ s ⟨hs.1, hs.2.trans_lt l1⟩
    exact ⟨h1, by rw [h2]; exact near _ (mξ s hs)⟩
  · rcases hs.1.eq_or_lt with h0 | h0
    · have h2 : (later X wd (κ t₁)).path.run 0 = pt 0 := hS.start
      have h1 : value ((later X wd (κ t₁)).path.run s) = 0 := by rw [← h0, h2]; rfl
      have h3 : x = 0 := Complex.ofReal_eq_zero.1 (hx.symm.trans h1)
      rw [h3, mul_zero]; exact ⟨le_rfl, hm⟩
    · refine hYr (ξ s) ⟨?_, (mξ s hs).2⟩ x ?_
      · have := hξ.mono h01 ⟨hs.1, hs.2.trans hτ₁.2⟩ h0; rwa [hξ.zero] at this
      · rw [← hx]; exact (kξ s ⟨hs.1, hs.2.trans_lt l1⟩).2.2
  · have hv1 : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.trans hτ₂.2⟩
    have h1 : χ t₁ < ζ v := by have := hζ.mono h01 hv1 (lt_of_le_of_ne hv.1 (Ne.symm hv0)); rwa [hζ.zero] at this
    have h2 : ζ v ≤ σ := by rw [← e2]; exact hζ.mono.monotoneOn hv1 hτ₂ hv.2
    obtain ⟨t, ht, h3⟩ := c.onto (ζ v) ⟨(c.mem ht₁).1.trans h1.le, h2⟩
    have h4 : t₁ < t := by
      by_contra hn
      exact absurd (c.mono.monotoneOn ht ht₁ (not_lt.1 hn)) (not_le.2 (h3 ▸ h1))
    obtain ⟨s', hs', h5⟩ := hξ.surj (t := t) ⟨h4.le, (c.t0 ht).2.le⟩
    have h6 : s' ≤ τ₁ := by
      by_contra hn
      have := hξ.mono hτ₁ hs' (not_le.1 hn)
      rw [e1, h5] at this
      exact absurd ht.2 (not_le.2 this)
    obtain ⟨-, -, h7⟩ := kξ s' ⟨hs'.1, h6.trans_lt l1⟩
    obtain ⟨h8, -, h9⟩ := kζ v ⟨hv.1, hv.2.trans_lt l2⟩
    refine ⟨s', ⟨hs'.1, h6⟩, h8, ?_, ?_⟩
    · rw [h7, h9, h5, ← h3]; exact (match_pt h A B c hb ht (inB (near _ ⟨h4.le, ht.2⟩))).symm
    · rw [h7, h5]; exact A.aft h.A.inj (c.t0 ht₁).1 h4 (c.t0 ht).2
  · constructor
    · refine (c.t0 ht₁).1.trans ?_
      rw [← hξ.zero]; exact hξ.mono.monotoneOn h01 hs hs.1
    · rw [← hξ.one]; exact hξ.mono.monotoneOn hs h11 hs.2
  · constructor
    · refine (c.v0 ht₁).1.trans ?_
      rw [← hζ.zero]; exact hζ.mono.monotoneOn h01 hs hs.1
    · rw [← hζ.one]; exact hζ.mono.monotoneOn hs h11 hs.2
  · rw [← c.one]; exact (c.run τ (mt I2)).symm

end CriticalFK.P226
