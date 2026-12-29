import CriticalFK.P226Contact
import CriticalFK.P226Cross

/-!
# P226: the start, and the side of a contact

`ahead_source`: two ridden paths with the same start go on together from the start. `no_flip`: after an earlier common point on the
boundary (a contact or the start) a later common contact is not on the right of one path and on the left of the other path, when the
paths meet again later and the fields' domains agree along the first path.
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

variable {C : Set Sample} {φ ψ : SphereMap} {R S V : Set Sph} {X Y : Stage} {gA gB : HField} {F : ℕ → Set Sph} {p q : Curve} {κ ν : ℝ → ℝ≥0}
  {s t τ u σ v : ℝ} {χ ω ω' : ℝ → ℝ} {r r' : ℝ}

theorem Ridden.facts (A : Ridden C φ X gA F p κ) : X.path.start = pt 0 ∧ X.path.finish = pole ∧ X.path.trace ⊆ closure half ∧ X.path.Simple := by
  obtain ⟨f1, f2, f3, f4, -⟩ := A.test.reg.path_facts (A.test.life ▸ ENNReal.zero_lt_top) A.test.life
  exact ⟨f1, f2, f3, f4⟩

/-- The path of the stage runs along the path. -/
theorem Ridden.param (A : Ridden C φ X gA F p κ) (h : Cht φ R) : ∃ ω, Param p (fun s => φ (X.path.run s)) ω 0 1 := by
  obtain ⟨-, -, f3, f4⟩ := A.facts
  exact map_param A.simple le_rfl one_pos le_rfl (h.cont.mono f3) (h.inj.mono f3) f4 (A.path.symm.trans (N1_1.part_zero_one p).symm)

theorem Ridden.path_run (A : Ridden C φ X gA F p κ) (h : Cht φ R) (hω : Param p (fun s => φ (X.path.run s)) ω 0 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (ht : ω r < 1) : X.path.run r = pt (X.η (κ (ω r))) := by
  have h0 : 0 ≤ ω r := by rw [← hω.zero]; exact hω.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ hr hr.1
  exact h.inj (A.facts.2.2.1 (mem_image_of_mem _ hr)) (eta_mem A _).2 ((hω.run r hr).symm.trans (A.run h0 ht))

theorem tr_path (h : Two φ ψ R S V) (A : Ridden C φ X gA F p κ) (B : Ridden C ψ Y gB F q ν) (hω : Param p (fun s => φ (X.path.run s)) ω 0 1)
    (hω' : Param q (fun s => ψ (Y.path.run s)) ω' 0 1) (hr : r ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1) (he : p.run (ω r) = q.run (ω' r'))
    (hV : p.run (ω r) ∈ V) : tr φ ψ (X.path.run r) = Y.path.run r' := by
  have h1 : p.run (ω r) = φ (X.path.run r) := hω.run r hr
  have h2 : q.run (ω' r') = ψ (Y.path.run r') := hω'.run r' hr'
  exact h.tr_eq (A.facts.2.2.1 (mem_image_of_mem _ hr)) (B.facts.2.2.1 (mem_image_of_mem _ hr')) (h1 ▸ hV) (h2.symm.trans (he.symm.trans h1))

theorem Common.sub (c : Common p q s τ u σ χ) (hr : r ∈ Ico s τ) : Common p q r τ (χ r) σ χ := by
  have h1 : r ∈ Icc s τ := ⟨hr.1, hr.2.le⟩
  have h2 : τ ∈ Icc s τ := ⟨c.st.le, le_rfl⟩
  refine ⟨(c.t0 h1).1, hr.2, c.t1, (c.v0 h1).1, by rw [← c.one]; exact c.mono h1 h2 hr.2, c.s1, c.mono.mono (Icc_subset_Icc_left hr.1), rfl, c.one,
    fun t ht => c.run t ⟨hr.1.trans ht.1, ht.2⟩, fun v hv => ?_⟩
  obtain ⟨t, ht, rfl⟩ := c.onto v ⟨(c.mem h1).1.trans hv.1, hv.2⟩
  refine ⟨t, ⟨?_, ht.2⟩, rfl⟩
  by_contra hn
  exact absurd (c.mono ht h1 (not_le.1 hn)) (not_lt.2 hv.1)

/-- **No flip.** -/
theorem no_flip (h : Two φ ψ R S V) (hg : SameFld φ ψ V gA gB) (A : Ridden C φ X gA F p κ) (B : Ridden C ψ Y gB F q ν)
    (c : Common p q s τ u σ χ) (h1 : τ < t) (h2 : t ≤ 1) (h3 : σ < v) (h4 : v ≤ 1) (he : p.run t = q.run v) (hV : p.run '' Icc s t ⊆ V)
    {α₁ α β₁ β : ℝ} (a1 : X.η (κ s) = α₁) (a2 : X.η (κ τ) = α) (b1 : Y.η (ν u) = β₁) (b2 : Y.η (ν σ) = β) (hα : 0 < α) (hβ : β < 0) : False := by
  have I0 : s ∈ Icc s τ := ⟨le_rfl, c.st.le⟩
  have I : τ ∈ Icc s τ := ⟨c.st.le, le_rfl⟩
  obtain ⟨ω, hω⟩ := A.param h.A
  obtain ⟨ω', hω'⟩ := B.param h.B
  have hα₁ : α₁ < α := by
    rcases le_or_gt α₁ 0 with h5 | h5
    · linarith
    · have h6 := A.order (e := .right) (A.mono c.s0 c.st c.t1).le (x := α₁) (y := α) (by simpa [Side.ray, Side.sign] using h5)
        (by simpa [Side.ray, Side.sign] using hα) a1 a2
      simp only [Side.sign, one_mul] at h6
      refine lt_of_le_of_ne h6 fun h7 => (A.mono c.s0 c.st c.t1).ne ?_
      exact A.test.reg.inj (show ((κ s : ℝ≥0) : ℝ≥0∞) ≤ X.life from A.test.life ▸ le_top) (show ((κ τ : ℝ≥0) : ℝ≥0∞) ≤ X.life from A.test.life ▸ le_top)
        (by rw [a1, a2, h7])
  have hβ₁ : β < β₁ := by
    rcases le_or_gt 0 β₁ with h5 | h5
    · linarith
    · have h6 := B.order (e := .left) (B.mono c.u0 c.us c.s1).le (x := β₁) (y := β) (by simpa [Side.ray, Side.sign] using h5)
        (by simpa [Side.ray, Side.sign] using hβ) b1 b2
      simp only [Side.sign, neg_mul, one_mul, neg_le_neg_iff] at h6
      refine lt_of_le_of_ne h6 fun h7 => (B.mono c.u0 c.us c.s1).ne ?_
      exact B.test.reg.inj (show ((ν u : ℝ≥0) : ℝ≥0∞) ≤ Y.life from B.test.life ▸ le_top) (show ((ν σ : ℝ≥0) : ℝ≥0∞) ≤ Y.life from B.test.life ▸ le_top)
        (by rw [b1, b2, h7])
  obtain ⟨s', hs', rfl⟩ := hω.surj (t := s) ⟨c.s0, (c.t0 I0).2.le⟩
  obtain ⟨τ', hτ', rfl⟩ := hω.surj (t := τ) ⟨(c.t0 I).1, c.t1.le⟩
  obtain ⟨t', ht', rfl⟩ := hω.surj (t := t) ⟨(c.t0 I).1.trans h1.le, h2⟩
  obtain ⟨u', hu', rfl⟩ := hω'.surj (t := u) ⟨c.u0, (c.us.trans c.s1).le⟩
  obtain ⟨σ', hσ', rfl⟩ := hω'.surj (t := σ) ⟨c.u0.trans c.us.le, c.s1.le⟩
  obtain ⟨v', hv', rfl⟩ := hω'.surj (t := v) ⟨(c.u0.trans c.us.le).trans h3.le, h4⟩
  have k1 := (hω.mono.lt_iff_lt hs' hτ').1 c.st
  have k2 := (hω.mono.lt_iff_lt hτ' ht').1 h1
  have k3 := (hω'.mono.lt_iff_lt hu' hσ').1 c.us
  have k4 := (hω'.mono.lt_iff_lt hσ' hv').1 h3
  have hVt : ∀ r ∈ Icc s' t', r ∈ Icc (0 : ℝ) 1 ∧ p.run (ω r) ∈ V := fun r hr => by
    have h5 : r ∈ Icc (0 : ℝ) 1 := ⟨hs'.1.trans hr.1, hr.2.trans ht'.2⟩
    exact ⟨h5, hV ⟨_, ⟨hω.mono.monotoneOn hs' h5 hr.1, hω.mono.monotoneOn h5 ht' hr.2⟩, rfl⟩⟩
  obtain ⟨-, fA2, fA3, fA4⟩ := A.facts
  obtain ⟨-, fB2, fB3, fB4⟩ := B.facts
  have pV : p.run (ω τ') ∈ V := (hVt τ' ⟨k1.le, k2.le⟩).2
  have hend := tr_end h A B c I pV
  rw [a2, c.one, b2] at hend
  -- the patch at the contact
  obtain ⟨ρ, hρ, -, M, η, -, -, hb, hmo⟩ := h.exists_patch hg (a₀ := (α : ℂ)) (real_mem α) (by
    have h5 := pV; rw [A.run (c.t0 I).1 c.t1, a2] at h5; exact h5) (by rw [hend]; exact OnePoint.coe_ne_infty _) one_pos
  have hMα : M α = β := by
    obtain ⟨-, -, h5, -⟩ := hb _ (mem_ball_self hρ) (real_mem α)
    exact OnePoint.coe_injective (h5.trans hend)
  refine no_turn fA4 fB4 fA2 fB2 fA3 fB3 hs'.1 k1 k2 ht'.2 hu'.1 k3 k4 hv'.2 (α₁ := α₁) (α := α) (β₁ := β₁) (β := β)
    (by rw [A.path_run h.A hω hs' (c.t0 I0).2, a1]; rfl) (by rw [A.path_run h.A hω hτ' c.t1, a2]; rfl)
    (by rw [B.path_run h.B hω' hu' (c.us.trans c.s1), b1]; rfl) (by rw [B.path_run h.B hω' hσ' c.s1, b2]; rfl) hα₁ hβ₁
    (Θ := tr φ ψ) (Z := closure half ∩ φ ⁻¹' V) h.tr_cont h.tr_inj (fun z hz => (h.spec hz.1 hz.2).1) ?_ ?_ ?_ hend ⟨ρ, hρ, fun z hz hz' => ?_, fun r hr => ?_⟩
  · rintro _ ⟨r, hr, rfl⟩
    obtain ⟨h5, h6⟩ := hVt r hr
    exact ⟨fA3 (mem_image_of_mem _ h5), by have := hω.run r h5; rw [this] at h6; exact h6⟩
  · have key : ∀ r ∈ Icc s' τ', ∀ r' ∈ Icc (0 : ℝ) 1, ω' r' = χ (ω r) → tr φ ψ (X.path.run r) = Y.path.run r' := fun r hr r' hr' h5 => by
      obtain ⟨h6, h7⟩ := hVt r ⟨hr.1, hr.2.trans k2.le⟩
      exact tr_path h A B hω hω' h6 hr' (by rw [h5]; exact (c.run _ ⟨hω.mono.monotoneOn hs' h6 hr.1, hω.mono.monotoneOn h6 hτ' hr.2⟩).symm) h7
    ext z
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      have h6 := (hVt r ⟨hr.1, hr.2.trans k2.le⟩).1
      have h7 := c.mem ⟨hω.mono.monotoneOn hs' h6 hr.1, hω.mono.monotoneOn h6 hτ' hr.2⟩
      obtain ⟨r', hr', h8⟩ := hω'.surj (t := χ (ω r)) ⟨c.u0.trans h7.1, h7.2.trans c.s1.le⟩
      rw [← h8] at h7
      exact ⟨r', ⟨(hω'.mono.le_iff_le hu' hr').1 h7.1, (hω'.mono.le_iff_le hr' hσ').1 h7.2⟩, (key r hr r' hr' h8).symm⟩
    · rintro ⟨r', hr', rfl⟩
      have h6 : r' ∈ Icc (0 : ℝ) 1 := ⟨hu'.1.trans hr'.1, hr'.2.trans hσ'.2⟩
      obtain ⟨t₁, ht₁, h7⟩ := c.onto (ω' r') ⟨hω'.mono.monotoneOn hu' h6 hr'.1, hω'.mono.monotoneOn h6 hσ' hr'.2⟩
      obtain ⟨r, hr, rfl⟩ := hω.surj (t := t₁) ⟨(c.t0 ht₁).1, (c.t0 ht₁).2.le⟩
      have h8 : r ∈ Icc s' τ' := ⟨(hω.mono.le_iff_le hs' hr).1 ht₁.1, (hω.mono.le_iff_le hr hτ').1 ht₁.2⟩
      exact ⟨_, ⟨r, h8, rfl⟩, key r h8 r' h6 h7.symm⟩
  · exact tr_path h A B hω hω' ht' hv' he (hVt t' ⟨(k1.trans k2).le, le_rfl⟩).2
  · exact ⟨N27_4Fin.pt_bar hz, (hb z (by rwa [mem_ball, dist_eq_norm]) hz).1⟩
  · have h5 : (r : ℂ) ∈ ball (α : ℂ) ρ := by
      rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hr.1])]
      linarith [hr.2]
    obtain ⟨-, -, h6, -⟩ := hb _ h5 (real_mem r)
    have h7 := hmo α r (mem_ball_self hρ) h5 hr.1
    rw [hMα, Complex.ofReal_re] at h7
    refine ⟨(M r).re, ?_, h7⟩
    have h8 : (M r).im = 0 := by
      by_contra hn
      have h9 : M r ∈ H := lt_of_le_of_ne (hb _ h5 (real_mem r)).2.1 (Ne.symm hn)
      rw [← pt_half, h6, h.tr_half (N27_4Fin.pt_bar (real_mem r)) (hb _ h5 (real_mem r)).1, pt_half] at h9
      have h10 : (0 : ℝ) < ((r : ℝ) : ℂ).im := h9
      rw [Complex.ofReal_im] at h10; exact lt_irrefl _ h10
    show tr φ ψ (pt (r : ℂ)) = pt (((M r).re : ℝ) : ℂ)
    rw [← h6, ← real_of h8]

variable {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {Q : ∀ _ : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}

theorem Ridden.run_zero (A : Ridden C φ X gA F p κ) : p.run 0 = φ (pt 0) := by
  rw [A.run le_rfl one_pos, A.clk.zero, A.test.reg.gen.1.1]

/-- **Two ridden paths with the same start go on together.** -/
theorem ahead_source (hC : Loaded 4 C G Q E) (h : Two φ ψ R S V) (hg : SameFld φ ψ V gA gB) (A : Ridden C φ X gA F p κ)
    (B : Ridden C ψ Y gB F q ν) (he : p.run 0 = q.run 0) (hV : p.run 0 ∈ V) : Ahead p q 0 0 := by
  have h0 : (0 : ℂ) ∈ Hbar := by have := real_mem 0; rwa [Complex.ofReal_zero] at this
  have ht : tr φ ψ (pt 0) = pt 0 := h.tr_eq (N27_4Fin.pt_bar h0) (N27_4Fin.pt_bar h0) (A.run_zero ▸ hV) (by rw [← B.run_zero, ← he, A.run_zero])
  obtain ⟨ρ, hρ, -, M, η, hM, hf, hb, -⟩ := h.exists_patch hg h0 (A.run_zero ▸ hV) (by rw [ht]; exact OnePoint.coe_ne_infty _) one_pos
  have hM0 : M 0 = 0 := by
    obtain ⟨-, -, h5, -⟩ := hb _ (mem_ball_self hρ) h0
    exact OnePoint.coe_injective (h5.trans ht)
  obtain ⟨ω, hω⟩ := A.param h.A
  obtain ⟨ω', hω'⟩ := B.param h.B
  have one : ∀ {z : ℝ}, z ∈ Icc (0 : ℝ) 0 → z = 0 := fun hz => le_antisymm hz.2 hz.1
  have hv : value (X.path.run 0) = 0 := by rw [show X.path.run 0 = pt 0 from A.facts.1]; rfl
  refine go_on hC (strand_zero A.test.reg A.test.life wd_marks A.test.self) (strand_zero B.test.reg B.test.life wd_marks B.test.self) hM hf
    (fun z hz _ => ?_) hM0 (Or.inl fun x hx => Complex.ofReal_eq_zero.1 hx) (fun δ hδ => ?_) (τ₁ := 0) (τ₂ := 0) (ρ' := ρ / 2) (e := 1) (m := 0)
    ⟨le_rfl, one_pos⟩ ⟨le_rfl, one_pos⟩ (half_lt_self hρ) (fun s hs => ?_) (one_mul 1) le_rfl (fun s hs x hx => ?_) (fun x hx => ?_)
    (fun u hu hu0 => absurd (one hu) hu0) h.A.cont h.B.cont (fun z hz hz' => (hb z hz hz').2.2.2.symm) A.simple B.simple one_pos one_pos
    hω.cont hω.mono (fun s hs => ?_) hω'.cont hω'.mono (fun s hs => ?_) (fun s hs => (hω.run s hs).symm) (fun s hs => (hω'.run s hs).symm) hω.zero hω'.zero he
  · rw [mem_singleton_iff, mem_singleton_iff]
    constructor
    · rintro rfl; exact hM0
    · intro h5; exact hM.inj hz (mem_ball_self hρ) (h5.trans hM0.symm)
  · obtain ⟨z, hz, hz'⟩ := half_ne 0 hδ
    rw [fold_zero] at hz
    exact ⟨z, hz, hz', fun h5 => ⟨_, hM.up z h5 hz', rfl⟩⟩
  · rw [one hs, hv]
    exact ⟨by rw [show X.path.run 0 = pt 0 from A.facts.1]; exact OnePoint.coe_ne_infty _, by rw [sub_self, norm_zero]; exact (half_pos hρ).le⟩
  · rw [one hs, hv] at hx
    rw [Complex.ofReal_eq_zero.1 hx.symm, mul_zero]; exact ⟨le_rfl, le_rfl⟩
  · have h5 : x = 0 := by rw [one_mul] at hx; exact one hx
    rw [h5]
    exact ⟨by rw [Complex.ofReal_zero, sub_self, norm_zero]; exact (half_pos hρ).le, fun h6 => absurd rfl h6⟩
  · have := hω.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ hs hs.1
    have h6 := hω.mono.monotoneOn hs ⟨zero_le_one, le_rfl⟩ hs.2
    rw [hω.zero] at this; rw [hω.one] at h6; exact ⟨this, h6⟩
  · have := hω'.mono.monotoneOn ⟨le_rfl, zero_le_one⟩ hs hs.1
    have h6 := hω'.mono.monotoneOn hs ⟨zero_le_one, le_rfl⟩ hs.2
    rw [hω'.zero] at this; rw [hω'.one] at h6; exact ⟨this, h6⟩

end CriticalFK.P226
