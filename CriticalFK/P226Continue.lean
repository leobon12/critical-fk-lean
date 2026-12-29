import CriticalFK.P226Contact
import CriticalFK.P226Side
import CriticalFK.P226Literature
import IGBlueprint.Lib.N27_5TravelFixed

/-!
# P226: the continuation of two ridden paths

`Turn`: the information at the first common contact. `ahead_common`: two ridden paths go on together after every common piece which ends
before the common end. `grow`: the strict common extension. `portions_eq`: the two portions are equal.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

namespace CriticalFK.P226

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N62_8Fin (Sample later)
open IGBlueprint.Lib.N62_4 (DiskRadii diskRadiiNest)
open QuantumZipper (Hbar)

variable {C : Set Sample} {φ ψ : SphereMap} {R S V : Set Sph} {X Y : Stage} {gA gB : HField} {F : ℕ → Set Sph} {p q : Curve} {κ ν : ℝ → ℝ≥0}
  {s t τ u σ v : ℝ} {χ : ℝ → ℝ}

theorem SameFld.symm (h : Two φ ψ R S V) (hg : SameFld φ ψ V gA gB) : SameFld ψ φ V gB gA := by
  intro W hW hWV
  -- the image window
  have hd := h.symm.ch_diff
  have hi := h.symm.ch_inj
  have hsub : points W ⊆ {z : ℂ | z ∈ H ∧ ψ (pt z) ∈ V} := fun z hz => ⟨hW hz, hWV z hz⟩
  have hm : ∀ z ∈ points W, ch ψ φ z ∈ H ∧ φ (pt (ch ψ φ z)) ∈ V ∧ ch φ ψ (ch ψ φ z) = z := fun z hz => by
    have h1 := h.symm.ch_spec (H_sub (hW hz)) (hWV z hz) (h.symm.ne_pole (hW hz) (hWV z hz))
    have h2 := (h.symm.spec (N27_4Fin.pt_bar (H_sub (hW hz))) (hWV z hz)).2
    refine ⟨h.symm.ch_up (hW hz) (hWV z hz), by rw [h1.1, h2]; exact hWV z hz, ?_⟩
    show value (tr φ ψ (pt (ch ψ φ z))) = z
    rw [h1.1, h.symm.tr_back (N27_4Fin.pt_bar (H_sub (hW hz))) (hWV z hz)]; rfl
  let W' : Window := ⟨{z : ℂ | z ∈ H ∧ φ (pt z) ∈ V}, h.open_over⟩
  have h3 := hg W' (fun z hz => hz.1) fun z hz => hz.2
  have hmW : MapsTo (ch ψ φ) (points W) (points W') := fun z hz => ⟨(hm z hz).1, (hm z hz).2.1⟩
  have h4 := N27_5.pullAdd_restrict_left (U := hWin) (V := W') (E := W) (fun z hz => hz.1) (hd.mono hsub) (hi.mono hsub) hmW
    (continuousOn_const (c := (0 : ℝ))) gA
  rw [← h4, h3, N4_6FieldCompose.pullAdd_comp (U := hWin) (V := W') h.ch_diff h.ch_inj (fun z hz => h.ch_up hz.1 hz.2) continuousOn_const
    (hd.mono hsub) (hi.mono hsub) hmW continuousOn_const, ← N21_2.pullAdd_id_restrict (U := hWin) (V := W) (fun z hz => hW hz) gB]
  refine N4_6FieldRead.pullAdd_congr_on _ (fun z hz => (hm z hz).2.2.symm) fun z _ => ?_
  simp

theorem Common.flip (c : Common p q s τ u σ χ) (hp : p.Simple) (hq : q.Simple) : ∃ χ', Common q p u σ s τ χ' := by
  refine exists_common hq hp c.u0 c.us c.s1 c.s0 c.st c.t1 (arc_eq hq hp c.u0 c.us c.s1.le c.s0 c.st c.t1.le ?_ ?_)
  · rw [← c.run s ⟨le_rfl, c.st.le⟩, c.zero]
  · ext z
    constructor
    · rintro ⟨v, hv, rfl⟩
      obtain ⟨t, ht, rfl⟩ := c.onto v hv
      exact ⟨t, ht, (c.run t ht).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨χ t, c.mem ht, c.run t ht⟩

/-- The information at the first common contact of two portions: it is on the same side. -/
def Turn (R : Set Sph) (X Y : Stage) (κ ν : ℝ → ℝ≥0) (p q : Curve) (s t u v : ℝ) : Prop :=
  ∀ τ ∈ Ioo s t, ∀ σ ∈ Ioo u v, p.run τ = q.run σ → p.run τ ∉ R → (∀ r ∈ Ico s τ, p.run r ∈ R) → (∀ r ∈ Ico u σ, q.run r ∈ R) →
    (0 < (X.η (κ τ)).re ↔ 0 < (Y.η (ν σ)).re)

/-- A point of the path off the region is a real point of the stage. -/
theorem Ridden.real_pt (A : Ridden C φ X gA F p κ) (h : Cht φ R) (h0 : 0 ≤ t) (h1 : t < 1) (hR : p.run t ∉ R) : X.η (κ t) = (X.η (κ t)).re := by
  refine real_of ?_
  by_contra hn
  refine hR ?_
  rw [A.run h0 h1, h.mem_iff (eta_mem A _).2, pt_half]
  exact lt_of_le_of_ne (eta_mem A _).1 (Ne.symm hn)

theorem Ridden.real_ne (A : Ridden C φ X gA F p κ) (h : Cht φ R) (h0 : 0 < t) (h1 : t < 1) (hR : p.run t ∉ R) : (X.η (κ t)).re ≠ 0 := fun h2 => by
  have h3 := A.real_pt h h0.le h1 hR
  have h4 : X.η (κ t) = X.η (κ 0) := by rw [h3, h2, A.clk.zero, A.test.reg.gen.1.1]; rfl
  exact (A.mono le_rfl h0 h1).ne' (A.test.reg.inj (show ((κ t : ℝ≥0) : ℝ≥0∞) ≤ X.life from A.test.life ▸ le_top)
    (show ((κ 0 : ℝ≥0) : ℝ≥0∞) ≤ X.life from A.test.life ▸ le_top) h4)

theorem Two.reg (h : Two φ ψ R S V) {x : Sph} (hx : x ∈ V) : x ∈ R ↔ x ∈ S := by
  have h1 : x ∈ R ∩ V ↔ x ∈ S ∩ V := by rw [h.same]
  simpa [hx] using h1

/-- **A common contact is on the same side of both paths.** -/
theorem same_side (h : Two φ ψ R S V) (hg : SameFld φ ψ V gA gB) (A : Ridden C φ X gA F p κ) (B : Ridden C ψ Y gB F q ν)
    (c : Common p q s τ u σ χ) (h1 : τ < t) (h2 : t ≤ 1) (h3 : σ < v) (h4 : v ≤ 1) (he : p.run t = q.run v) (hV : p.run '' Icc s t ⊆ V)
    (hV' : q.run '' Icc u v ⊆ V) (hT : Turn R X Y κ ν p q s t u v) (hR : p.run τ ∉ R) :
    0 < (X.η (κ τ)).re ↔ 0 < (Y.η (ν σ)).re := by
  have I : τ ∈ Icc s τ := ⟨c.st.le, le_rfl⟩
  have hm : p.run τ = q.run σ := by rw [← c.run τ I, c.one]
  have key : ∀ r ∈ Icc s τ, p.run r ∈ V := fun r hr => hV ⟨r, ⟨hr.1, hr.2.trans h1.le⟩, rfl⟩
  have hR' : q.run σ ∉ S := by rw [← hm, ← h.reg (key τ I)]; exact hR
  by_cases hf : ∀ r ∈ Ico s τ, p.run r ∈ R
  · refine hT τ ⟨c.st, h1⟩ σ ⟨c.us, h3⟩ hm hR hf fun r hr => ?_
    obtain ⟨r', hr', rfl⟩ := c.onto r ⟨hr.1, hr.2.le⟩
    rw [c.run r' hr']
    refine hf r' ⟨hr'.1, lt_of_le_of_ne hr'.2 fun e => ?_⟩
    rw [e, c.one] at hr; exact lt_irrefl _ hr.2
  · push Not at hf
    obtain ⟨r, hr, hrR⟩ := hf
    have I1 : r ∈ Icc s τ := ⟨hr.1, hr.2.le⟩
    have c' := c.sub hr
    have a1 := A.real_pt h.A (c.t0 I1).1 (c.t0 I1).2 hrR
    have a2 := A.real_pt h.A (c.t0 I).1 (c.t0 I).2 hR
    have hrR' : q.run (χ r) ∉ S := by rw [c.run r I1, ← h.reg (key r I1)]; exact hrR
    have b1 := B.real_pt h.B (c.v0 I1).1 (c.v0 I1).2 hrR'
    have hσ0 : 0 < σ := c.u0.trans_lt c.us
    have b2 := B.real_pt h.B hσ0.le c.s1 hR'
    have a3 := A.real_ne h.A (c.s0.trans_lt c.st) c.t1 hR
    have b3 := B.real_ne h.B hσ0 c.s1 hR'
    constructor
    · intro h5
      by_contra h6
      exact no_flip h hg A B c' h1 h2 h3 h4 he ((image_mono (Icc_subset_Icc_left hr.1)).trans hV) a1 a2 b1 b2 h5 (lt_of_le_of_ne (not_lt.1 h6) b3)
    · intro h5
      by_contra h6
      obtain ⟨χ', c''⟩ := c'.flip A.simple B.simple
      exact no_flip h.symm (hg.symm h) B A c'' h3 h4 h1 h2 he.symm ((image_mono (Icc_subset_Icc_left (c.mem I1).1)).trans hV') b1 b2 a1 a2 h5
        (lt_of_le_of_ne (not_lt.1 h6) a3)

variable {G : ∀ i : DiskRadii, Word × Fld (diskRadiiNest i).middle.inside → Curve}
  {Q : ∀ _ : DiskRadii, (ℕ → ℝ) × Curve → Curve} {E : ∀ i : DiskRadii, (ℕ → ℝ) × HField → Fld (diskRadiiNest i).middle.inside}

/-- **Two ridden paths go on together before the common end.** -/
theorem ahead_common (hF : Fam F) (hC : Loaded 4 C G Q E) (h : Two φ ψ R S V) (hg : SameFld φ ψ V gA gB) (A : Ridden C φ X gA F p κ)
    (B : Ridden C ψ Y gB F q ν) (c : Common p q s τ u σ χ) (h1 : τ < t) (h2 : t ≤ 1) (h3 : σ < v) (h4 : v ≤ 1) (he : p.run t = q.run v)
    (hV : p.run '' Icc s t ⊆ V) (hV' : q.run '' Icc u v ⊆ V) (hT : Turn R X Y κ ν p q s t u v) : Ahead p q τ σ := by
  have hτV : p.run τ ∈ V := hV ⟨τ, ⟨c.st.le, h1.le⟩, rfl⟩
  by_cases hR : p.run τ ∈ R
  · exact ahead_in hF hC h hg A B c hτV hR
  have hs := same_side h hg A B c h1 h2 h3 h4 he hV hV' hT hR
  have hσ0 : 0 < σ := c.u0.trans_lt c.us
  have hR' : q.run σ ∉ S := by
    have hm : p.run τ = q.run σ := by rw [← c.run τ ⟨c.st.le, le_rfl⟩, c.one]
    rw [← hm, ← h.reg hτV]; exact hR
  have a2 := A.real_pt h.A (c.s0.trans c.st.le) c.t1 hR
  have b2 := B.real_pt h.B hσ0.le c.s1 hR'
  have a3 := A.real_ne h.A (c.s0.trans_lt c.st) c.t1 hR
  have b3 := B.real_ne h.B hσ0 c.s1 hR'
  rcases lt_or_gt_of_ne a3 with h5 | h5
  · have h6 : (Y.η (ν σ)).re < 0 := lt_of_le_of_ne (not_lt.1 fun h6 => absurd (hs.2 h6) (not_lt.2 h5.le)) b3
    exact ahead_contact (e := .left) hC h hg A B c hτV (by simpa [Side.ray, Side.sign] using h5) (by simpa [Side.ray, Side.sign] using h6) a2 b2
  · exact ahead_contact (e := .right) hC h hg A B c hτV (by simpa [Side.ray, Side.sign] using h5) (by simpa [Side.ray, Side.sign] using hs.1 h5) a2 b2

/-- **The common piece grows.** -/
theorem piece_grow (hp : p.Simple) (hq : q.Simple) (c : Common p q s τ u σ χ) (h1 : τ < t) (h2 : t ≤ 1) (h3 : σ < v) (h4 : v ≤ 1)
    (ha : Ahead p q τ σ) : ∃ τ' ∈ Ioc τ t, ∃ σ' ∈ Ioc σ v, p.part s τ' = q.part u σ' := by
  have hσ0 : 0 ≤ σ := c.u0.trans c.us.le
  have hτ0 : 0 ≤ τ := c.s0.trans c.st.le
  -- shorten the new piece
  obtain ⟨τ₁, hτ₁, σ₁, hσ₁, he⟩ := ha
  obtain ⟨φ₁, p1⟩ := part_param hp hτ0 hτ₁.1 hτ₁.2
  obtain ⟨φ₂, p2⟩ := part_param hq hσ0 hσ₁.1 hσ₁.2
  have hnb : ∀ {φ : ℝ → ℝ} {A : Curve} {γ : ℝ → Sph} {a b w : ℝ}, Param A γ φ a b → a < w → ∃ x ∈ Ioo (0 : ℝ) 1, φ x ≤ w := fun {φ A γ a b w} hφ hw => by
    have h5 := (hφ.cont 0 ⟨le_rfl, zero_le_one⟩).preimage_mem_nhdsWithin (t := Iio w) (Iio_mem_nhds (by rw [hφ.zero]; exact hw))
    obtain ⟨ε, hε, h6⟩ := Metric.mem_nhdsWithin_iff.1 h5
    have h7 : 0 < min (ε / 2) (1 / 2) := by positivity
    refine ⟨min (ε / 2) (1 / 2), ⟨h7, (min_le_right _ _).trans_lt (by norm_num)⟩, le_of_lt (h6 ⟨?_, h7.le, (min_le_right _ _).trans (by norm_num)⟩)⟩
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos h7]
    exact (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨x₁, hx₁, k1⟩ := hnb p1 h1
  obtain ⟨x₂, hx₂, k2⟩ := hnb p2 h3
  set x := min x₁ x₂ with hx
  have hx0 : 0 < x := lt_min hx₁.1 hx₂.1
  have hx1 : x < 1 := (min_le_left _ _).trans_lt hx₁.2
  have hxI : x ∈ Icc (0 : ℝ) 1 := ⟨hx0.le, hx1.le⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have m1 : τ < φ₁ x := by have := p1.mono h01 hxI hx0; rwa [p1.zero] at this
  have m2 : σ < φ₂ x := by have := p2.mono h01 hxI hx0; rwa [p2.zero] at this
  have m3 : φ₁ x ≤ t := (p1.mono.monotoneOn hxI ⟨hx₁.1.le, hx₁.2.le⟩ (min_le_left _ _)).trans k1
  have m4 : φ₂ x ≤ v := (p2.mono.monotoneOn hxI ⟨hx₂.1.le, hx₂.2.le⟩ (min_le_right _ _)).trans k2
  refine ⟨φ₁ x, ⟨m1, m3⟩, φ₂ x, ⟨m2, m4⟩, arc_eq hp hq c.s0 (c.st.trans m1) (m3.trans h2) c.u0 (c.us.trans m2) (m4.trans h4) ?_ ?_⟩
  · rw [← c.run s ⟨le_rfl, c.st.le⟩, c.zero]
  · have i1 : p.run '' Icc s τ = q.run '' Icc u σ := by
      ext z
      constructor
      · rintro ⟨r, hr, rfl⟩; exact ⟨χ r, c.mem hr, c.run r hr⟩
      · rintro ⟨r, hr, rfl⟩
        obtain ⟨r', hr', rfl⟩ := c.onto r hr
        exact ⟨r', hr', (c.run r' hr').symm⟩
    have i2 : p.run '' Icc τ (φ₁ x) = q.run '' Icc σ (φ₂ x) := by
      have := (p1.image le_rfl hx0.le hx1.le).symm.trans ((by rw [he] : (p.part τ τ₁).run '' Icc 0 x = (q.part σ σ₁).run '' Icc 0 x).trans
        (p2.image le_rfl hx0.le hx1.le))
      rwa [p1.zero, p2.zero] at this
    rw [← Icc_union_Icc_eq_Icc c.st.le m1.le, ← Icc_union_Icc_eq_Icc c.us.le m2.le, image_union, image_union, i1, i2]

theorem prefix_self' (c : Curve) : c.Prefix c := ⟨1, unitInterval.one_mem, N1_1.part_zero_one c⟩

/-- A prefix of a portion is a portion. -/
theorem prefix_part (hp : p.Simple) (h0 : 0 ≤ s) (h1 : s < t) (h2 : t ≤ 1) {a : Curve} (ha : a.Nontrivial) (hap : a.Prefix (p.part s t)) :
    ∃ τ ∈ Ioc s t, a = p.part s τ := by
  obtain ⟨x, hx, rfl⟩ := hap
  have hx0 := positive_prefix_parameter hx ha
  obtain ⟨φ₁, p1⟩ := part_param hp h0 h1 h2
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have h3 := p1.part hp (N4_5B.simple_part hp h0 h1 h2) h0 h2 le_rfl hx0 hx.2
  rw [p1.zero] at h3
  refine ⟨φ₁ x, ⟨?_, ?_⟩, h3⟩
  · have := p1.mono h01 hx hx0; rwa [p1.zero] at this
  · have := p1.mono.monotoneOn hx h11 hx.2; rwa [p1.one] at this

theorem part_prefix (hp : p.Simple) (h0 : 0 ≤ s) (h1 : s < t) (h2 : t ≤ 1) (h3 : τ ∈ Ioc s t) : (p.part s τ).Prefix (p.part s t) := by
  obtain ⟨φ₁, p1⟩ := part_param hp h0 h1 h2
  obtain ⟨x, hx, rfl⟩ := p1.surj ⟨h3.1.le, h3.2⟩
  have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun e => by rw [← e, p1.zero] at h3; exact lt_irrefl _ h3.1
  refine ⟨x, hx, ?_⟩
  have h4 := p1.part hp (N4_5B.simple_part hp h0 h1 h2) h0 h2 le_rfl hx0 hx.2
  rwa [p1.zero] at h4

/-- **The strict common extension.** -/
theorem grow (hF : Fam F) (hC : Loaded 4 C G Q E) (h : Two φ ψ R S V) (hg : SameFld φ ψ V gA gB) (A : Ridden C φ X gA F p κ)
    (B : Ridden C ψ Y gB F q ν) (s0 : 0 ≤ s) (st : s < t) (t1 : t ≤ 1) (u0 : 0 ≤ u) (uv : u < v) (v1 : v ≤ 1) (he : p.run t = q.run v)
    (hV : p.run '' Icc s t ⊆ V) (hV' : q.run '' Icc u v ⊆ V) (hT : Turn R X Y κ ν p q s t u v) (a : Curve) (ha : a.Nontrivial)
    (hap : a.Prefix (p.part s t)) (haq : a.Prefix (q.part u v)) (np : a ≠ p.part s t) (nq : a ≠ q.part u v) :
    ∃ b : Curve, a.StrictPrefix b ∧ b.Prefix (p.part s t) ∧ b.Prefix (q.part u v) := by
  obtain ⟨τ, hτ, e1⟩ := prefix_part A.simple s0 st t1 ha hap
  obtain ⟨σ, hσ, e2⟩ := prefix_part B.simple u0 uv v1 ha haq
  have h1 : τ < t := lt_of_le_of_ne hτ.2 fun e => np (e ▸ e1)
  have h3 : σ < v := lt_of_le_of_ne hσ.2 fun e => nq (e ▸ e2)
  obtain ⟨χ, c⟩ := exists_common A.simple B.simple s0 hτ.1 (h1.trans_le t1) u0 hσ.1 (h3.trans_le v1) (e1.symm.trans e2)
  obtain ⟨τ', hτ', σ', hσ', e3⟩ := piece_grow A.simple B.simple c h1 t1 h3 v1 (ahead_common hF hC h hg A B c h1 t1 h3 v1 he hV hV' hT)
  refine ⟨p.part s τ', ⟨?_, fun e4 => ?_⟩, part_prefix A.simple s0 st t1 ⟨hτ.1.trans hτ'.1, hτ'.2⟩,
    e3 ▸ part_prefix B.simple u0 uv v1 ⟨hσ.1.trans hσ'.1, hσ'.2⟩⟩
  · rw [e1]; exact part_prefix A.simple s0 (hτ.1.trans hτ'.1) (hτ'.2.trans t1) ⟨hτ.1, hτ'.1.le⟩
  · have h5 := congrArg Curve.finish (e1.symm.trans e4)
    rw [N47_3Fin.run_part_one, N47_3Fin.run_part_one] at h5
    exact hτ'.1.ne (A.simple ⟨s0.trans hτ.1.le, h1.le.trans t1⟩ ⟨s0.trans (hτ.1.trans hτ'.1).le, hτ'.2.trans t1⟩ h5)

/-- **The two portions are equal.** -/
theorem portions_eq (hF : Fam F) (hC : Loaded 4 C G Q E) (h : Two φ ψ R S V) (hg : SameFld φ ψ V gA gB) (A : Ridden C φ X gA F p κ)
    (B : Ridden C ψ Y gB F q ν) (s0 : 0 ≤ s) (st : s < t) (t1 : t ≤ 1) (u0 : 0 ≤ u) (uv : u < v) (v1 : v ≤ 1) (he : p.run t = q.run v)
    (hV : p.run '' Icc s t ⊆ V) (hV' : q.run '' Icc u v ⊆ V) (hT : Turn R X Y κ ν p q s t u v)
    (hin : S11.CommonIncoming (p.part s t) (q.part u v) ∨ (s = 0 ∧ u = 0 ∧ p.start = q.start)) : p.part s t = q.part u v := by
  have hend : (p.part s t).finish = (q.part u v).finish := by rw [N47_3Fin.run_part_one, N47_3Fin.run_part_one]; exact he
  refine PrefixExtensionAssembly_of _ _ (N4_5B.simple_part A.simple s0 st t1) (N4_5B.simple_part B.simple u0 uv v1) hend ?_
    fun a ha hap haq np nq => grow hF hC h hg A B s0 st t1 u0 uv v1 he hV hV' hT a ha hap haq np nq
  rcases hin with hin | ⟨rfl, rfl, hs⟩
  · exact hin
  obtain ⟨τ₁, hτ₁, σ₁, hσ₁, e1⟩ := ahead_source hC h hg A B hs (hV ⟨0, ⟨le_rfl, st.le⟩, rfl⟩)
  -- shorten the common start
  rcases le_or_gt τ₁ t with h1 | h1
  · rcases le_or_gt σ₁ v with h2 | h2
    · exact ⟨p.part 0 τ₁, part_nontrivial A.simple le_rfl hτ₁.1 hτ₁.2, part_prefix A.simple le_rfl st t1 ⟨hτ₁.1, h1⟩,
        e1 ▸ part_prefix B.simple le_rfl uv v1 ⟨hσ₁.1, h2⟩⟩
    · obtain ⟨τ₂, hτ₂, e2⟩ := prefix_part A.simple le_rfl hτ₁.1 hτ₁.2 (part_nontrivial B.simple le_rfl uv v1)
        (e1 ▸ part_prefix B.simple le_rfl hσ₁.1 hσ₁.2 ⟨uv, h2.le⟩)
      exact ⟨q.part 0 v, part_nontrivial B.simple le_rfl uv v1, e2 ▸ part_prefix A.simple le_rfl st t1 ⟨hτ₂.1, hτ₂.2.trans h1⟩, prefix_self' _⟩
  · obtain ⟨σ₂, hσ₂, e2⟩ := prefix_part B.simple le_rfl hσ₁.1 hσ₁.2 (part_nontrivial A.simple le_rfl st t1)
      (e1 ▸ part_prefix A.simple le_rfl hτ₁.1 hτ₁.2 ⟨st, h1.le⟩)
    rcases le_or_gt σ₂ v with h2 | h2
    · exact ⟨p.part 0 t, part_nontrivial A.simple le_rfl st t1, prefix_self' _, e2 ▸ part_prefix B.simple le_rfl uv v1 ⟨hσ₂.1, h2⟩⟩
    · obtain ⟨τ₂, hτ₂, e3⟩ := prefix_part A.simple le_rfl st t1 (part_nontrivial B.simple le_rfl uv v1)
        (e2 ▸ part_prefix B.simple le_rfl hσ₂.1 (hσ₂.2.trans hσ₁.2) ⟨uv, h2.le⟩)
      exact ⟨q.part 0 v, part_nontrivial B.simple le_rfl uv v1, e3 ▸ part_prefix A.simple le_rfl st t1 hτ₂, prefix_self' _⟩

end CriticalFK.P226
