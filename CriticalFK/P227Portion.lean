import CriticalFK.P227Arcs
import CriticalFK.P227UniformArc
import CriticalFK.P226Random

/-! P227: P6.13 for two paths, between two marks. Two simple paths which run through the same mark in the same direction
have a common germ there; so the portion between two marks, or from a common source, or to a common target, is the same
as soon as the first boundary directions agree. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Classical
namespace CriticalFK.P227
open S11

variable {P Q : Curve}

theorem simple_part' (h : P.Simple) {s t : ℝ} (h0 : 0 ≤ s) (h1 : s < t) (h2 : t ≤ 1) : (P.part s t).Simple :=
  N4_5B.simple_part h h0 h1 h2

/-- A common part of two simple curves has one change of clock. -/
theorem common_param (hP : P.Simple) (hQ : Q.Simple) {s₁ s₂ u₁ u₂ : ℝ} (h : P.part s₁ s₂ = Q.part u₁ u₂) (a0 : 0 ≤ s₁) (a1 : s₁ < s₂)
    (a2 : s₂ ≤ 1) (b0 : 0 ≤ u₁) (b1 : u₁ < u₂) (b2 : u₂ ≤ 1) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc s₁ s₂) ∧ ContinuousOn φ (Icc s₁ s₂) ∧ φ s₁ = u₁ ∧ φ s₂ = u₂ ∧
      (∀ s ∈ Icc s₁ s₂, Q.run (φ s) = P.run s) ∧
      ∀ σ σ', s₁ ≤ σ → σ < σ' → σ' ≤ s₂ → P.part σ σ' = Q.part (φ σ) (φ σ') := by
  have ht := congrArg Curve.trace h
  rw [N15_1.trace_part _ a0 a1.le a2, N15_1.trace_part _ b0 b1.le b2] at ht
  have hs := congrArg Curve.start h
  rw [N31_6.start_part, N31_6.start_part] at hs
  have hf := congrArg Curve.finish h
  rw [N31_6.finish_part, N31_6.finish_part] at hf
  have hd : 0 < s₂ - s₁ := sub_pos.2 a1
  have hm : ∀ x ∈ Icc (0:ℝ) 1, s₁ + (s₂ - s₁) * x ∈ Icc s₁ s₂ := fun x hx =>
    ⟨by nlinarith [mul_nonneg hd.le hx.1], by nlinarith [mul_le_mul_of_nonneg_left hx.2 hd.le]⟩
  have hI : Icc s₁ s₂ ⊆ unitInterval := Icc_subset_Icc a0 a2
  have hJ : Icc u₁ u₂ ⊆ unitInterval := Icc_subset_Icc b0 b2
  obtain ⟨ψ, hψ⟩ := N59_1Fin.exists_param hQ (γ := fun x => P.run (s₁ + (s₂ - s₁) * x)) (a := u₁) (b := u₂)
    ((P222.continuous_run P).comp (by fun_prop)).continuousOn
    (fun x hx y hy e => by
      have := hP (hI (hm x hx)) (hI (hm y hy)) e
      have h3 : (s₂ - s₁) * x = (s₂ - s₁) * y := by linarith
      exact mul_left_cancel₀ hd.ne' h3)
    (fun x hx => by
      have h1 : P.run (s₁ + (s₂ - s₁) * x) ∈ P.run '' Icc s₁ s₂ := mem_image_of_mem _ (hm x hx)
      rw [ht] at h1; exact image_mono hJ h1)
    ⟨b0, b1.le.trans b2⟩ ⟨b0.trans b1.le, b2⟩ b1.le (by simpa using hs) (by simpa using hf)
  let g : ℝ → ℝ := fun s => (s - s₁) / (s₂ - s₁)
  have hg : ∀ s ∈ Icc s₁ s₂, g s ∈ Icc (0:ℝ) 1 := fun s hs' =>
    ⟨div_nonneg (sub_nonneg.2 hs'.1) hd.le, (div_le_one hd).2 (by linarith [hs'.2])⟩
  have hgm : StrictMono g := fun x y hxy => (div_lt_div_iff_of_pos_right hd).2 (by linarith)
  have hge : ∀ s, s₁ + (s₂ - s₁) * g s = s := fun s => by simp only [g]; rw [mul_div_cancel₀ _ hd.ne']; ring
  have mono : StrictMonoOn (ψ ∘ g) (Icc s₁ s₂) := fun x hx y hy hxy => hψ.mono (hg x hx) (hg y hy) (hgm hxy)
  have cont : ContinuousOn (ψ ∘ g) (Icc s₁ s₂) := hψ.cont.comp (by fun_prop : Continuous g).continuousOn hg
  have e1 : (ψ ∘ g) s₁ = u₁ := by simp [g, hψ.zero]
  have e2 : (ψ ∘ g) s₂ = u₂ := by simp [g, hψ.one, div_self hd.ne']
  have run : ∀ s ∈ Icc s₁ s₂, Q.run ((ψ ∘ g) s) = P.run s := fun s hs' => by
    have := hψ.run (g s) (hg s hs'); simp only [hge] at this; exact this
  refine ⟨ψ ∘ g, mono, cont, e1, e2, run, fun σ σ' h1 h2 h3 => ?_⟩
  have m1 : σ ∈ Icc s₁ s₂ := ⟨h1, h2.le.trans h3⟩
  have m2 : σ' ∈ Icc s₁ s₂ := ⟨h1.trans h2.le, h3⟩
  have lo : 0 ≤ (ψ ∘ g) σ := b0.trans (e1 ▸ mono.monotoneOn ⟨le_rfl, a1.le⟩ m1 h1)
  have hi : (ψ ∘ g) σ' ≤ 1 := (e2 ▸ mono.monotoneOn m2 ⟨a1.le, le_rfl⟩ h3).trans b2
  have lt := mono m1 m2 h2
  refine N6_4.eq_of_trace (simple_part' hP (a0.trans h1) h2 (h3.trans a2)) (simple_part' hQ lo lt hi) ?_ ?_ ?_
  · rw [N15_1.trace_part _ (a0.trans h1) h2.le (h3.trans a2), N15_1.trace_part _ lo lt.le hi]
    have hsub : Icc σ σ' ⊆ Icc s₁ s₂ := Icc_subset_Icc h1 h3
    have him : (ψ ∘ g) '' Icc σ σ' = Icc ((ψ ∘ g) σ) ((ψ ∘ g) σ') := by
      refine Subset.antisymm ?_ (intermediate_value_Icc h2.le (cont.mono hsub))
      rintro _ ⟨s, hs', rfl⟩
      exact ⟨mono.monotoneOn m1 (hsub hs') hs'.1, mono.monotoneOn (hsub hs') m2 hs'.2⟩
    rw [← him, image_image]
    exact image_congr fun s hs' => (run s (hsub hs')).symm
  · rw [N31_6.start_part, N31_6.start_part, run σ m1]
  · rw [N31_6.finish_part, N31_6.finish_part, run σ' m2]

/-- The same way out of the points at times s, u; the same way into the points at times t, v. -/
def GermOut (P Q : Curve) (s u : ℝ) : Prop := ∃ s' u', s < s' ∧ s' ≤ 1 ∧ u < u' ∧ u' ≤ 1 ∧ P.part s s' = Q.part u u'
def GermIn (P Q : Curve) (t v : ℝ) : Prop := ∃ s' u', 0 ≤ s' ∧ s' < t ∧ 0 ≤ u' ∧ u' < v ∧ P.part s' t = Q.part u' v

theorem GermOut.symm {s u : ℝ} (h : GermOut P Q s u) : GermOut Q P u s := by
  obtain ⟨s', u', h1, h2, h3, h4, h5⟩ := h; exact ⟨u', s', h3, h4, h1, h2, h5.symm⟩

theorem GermIn.symm {s u : ℝ} (h : GermIn P Q s u) : GermIn Q P u s := by
  obtain ⟨s', u', h1, h2, h3, h4, h5⟩ := h; exact ⟨u', s', h3, h4, h1, h2, h5.symm⟩

theorem GermOut.small (hP : P.Simple) (hQ : Q.Simple) {s t u v : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (h : GermOut P Q s u) (hst : s < t) (huv : u < v) :
    ∃ s' ∈ Ioc s t, ∃ u' ∈ Ioc u v, s' ≤ 1 ∧ u' ≤ 1 ∧ P.part s s' = Q.part u u' := by
  obtain ⟨s', u', h1, h2, h3, h4, h5⟩ := h
  obtain ⟨φ, m, c, e1, e2, -, hp⟩ := common_param hP hQ h5 hs h1 h2 hu h3 h4
  have hc : ∀ᶠ x in 𝓝[>] s, φ x < v ∧ x < t ∧ x ∈ Ioc s s' := by
    have h6 : Tendsto φ (𝓝[Icc s s'] s) (𝓝 u) := e1 ▸ c s ⟨le_rfl, h1.le⟩
    have h7 : 𝓝[>] s ≤ 𝓝[Icc s s'] s := by
      refine le_inf inf_le_left (le_principal_iff.2 (mem_of_superset (Ioc_mem_nhdsGT h1) Ioc_subset_Icc_self))
    filter_upwards [(h6.mono_left h7).eventually (gt_mem_nhds huv), Ioo_mem_nhdsGT hst, Ioc_mem_nhdsGT h1] with x x1 x2 x3
    exact ⟨x1, x2.2, x3⟩
  obtain ⟨x, x1, x2, x3⟩ := hc.exists
  have x4 : u < φ x := e1 ▸ m ⟨le_rfl, h1.le⟩ ⟨x3.1.le, x3.2⟩ x3.1
  refine ⟨x, ⟨x3.1, x2.le⟩, φ x, ⟨x4, x1.le⟩, x3.2.trans h2, ?_, ?_⟩
  · exact (e2 ▸ m.monotoneOn ⟨x3.1.le, x3.2⟩ ⟨h1.le, le_rfl⟩ x3.2 : φ x ≤ u').trans h4
  · have := hp s x le_rfl x3.1 x3.2; rwa [e1] at this

theorem GermIn.small (hP : P.Simple) (hQ : Q.Simple) {s t u v : ℝ} (ht : t ≤ 1) (hv : v ≤ 1) (h : GermIn P Q t v) (hst : s < t) (huv : u < v) :
    ∃ s' ∈ Ico s t, ∃ u' ∈ Ico u v, 0 ≤ s' ∧ 0 ≤ u' ∧ P.part s' t = Q.part u' v := by
  obtain ⟨s', u', h1, h2, h3, h4, h5⟩ := h
  obtain ⟨φ, m, c, e1, e2, -, hp⟩ := common_param hP hQ h5 h1 h2 ht h3 h4 hv
  have hc : ∀ᶠ x in 𝓝[<] t, u < φ x ∧ s < x ∧ x ∈ Ico s' t := by
    have h6 : Tendsto φ (𝓝[Icc s' t] t) (𝓝 v) := e2 ▸ c t ⟨h2.le, le_rfl⟩
    have h7 : 𝓝[<] t ≤ 𝓝[Icc s' t] t := by
      refine le_inf inf_le_left (le_principal_iff.2 (mem_of_superset (Ico_mem_nhdsLT h2) Ico_subset_Icc_self))
    filter_upwards [(h6.mono_left h7).eventually (lt_mem_nhds huv), Ioo_mem_nhdsLT hst, Ico_mem_nhdsLT h2] with x x1 x2 x3
    exact ⟨x1, x2.1, x3⟩
  obtain ⟨x, x1, x2, x3⟩ := hc.exists
  have x4 : φ x < v := e2 ▸ m ⟨x3.1, x3.2.le⟩ ⟨h2.le, le_rfl⟩ x3.2
  refine ⟨x, ⟨x2.le, x3.2⟩, φ x, ⟨x1.le, x4⟩, h1.trans x3.1, ?_, ?_⟩
  · exact h3.trans (e1 ▸ m.monotoneOn ⟨le_rfl, h2.le⟩ ⟨x3.1, x3.2.le⟩ x3.1 : u' ≤ φ x)
  · have := hp x t x3.1 x3.2 le_rfl; rwa [e2] at this

/-- An initial arc of a simple curve is a prefix. -/
theorem prefix_of_sub {c g : Curve} (hc : c.Simple) (hg : g.Simple) (h : c.trace ⊆ g.trace) (hs : c.start = g.start) : c.Prefix g := by
  obtain ⟨x, hx, y, hy, -, e, hx', -⟩ := sub_arc hc hg h
  have : x = 0 := hg hx ⟨le_rfl, zero_le_one⟩ (hx'.trans hs)
  subst this
  exact ⟨y, hy, e.symm⟩

theorem nontrivial_part (hP : P.Simple) {s t : ℝ} (h0 : 0 ≤ s) (h1 : s < t) (h2 : t ≤ 1) : (P.part s t).Nontrivial := by
  show (P.part s t).trace.Nontrivial
  rw [N15_1.trace_part _ h0 h1.le h2]
  exact ⟨_, ⟨s, ⟨le_rfl, h1.le⟩, rfl⟩, _, ⟨t, ⟨h1.le, le_rfl⟩, rfl⟩, fun e => h1.ne (hP ⟨h0, h1.le.trans h2⟩ ⟨h0.trans h1.le, h2⟩ e)⟩

theorem simple_rev {c : Curve} (h : c.Simple) : c.rev.Simple := (rev_facts h).1

theorem common_incoming (hP : P.Simple) (hQ : Q.Simple) {s t u v : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (h : GermOut P Q s u) (hst : s < t) (huv : u < v)
    (ht : t ≤ 1) (hv : v ≤ 1) : CommonIncoming (P.part s t) (Q.part u v) := by
  obtain ⟨s', hs', u', hu', h1, h2, e⟩ := h.small hP hQ hs hu hst huv
  refine ⟨P.part s s', nontrivial_part hP hs hs'.1 h1, P226.part_prefix hP hs hst ht hs', ?_⟩
  rw [e]; exact P226.part_prefix hQ hu huv hv hu'

theorem common_terminal (hP : P.Simple) (hQ : Q.Simple) {s t u v : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) (h : GermIn P Q t v) (hst : s < t) (huv : u < v)
    (ht : t ≤ 1) (hv : v ≤ 1) : CommonTerminal (P.part s t) (Q.part u v) := by
  obtain ⟨s', hs', u', hu', h1, h2, e⟩ := h.small hP hQ ht hv hst huv
  have key : ∀ {R : Curve}, R.Simple → ∀ {a b c : ℝ}, 0 ≤ a → a ≤ b → b < c → c ≤ 1 → (R.part b c).rev.Prefix (R.part a c).rev := by
    intro R hR a b c ha hab hbc hc
    have s1 := simple_part' hR (ha.trans hab) hbc hc
    have s2 := simple_part' hR ha (hab.trans_lt hbc) hc
    refine prefix_of_sub (simple_rev s1) (simple_rev s2) ?_ ?_
    · rw [(rev_facts s1).2, (rev_facts s2).2, N15_1.trace_part _ (ha.trans hab) hbc.le hc, N15_1.trace_part _ ha (hab.trans hbc.le) hc]
      exact image_mono (Icc_subset_Icc_left hab)
    · rw [N31_6.start_rev, N31_6.start_rev, N31_6.finish_part, N31_6.finish_part]
  refine ⟨P.part s' t, nontrivial_part hP h1 hs'.2 ht, key hP hs hs'.1 hs'.2 ht, ?_⟩
  rw [e]; exact key hQ hu hu'.1 hu'.2 hv

/-- The conclusion of P6.13 for one pair of paths. -/
def Matches (R S : Set Sph) (V : Window) (f g : SphereMap) (P Q : Curve) : Prop :=
  ∀ s t u v : ℝ, MatchingInside R S V f g P Q s t u v → P.part s t = Q.part u v

theorem portion_eq {R S : Set Sph} {V : Window} {f g : SphereMap} (H : Matches R S V f g P Q) (hP : P.Simple) (hQ : Q.Simple)
    {s t u v : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (r1 : P.run '' Icc s t ⊆ onSphere V) (r2 : Q.run '' Icc u v ⊆ onSphere V)
    (h0 : (s = 0 ∧ u = 0 ∧ P.start = Q.start) ∨ GermOut P Q s u) (h1 : (t = 1 ∧ v = 1 ∧ P.finish = Q.finish) ∨ GermIn P Q t v)
    (hd : (s = 0 ∧ u = 0) ∨ firstDirectionIn R f P s t = firstDirectionIn S g Q u v) : P.part s t = Q.part u v := by
  have room : ∀ {c : Curve}, c.trace ⊆ onSphere V → HasRoom V c := fun h => ⟨h, isCompact_Icc.image (P222.continuous_run _)⟩
  refine H s t u v ⟨hs, hst, ht, hu, huv, hv, room ?_, room ?_, ?_, ?_, ?_⟩
  · rw [N15_1.trace_part _ hs hst.le ht]; exact r1
  · rw [N15_1.trace_part _ hu huv.le hv]; exact r2
  · rcases h0 with h | h
    · exact Or.inr h
    · exact Or.inl (common_incoming hP hQ hs hu h hst huv ht hv)
  · rcases h1 with h | h
    · exact Or.inr h
    · exact Or.inl (common_terminal hP hQ hs hu h hst huv ht hv)
  · rcases hd with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

/-! ### The germs at a mark -/

/-- The marker b is run through; the time of its inner point m. -/
theorem point_time (hP : P.Simple) {b : Curve} {m : Sph} (hm : m ∈ b.openTrace) (h : UsesAnchor P b) :
    ∃ s₁ s₂, 0 ≤ s₁ ∧ s₂ ≤ 1 ∧ P.firstTime {m} ∈ Ioo s₁ s₂ ∧ P.part s₁ s₂ = b ∧ P.run (P.firstTime {m}) = m := by
  obtain ⟨s₁, s₂, h0, h1, h2, e⟩ := h
  rw [← e, P222.openTrace_part hP h0 h1 h2] at hm
  obtain ⟨s, hs, hse⟩ := hm
  have hsI : s ∈ unitInterval := ⟨h0.trans hs.1.le, hs.2.le.trans h2⟩
  have : P.firstTime {m} = s := by rw [← hse]; exact P222.firstTime_run hP hsI
  exact ⟨s₁, s₂, h0, h2, by rw [this]; exact hs, e, by rw [this]; exact hse⟩

theorem point_germs (hP : P.Simple) (hQ : Q.Simple) {b : Curve} {m : Sph} (hm : m ∈ b.openTrace) (h : UsesAnchor P b) (h' : UsesAnchor Q b) :
    GermOut P Q (P.firstTime {m}) (Q.firstTime {m}) ∧ GermIn P Q (P.firstTime {m}) (Q.firstTime {m}) := by
  obtain ⟨s₁, s₂, h0, h2, hs, e, hr⟩ := point_time hP hm h
  obtain ⟨u₁, u₂, k0, k2, hu, e', hr'⟩ := point_time hQ hm h'
  set s := P.firstTime {m}
  set u := Q.firstTime {m}
  have h1 : s₁ < s₂ := hs.1.trans hs.2
  have k1 : u₁ < u₂ := hu.1.trans hu.2
  obtain ⟨φ, mo, -, e1, e2, run, hp⟩ := common_param hP hQ (e.trans e'.symm) h0 h1 h2 k0 k1 k2
  have hsI := Ioo_subset_Icc_self hs
  have hφ : φ s = u := by
    have a1 : u₁ ≤ φ s := e1 ▸ mo.monotoneOn ⟨le_rfl, h1.le⟩ hsI hs.1.le
    have a2 : φ s ≤ u₂ := e2 ▸ mo.monotoneOn hsI ⟨h1.le, le_rfl⟩ hs.2.le
    exact hQ ⟨k0.trans a1, a2.trans k2⟩ ⟨k0.trans hu.1.le, hu.2.le.trans k2⟩ ((run s hsI).trans (hr.trans hr'.symm))
  have p1 := hp s s₂ hs.1.le hs.2 le_rfl
  have p2 := hp s₁ s le_rfl hs.1 hs.2.le
  rw [hφ, e2] at p1
  rw [hφ, e1] at p2
  exact ⟨⟨s₂, u₂, hs.2, h2, hu.2, k2, p1⟩, ⟨s₁, u₁, h0, hs.1, k0, hu.1, p2⟩⟩

theorem marker_open (a : Curve) : markerPoint a ∈ a.openTrace := ⟨1 / 2, by norm_num, rfl⟩

theorem open_rev {a : Curve} (ha : a.Simple) : a.rev.openTrace = a.openTrace := by
  have key : ∀ {c : Curve}, c.Simple → c.openTrace = c.trace \ {c.start, c.finish} := fun {c} hc => by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩, ?_⟩
      rintro (h | h)
      · exact ht.1.ne' (hc ⟨ht.1.le, ht.2.le⟩ ⟨le_rfl, zero_le_one⟩ h)
      · exact ht.2.ne (hc ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ h)
    · rintro ⟨⟨t, ht, rfl⟩, h⟩
      refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun e => h (Or.inl (by rw [← e]; rfl)), lt_of_le_of_ne ht.2 fun e => h (Or.inr (by rw [e]; rfl))⟩, rfl⟩
  rw [key (simple_rev ha), key ha, (rev_facts ha).2, N31_6.start_rev, N31_6.finish_rev, pair_comm]

end CriticalFK.P227
#print axioms CriticalFK.P227.portion_eq
#print axioms CriticalFK.P227.point_germs
