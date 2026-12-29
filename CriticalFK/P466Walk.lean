import CriticalFK.P466Loop

/-! P466, deterministic: a path which follows a trunk and makes one tour of each loop at the first contact (`Walk`) is determined, up to changes of
time, by the trunk and the loops: two walks whose trunks agree up to the trunk time `U`, and which see the same loops, agree up to there. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint
open scoped NNReal Classical
namespace CriticalFK.P466
open S44

/-- The first contact of the trunk `T` with the boundary of `V`. -/
def first (T : ℝ≥0 → ℂ) (V : Set ℂ) : ℝ≥0 := sInf {u | T u ∈ frontier V}

/-- One tour of the boundary of `V` on `[a,b]`. -/
structure Lap (β T : ℝ≥0 → ℂ) (c : ℝ≥0 → ℝ≥0) (V : Set ℂ) (k : ℤ) (a b : ℝ≥0) : Prop where
  lt : a < b
  still : ∀ t ∈ Icc a b, c t = first T V
  closed : β a = β b
  once : InjOn β (Ico a b)
  onto : β '' Icc a b = frontier V
  winds : ∀ z ∈ V, Winds β a b z k

/-- `β` follows the trunk `T` with the clock `c`; `E` are the tours, `Λ` the loops: open sets with a direction. -/
structure Walk (β T : ℝ≥0 → ℂ) (c : ℝ≥0 → ℝ≥0) (E : ℝ≥0 → ℝ≥0 → Prop) (Λ : Set ℂ → ℤ → Prop) : Prop where
  path : Continuous β
  trunk : Continuous T
  inj : Function.Injective T
  clock : Continuous c ∧ Monotone c ∧ c 0 = 0 ∧ Tendsto c atTop atTop
  off : ∀ t, (¬ ∃ a b, E a b ∧ t ∈ Ioo a b) → β t = T (c t)
  pause : ∀ s t, s < t → c s = c t → ∃ a b, E a b ∧ a ≤ s ∧ t ≤ b
  tour : ∀ a b, E a b → ∃ V k, Λ V k ∧ (∃ u, T u ∈ frontier V) ∧ Lap β T c V k a b
  all : ∀ V k, Λ V k → (∃ u, T u ∈ frontier V) → ∃ a b, E a b ∧ Lap β T c V k a b
  good : ∀ V k, Λ V k → V.Nonempty ∧ k ≠ 0

variable {β β' T T' : ℝ≥0 → ℂ} {c c' : ℝ≥0 → ℝ≥0} {E E' : ℝ≥0 → ℝ≥0 → Prop} {Λ : Set ℂ → ℤ → Prop}

theorem first_mem (hT : Continuous T) {V : Set ℂ} (h : ∃ u, T u ∈ frontier V) : T (first T V) ∈ frontier V :=
  (isClosed_frontier.preimage hT).csInf_mem h (OrderBot.bddBelow _)

theorem first_le {V : Set ℂ} {u : ℝ≥0} (h : T u ∈ frontier V) : first T V ≤ u := csInf_le (OrderBot.bddBelow _) h

namespace Walk

/-- Two tours at the same trunk time are the same. -/
theorem same (W : Walk β T c E Λ) {a b a' b' : ℝ≥0} (h : E a b) (h' : E a' b') (e : c a = c a') : a = a' ∧ b = b' := by
  have key : ∀ {a b a' b'}, E a b → E a' b' → c a = c a' → ∃ p q, E p q ∧ a = p ∧ b = q ∧ a' = p ∧ b' = q := by
    intro a b a' b' h h' e
    obtain ⟨V, k, -, -, L⟩ := W.tour a b h
    obtain ⟨V', k', -, -, L'⟩ := W.tour a' b' h'
    have e1 : c a = c b := (L.still a ⟨le_rfl, L.lt.le⟩).trans (L.still b ⟨L.lt.le, le_rfl⟩).symm
    have e2 : c a' = c b' := (L'.still a' ⟨le_rfl, L'.lt.le⟩).trans (L'.still b' ⟨L'.lt.le, le_rfl⟩).symm
    have h1 : c (min a a') = c a := by rcases min_choice a a' with k | k <;> rw [k]; exact e.symm
    have h2 : c (max b b') = c a := by rcases max_choice b b' with k | k <;> rw [k]; exacts [e1.symm, e2.symm.trans e.symm]
    obtain ⟨p, q, hpq, hp, hq⟩ := W.pause _ _ ((min_le_left a a').trans_lt (L.lt.trans_le (le_max_left b b'))) (h1.trans h2.symm)
    obtain ⟨V₀, k₀, -, -, L₀⟩ := W.tour p q hpq
    have in1 : ∀ {a b : ℝ≥0}, a < b → β a = β b → p ≤ a → b ≤ q → a = p ∧ b = q := by
      intro a b hab hβ h1 h2
      have hb : b = q := by
        by_contra hne
        have := L₀.once ⟨h1, hab.trans_le h2⟩ ⟨h1.trans hab.le, lt_of_le_of_ne h2 hne⟩ hβ
        exact hab.ne this
      refine ⟨?_, hb⟩
      exact L₀.once ⟨h1, hab.trans_le h2⟩ ⟨le_rfl, L₀.lt⟩ (by rw [hβ, hb, L₀.closed])
    obtain ⟨r1, r2⟩ := in1 L.lt L.closed (hp.trans (min_le_left _ _)) ((le_max_left _ _).trans hq)
    obtain ⟨r3, r4⟩ := in1 L'.lt L'.closed (hp.trans (min_le_right _ _)) ((le_max_right _ _).trans hq)
    exact ⟨p, q, hpq, r1, r2, r3, r4⟩
  obtain ⟨p, q, -, r1, r2, r3, r4⟩ := key h h' e
  exact ⟨r1.trans r3.symm, r2.trans r4.symm⟩

/-- The pause of the clock at a tour is the tour. -/
theorem fiber (W : Walk β T c E Λ) {a b t : ℝ≥0} (h : E a b) : c t = c a ↔ t ∈ Icc a b := by
  obtain ⟨V, k, -, -, L⟩ := W.tour a b h
  have hst : ∀ t ∈ Icc a b, c t = c a := fun t ht => (L.still t ht).trans (L.still a ⟨le_rfl, L.lt.le⟩).symm
  refine ⟨fun e => ?_, hst t⟩
  have key : ∀ s t, s < t → c s = c a → c t = c a → a ≤ s ∧ t ≤ b := by
    intro s t hs e1 e2
    obtain ⟨p, q, hpq, h1, h2⟩ := W.pause s t hs (e1.trans e2.symm)
    obtain ⟨V', k', -, -, L'⟩ := W.tour p q hpq
    have e3 : c p = c a := ((L'.still p ⟨le_rfl, L'.lt.le⟩).trans (L'.still s ⟨h1, hs.le.trans h2⟩).symm).trans e1
    obtain ⟨rfl, rfl⟩ := W.same hpq h e3
    exact ⟨h1, h2⟩
  constructor
  · by_contra hc
    exact absurd (key t a (not_le.1 hc) e rfl).1 hc
  · by_contra hc
    exact absurd (key b t (not_le.1 hc) (hst b ⟨L.lt.le, le_rfl⟩) e).2 hc

/-- The value at the begin of a tour. -/
theorem at_start (W : Walk β T c E Λ) {a b : ℝ≥0} (h : E a b) : β a = T (c a) := by
  refine W.off a ?_
  rintro ⟨p, q, hpq, hI⟩
  have e : c a = c p := (W.fiber hpq).2 (Ioo_subset_Icc_self hI)
  obtain ⟨rfl, rfl⟩ := W.same h hpq e
  exact lt_irrefl _ hI.1

theorem onto_clock (W : Walk β T c E Λ) (u : ℝ≥0) : ∃ t, c t = u := by
  obtain ⟨M, hM⟩ := (W.clock.2.2.2.eventually_ge_atTop u).exists
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le : 0 ≤ M) W.clock.1.continuousOn
    (show u ∈ Icc (c 0) (c M) from ⟨by rw [W.clock.2.2.1]; exact zero_le, hM⟩)
  exact ⟨t, ht⟩

end Walk

/-- The trunks agree up to the times `U`, `ψ U`. -/
structure Track (T T' : ℝ≥0 → ℂ) (ψ : ℝ≥0 → ℝ≥0) (U : ℝ≥0) : Prop where
  mono : StrictMonoOn ψ (Icc 0 U)
  image : ψ '' Icc 0 U = Icc 0 (ψ U)
  eq : ∀ u ≤ U, T' (ψ u) = T u

variable {ψ : ℝ≥0 → ℝ≥0} {U : ℝ≥0}

/-- The first contacts correspond. -/
theorem Track.first_eq (hT : Continuous T) (hT' : Continuous T') (h : Track T T' ψ U) {V : Set ℂ} (hV : ∃ u, T u ∈ frontier V)
    (hU : first T V ≤ U) : (∃ u, T' u ∈ frontier V) ∧ first T' V = ψ (first T V) := by
  have h1 : T' (ψ (first T V)) ∈ frontier V := by rw [h.eq _ hU]; exact first_mem hT hV
  refine ⟨⟨_, h1⟩, le_antisymm (first_le h1) (not_lt.1 fun k => ?_)⟩
  have h2 := first_mem hT' ⟨_, h1⟩
  have h3 : first T' V ∈ ψ '' Icc 0 U := by
    rw [h.image]; exact ⟨zero_le, k.le.trans (h.mono.monotoneOn ⟨zero_le, hU⟩ ⟨zero_le, le_rfl⟩ hU)⟩
  obtain ⟨u, hu, e⟩ := h3
  rw [← e, h.eq u hu.2] at h2
  have h4 := h.mono.monotoneOn ⟨zero_le, hU⟩ hu (first_le h2)
  rw [e] at h4
  exact absurd k (not_lt.2 h4)

theorem Track.first_back (hT' : Continuous T') (h : Track T T' ψ U) {V : Set ℂ} (hV : ∃ u, T' u ∈ frontier V)
    (hU : first T' V ≤ ψ U) : (∃ u, T u ∈ frontier V) ∧ first T V ≤ U := by
  have h2 := first_mem hT' hV
  obtain ⟨u, hu, e⟩ : first T' V ∈ ψ '' Icc 0 U := by rw [h.image]; exact ⟨zero_le, hU⟩
  rw [← e, h.eq u hu.2] at h2
  exact ⟨⟨u, h2⟩, (first_le h2).trans hu.2⟩

/-- One pause. -/
theorem fiber_match (W : Walk β T c E Λ) (W' : Walk β' T' c' E' Λ) (h : Track T T' ψ U) {u : ℝ≥0} (hu : u ≤ U) :
    ∃ η : ℝ≥0 → ℝ≥0, StrictMonoOn η {t | c t = u} ∧ η '' {t | c t = u} = {t | c' t = ψ u} ∧
      ∀ t, c t = u → β' (η t) = β t ∧ ((∃ a b, E a b ∧ t ∈ Ioo a b) ↔ ∃ a b, E' a b ∧ η t ∈ Ioo a b) := by
  have hψ : ψ u ≤ ψ U := h.mono.monotoneOn ⟨zero_le, hu⟩ ⟨zero_le, le_rfl⟩ hu
  by_cases hE : ∃ a b, E a b ∧ c a = u
  · obtain ⟨a, b, hab, rfl⟩ := hE
    obtain ⟨V, k, hΛ, hV, L⟩ := W.tour a b hab
    have e1 : c a = first T V := L.still a ⟨le_rfl, L.lt.le⟩
    obtain ⟨hV', e2⟩ := h.first_eq W.trunk W'.trunk hV (e1 ▸ hu)
    obtain ⟨a', b', hab', L'⟩ := W'.all V k hΛ hV'
    have e3 : c' a' = ψ (c a) := by rw [L'.still a' ⟨le_rfl, L'.lt.le⟩, e2, e1]
    obtain ⟨⟨z, hz⟩, hk⟩ := W.good V k hΛ
    have e4 : β a = β' a' := by rw [W.at_start hab, W'.at_start hab', e3, h.eq _ hu]
    obtain ⟨ρ, r1, r2, r3, r4, r5⟩ := reparam_mono L.lt L'.lt W.path.continuousOn W'.path.continuousOn L.once L'.once L.closed
      L'.closed e4 (L.onto.trans L'.onto.symm) hk (L.winds z hz) (L'.winds z hz)
    have f1 : {t | c t = c a} = Icc a b := Set.ext fun t => W.fiber hab
    have f2 : {t | c' t = ψ (c a)} = Icc a' b' := Set.ext fun t => by rw [← e3]; exact W'.fiber hab'
    refine ⟨ρ, by rw [f1]; exact r1, by rw [f1, f2]; exact r4, fun t ht => ?_⟩
    have ht' : t ∈ Icc a b := (W.fiber hab).1 ht
    refine ⟨(r5 t ht').symm, ?_⟩
    have i1 : (∃ p q, E p q ∧ t ∈ Ioo p q) ↔ t ∈ Ioo a b := by
      refine ⟨fun ⟨p, q, hpq, hI⟩ => ?_, fun hI => ⟨a, b, hab, hI⟩⟩
      obtain ⟨rfl, rfl⟩ := W.same hpq hab (((W.fiber hpq).2 (Ioo_subset_Icc_self hI)).symm.trans ht)
      exact hI
    have hρ : ρ t ∈ Icc a' b' := r4 ▸ mem_image_of_mem ρ ht'
    have i2 : (∃ p q, E' p q ∧ ρ t ∈ Ioo p q) ↔ ρ t ∈ Ioo a' b' := by
      refine ⟨fun ⟨p, q, hpq, hI⟩ => ?_, fun hI => ⟨a', b', hab', hI⟩⟩
      obtain ⟨rfl, rfl⟩ := W'.same hpq hab' (((W'.fiber hpq).2 (Ioo_subset_Icc_self hI)).symm.trans ((W'.fiber hab').2 hρ))
      exact hI
    rw [i1, i2]
    have la : a ∈ Icc a b := ⟨le_rfl, L.lt.le⟩
    have lb : b ∈ Icc a b := ⟨L.lt.le, le_rfl⟩
    constructor
    · intro hI
      exact ⟨r2 ▸ r1 la ht' hI.1, r3 ▸ r1 ht' lb hI.2⟩
    · intro hI
      refine ⟨lt_of_le_of_ne ht'.1 fun k => ?_, lt_of_le_of_ne ht'.2 fun k => ?_⟩
      · rw [← k, r2] at hI; exact lt_irrefl _ hI.1
      · rw [k, r3] at hI; exact lt_irrefl _ hI.2
  · have hE' : ¬ ∃ a b, E' a b ∧ c' a = ψ u := by
      rintro ⟨a, b, hab, e⟩
      obtain ⟨V, k, hΛ, hV, L⟩ := W'.tour a b hab
      have e1 : c' a = first T' V := L.still a ⟨le_rfl, L.lt.le⟩
      obtain ⟨hV', e2⟩ := h.first_back W'.trunk hV (by rw [← e1, e]; exact hψ)
      obtain ⟨p, q, hpq, L'⟩ := W.all V k hΛ hV'
      refine hE ⟨p, q, hpq, ?_⟩
      rw [L'.still p ⟨le_rfl, L'.lt.le⟩]
      refine h.mono.injOn ⟨zero_le, e2⟩ ⟨zero_le, hu⟩ ?_
      rw [← (h.first_eq W.trunk W'.trunk hV' e2).2, ← e1, e]
    have one : ∀ {β T : ℝ≥0 → ℂ} {c : ℝ≥0 → ℝ≥0} {E : ℝ≥0 → ℝ≥0 → Prop} (_ : Walk β T c E Λ) {u : ℝ≥0},
        (¬ ∃ a b, E a b ∧ c a = u) → ∃ t, {s | c s = u} = {t} ∧ c t = u ∧ ¬ ∃ a b, E a b ∧ t ∈ Ioo a b := by
      intro β T c E W u hE
      have hno : ∀ s, c s = u → ¬ ∃ a b, E a b ∧ s ∈ Icc a b := by
        rintro s hs ⟨a, b, hab, hI⟩
        exact hE ⟨a, b, hab, ((W.fiber hab).2 hI).symm.trans hs⟩
      obtain ⟨t, ht⟩ := W.onto_clock u
      have hlt : ∀ s t, s < t → c s = u → c t = u → False := fun s t hst e1 e2 => by
        obtain ⟨a, b, hab, h1, h2⟩ := W.pause s t hst (e1.trans e2.symm)
        exact hno s e1 ⟨a, b, hab, h1, hst.le.trans h2⟩
      refine ⟨t, Subset.antisymm (fun s hs => ?_) (singleton_subset_iff.2 ht), ht, fun ⟨a, b, hab, hI⟩ =>
        hno t ht ⟨a, b, hab, Ioo_subset_Icc_self hI⟩⟩
      rcases lt_trichotomy s t with k | k | k
      · exact (hlt s t k hs ht).elim
      · exact k
      · exact (hlt t s k ht hs).elim
    obtain ⟨t, ht, ht1, ht2⟩ := one W hE
    obtain ⟨t', ht', ht1', ht2'⟩ := one W' hE'
    refine ⟨fun _ => t', by rw [ht]; exact strictMonoOn_singleton _, by rw [ht, ht', image_singleton], fun s hs => ?_⟩
    have : s = t := by have h1 : s ∈ {s | c s = u} := hs; rw [ht] at h1; exact h1
    subst this
    exact ⟨by rw [W.off s ht2, W'.off t' ht2', ht1, ht1', h.eq u hu], iff_of_false ht2 ht2'⟩

/-- **Two walks with the same trunk and the same loops agree**, up to a change of time. -/
theorem walk_match (W : Walk β T c E Λ) (W' : Walk β' T' c' E' Λ) (h : Track T T' ψ U) {s : ℝ≥0} (hs : c s ≤ U) :
    ∃ φ : ℝ≥0 → ℝ≥0, ContinuousOn φ (Icc 0 s) ∧ StrictMonoOn φ (Icc 0 s) ∧ φ 0 = 0 ∧ ∀ r ≤ s, β' (φ r) = β r ∧
      ((∃ a b, E a b ∧ r ∈ Ioo a b) ↔ ∃ a b, E' a b ∧ φ r ∈ Ioo a b) := by
  have hex : ∀ u, ∃ η : ℝ≥0 → ℝ≥0, u ≤ U → StrictMonoOn η {t | c t = u} ∧ η '' {t | c t = u} = {t | c' t = ψ u} ∧
      ∀ t, c t = u → β' (η t) = β t ∧ ((∃ a b, E a b ∧ t ∈ Ioo a b) ↔ ∃ a b, E' a b ∧ η t ∈ Ioo a b) := fun u => by
    by_cases hu : u ≤ U
    · obtain ⟨η, hη⟩ := fiber_match W W' h hu
      exact ⟨η, fun _ => hη⟩
    · exact ⟨id, fun k => absurd k hu⟩
  choose η hη using hex
  let φ : ℝ≥0 → ℝ≥0 := fun t => η (c t) t
  have hcs : ∀ r ≤ s, c r ≤ U := fun r hr => (W.clock.2.1 hr).trans hs
  have hc : ∀ r ≤ s, c' (φ r) = ψ (c r) := fun r hr => by
    have h1 : η (c r) r ∈ η (c r) '' {t | c t = c r} := mem_image_of_mem (η (c r)) rfl
    rw [(hη _ (hcs r hr)).2.1] at h1
    exact h1
  have hm : StrictMonoOn φ (Icc 0 s) := by
    intro p hp q hq hpq
    rcases (W.clock.2.1 hpq.le).lt_or_eq with k | k
    · by_contra hn
      have h1 := W'.clock.2.1 (not_lt.1 hn)
      rw [hc p hp.2, hc q hq.2] at h1
      exact absurd (h.mono ⟨zero_le, hcs p hp.2⟩ ⟨zero_le, hcs q hq.2⟩ k) (not_lt.2 h1)
    · show η (c p) p < η (c q) q
      rw [← k]
      exact (hη _ (hcs p hp.2)).1 rfl k.symm hpq
  have him : φ '' Icc 0 s = Icc 0 (φ s) := by
    refine Subset.antisymm ?_ fun t' ht' => ?_
    · rintro _ ⟨r, hr, rfl⟩
      exact ⟨zero_le, hm.monotoneOn hr ⟨zero_le, le_rfl⟩ hr.2⟩
    · have h1 : c' t' ≤ ψ (c s) := by rw [← hc s le_rfl]; exact W'.clock.2.1 ht'.2
      have h2 : c' t' ∈ ψ '' Icc 0 U := by
        rw [h.image]; exact ⟨zero_le, h1.trans (h.mono.monotoneOn ⟨zero_le, hs⟩ ⟨zero_le, le_rfl⟩ hs)⟩
      obtain ⟨u, hu, e⟩ := h2
      have h3 : t' ∈ η u '' {t | c t = u} := by rw [(hη u hu.2).2.1]; exact e.symm
      obtain ⟨r, hr, e'⟩ := h3
      have hr' : c r = u := hr
      have hus : u ≤ c s := by
        by_contra hn
        exact absurd (h.mono ⟨zero_le, hs⟩ hu (not_le.1 hn)) (not_lt.2 (e ▸ h1))
      have e'' : φ r = t' := by show η (c r) r = t'; rw [hr']; exact e'
      rcases le_or_gt r s with k | k
      · exact ⟨r, ⟨zero_le, k⟩, e''⟩
      · have h4 : c r = c s := le_antisymm (hr' ▸ hus) (W.clock.2.1 k.le)
        have h5 : φ s < φ r := by
          show η (c s) s < η (c r) r
          rw [h4]; exact (hη _ hs).1 rfl h4 k
        rw [e''] at h5
        exact absurd ht'.2 (not_le.2 h5)
  refine ⟨φ, mono_cont hm (him ▸ ordConnected_Icc), hm, ?_, fun r hr => (hη _ (hcs r hr)).2.2 r rfl⟩
  obtain ⟨r, hr, e⟩ : (0 : ℝ≥0) ∈ φ '' Icc 0 s := by rw [him]; exact ⟨le_rfl, zero_le⟩
  exact le_antisymm (e ▸ hm.monotoneOn ⟨le_rfl, zero_le⟩ hr hr.1) zero_le

end CriticalFK.P466
