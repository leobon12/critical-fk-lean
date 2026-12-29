import CriticalFK.P466Wind
import CriticalFK.P466Clock
import CriticalFK.P112Basic

/-!
# The rest of a walk, in the chart of the remaining domain
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint Metric
open scoped NNReal Classical
namespace CriticalFK.P466
open S44

/-- `β` follows `T`; `f` is a chart of the domain `U` which remains at the time `s`, and `β'` the lift of the rest. -/
structure Rest (β T : ℝ≥0 → ℂ) (c : ℝ≥0 → ℝ≥0) (E : ℝ≥0 → ℝ≥0 → Prop) (Λ : Set ℂ → ℤ → Prop) (f : ℂ → ℂ) (β' : ℝ≥0 → ℂ) (s : ℝ≥0)
    (U : Set ℂ) : Prop where
  W : Walk β T c E Λ
  cht : P112.Cht U f
  lift : ∀ t, f (β' t) = β (s + t)
  cont : Continuous β'
  le : ∀ t, ‖β' t‖ ≤ 1
  free : ∀ a b, E a b → s ∉ Ico a b
  rim : ∀ q, ‖q‖ = 1 → ‖f q‖ = 1 ∨ f q ∈ β '' Icc 0 s
  off : ∀ r ≤ s, β r ∉ U
  start : ‖β 0‖ = 1
  comp : ∀ S : Set ℂ, IsPreconnected S → S ⊆ ball 0 1 \ β '' Icc 0 s → (S ∩ U).Nonempty → S ⊆ U
  loops : ∀ V k, Λ V k → IsOpen V ∧ IsPreconnected V ∧ closure V ⊆ ball 0 1
  disj : ∀ V k V' k', Λ V k → Λ V' k' → V ≠ V' → Disjoint (closure V) (closure V')

/-- A connected set which meets an open set and not its frontier lies in it. -/
theorem inside_of_frontier {K V : Set ℂ} (hK : IsPreconnected K) (hV : IsOpen V) (hd : Disjoint K (frontier V)) (hne : (K ∩ V).Nonempty) :
    K ⊆ V := by
  refine hK.subset_left_of_subset_union hV isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) (fun z hz => ?_) hne
  by_cases h : z ∈ closure V
  · refine Or.inl (by_contra fun h' => disjoint_left.1 hd hz ?_)
    rw [hV.frontier_eq]; exact ⟨h, h'⟩
  · exact Or.inr h

/-- The loops inside the remaining domain, in the chart. -/
def Inner (f : ℂ → ℂ) (U : Set ℂ) (Λ : Set ℂ → ℤ → Prop) (V' : Set ℂ) (k : ℤ) : Prop :=
  ∃ V, Λ V k ∧ closure V ⊆ U ∧ V' = pre f V

namespace Rest
variable {β T : ℝ≥0 → ℂ} {c : ℝ≥0 → ℝ≥0} {E : ℝ≥0 → ℝ≥0 → Prop} {Λ : Set ℂ → ℤ → Prop} {f : ℂ → ℂ} {β' : ℝ≥0 → ℂ} {s : ℝ≥0} {U : Set ℂ}
variable (R : Rest β T c E Λ f β' s U)
include R

/-- After `s` the clock moves at once. -/
theorem moves {t : ℝ≥0} (h : s < t) : c s < c t := by
  refine lt_of_le_of_ne (R.W.clock.2.1 h.le) fun e => ?_
  obtain ⟨a, b, hE, h1, h2⟩ := R.W.pause s t h e
  exact R.free a b hE ⟨h1, h.trans_le h2⟩

/-- A loop toured after `s` is not met before. -/
theorem later {a b : ℝ≥0} (hE : E a b) (h : s < a) {V : Set ℂ} {k : ℤ} (hV : Λ V k) (hL : Lap β T c V k a b) {r : ℝ≥0} (hr : r ≤ s) :
    β r ∉ frontier V := fun hr' => by
  by_cases hI : ∃ a₁ b₁, E a₁ b₁ ∧ r ∈ Ioo a₁ b₁
  · obtain ⟨a₁, b₁, hE₁, hI⟩ := hI
    obtain ⟨V₁, k₁, hV₁, -, hL₁⟩ := R.W.tour a₁ b₁ hE₁
    have h1 : β r ∈ frontier V₁ := hL₁.onto ▸ mem_image_of_mem β (Ioo_subset_Icc_self hI)
    have e : V = V₁ := by
      by_contra hne
      exact disjoint_left.1 (R.disj V k V₁ k₁ hV hV₁ hne) (frontier_subset_closure hr') (frontier_subset_closure h1)
    subst e
    have := (R.W.same hE hE₁ (by rw [hL.still a ⟨le_rfl, hL.lt.le⟩, hL₁.still a₁ ⟨le_rfl, hL₁.lt.le⟩])).1
    exact absurd (hI.1.le.trans hr) (not_le.2 (this ▸ h))
  · rw [R.W.off r hI] at hr'
    have h1 : c a ≤ c r := by rw [hL.still a ⟨le_rfl, hL.lt.le⟩]; exact first_le hr'
    exact absurd (h1.trans (R.W.clock.2.1 hr)) (not_le.2 (R.moves h))

/-- During a tour after `s` the lift is inside. -/
theorem inside {a b : ℝ≥0} (hE : E a b) (h : s < a) {t : ℝ≥0} (ht : s + t ∈ Icc a b) : β' t ∈ ball (0 : ℂ) 1 := by
  obtain ⟨V, k, hV, -, hL⟩ := R.W.tour a b hE
  have h1 : β (s + t) ∈ frontier V := hL.onto ▸ mem_image_of_mem β ht
  refine mem_ball_zero_iff.2 (lt_of_le_of_ne (R.le t) fun e => ?_)
  rcases R.rim _ e with k1 | ⟨r, hr, k1⟩ <;> rw [R.lift] at k1
  · have := mem_ball_zero_iff.1 ((R.loops V k hV).2.2 (frontier_subset_closure h1))
    rw [k1] at this; exact lt_irrefl _ this
  · exact R.later hE h hV hL hr.2 (k1 ▸ h1)

theorem after {a b : ℝ≥0} (hE : E a b) {t : ℝ≥0} (h : s < t) (ht : t ≤ b) : s < a := by
  by_contra hn
  exact R.free a b hE ⟨not_lt.1 hn, h.trans_le ht⟩

/-- The loop of such a tour lies in the remaining domain. -/
theorem sub {a b : ℝ≥0} (hE : E a b) (h : s < a) {V : Set ℂ} {k : ℤ} (hV : Λ V k) (hL : Lap β T c V k a b) : closure V ⊆ U := by
  obtain ⟨o, p, q⟩ := R.loops V k hV
  have h1 : frontier V ⊆ U := by
    rw [← hL.onto]
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨t, rfl⟩ := exists_add_of_le (h.le.trans ht.1)
    rw [← R.lift]
    exact R.cht.bij.mapsTo (R.inside hE h ht)
  have h2 : V ⊆ ball 0 1 \ β '' Icc 0 s := by
    refine fun z hz => ⟨q (subset_closure hz), fun hz' => ?_⟩
    have hc : IsPreconnected (β '' Icc 0 s) := isPreconnected_Icc.image β R.W.path.continuousOn
    have hd : Disjoint (β '' Icc 0 s) (frontier V) := disjoint_left.2 (by
      rintro _ ⟨r, hr, rfl⟩; exact R.later hE h hV hL hr.2)
    have h3 := inside_of_frontier hc o hd ⟨z, hz', hz⟩
    have := mem_ball_zero_iff.1 (q (subset_closure (h3 ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩)))
    rw [R.start] at this; exact lt_irrefl _ this
  have h3 : β a ∈ frontier V := hL.onto ▸ ⟨a, ⟨le_rfl, hL.lt.le⟩, rfl⟩
  obtain ⟨z, hz⟩ := mem_closure_iff.1 (frontier_subset_closure h3) U R.cht.uo (h1 h3)
  have h4 := R.comp V p h2 ⟨z, hz.2, hz.1⟩
  rw [closure_eq_self_union_frontier]; exact union_subset h4 h1

/-- The clock of the rest. -/
def ck (c : ℝ≥0 → ℝ≥0) (s t : ℝ≥0) : ℝ≥0 := c (s + t) - c s
/-- The trunk of the rest. -/
def tk (c : ℝ≥0 → ℝ≥0) (s : ℝ≥0) (β' : ℝ≥0 → ℂ) (u : ℝ≥0) : ℂ := β' (lst' (ck c s) u)

theorem hck : Continuous (ck c s) ∧ Monotone (ck c s) ∧ ck c s 0 = 0 ∧ Tendsto (ck c s) atTop atTop := (shift_clock R.W.clock s).1
omit R in
theorem ck_add (hc : Monotone c) (t : ℝ≥0) : c s + ck c s t = c (s + t) := add_tsub_cancel_of_le (hc le_self_add)

theorem ck_eq {t t' : ℝ≥0} : ck c s t = ck c s t' ↔ c (s + t) = c (s + t') := by
  rw [← ck_add R.W.clock.2.1 t, ← ck_add R.W.clock.2.1 t']; exact (add_right_inj _).symm

/-- The two ends of a pause are one point. -/
theorem ends (u : ℝ≥0) : β' (fst' (ck c s) u) = β' (lst' (ck c s) u) ∧ (fst' (ck c s) u < lst' (ck c s) u →
    E (s + fst' (ck c s) u) (s + lst' (ck c s) u)) := by
  have hc := R.hck
  rcases (fst'_le_lst' hc u).eq_or_lt with e | e
  · rw [← e]; exact ⟨rfl, fun h => absurd h (lt_irrefl _)⟩
  obtain ⟨a, b, hE, h1, h2⟩ := R.W.pause (s + fst' (ck c s) u) (s + lst' (ck c s) u) (by gcongr) (by
    rw [← R.ck_eq, fst'_eq hc, lst'_eq hc])
  have hs : s < a := R.after hE (lt_of_le_of_lt (le_self_add : s ≤ s + fst' (ck c s) u) (by gcongr)) h2
  obtain ⟨V, k, hV, -, hL⟩ := R.W.tour a b hE
  obtain ⟨a', rfl⟩ := exists_add_of_le hs.le
  obtain ⟨b', rfl⟩ := exists_add_of_le (hs.le.trans hL.lt.le)
  have h1' := le_of_add_le_add_left h1
  have h2' := le_of_add_le_add_left h2
  have hst : ∀ t, s + t ∈ Icc (s + a') (s + b') → ck c s t = u := fun t ht => by
    rw [← fst'_eq hc u, R.ck_eq, hL.still _ ht, hL.still _ ⟨h1, by gcongr; exact e.le.trans h2'⟩]
  have e1 : a' = fst' (ck c s) u := h1'.antisymm (fst'_le hc (hst a' ⟨le_rfl, hL.lt.le⟩))
  have e2 : b' = lst' (ck c s) u := (le_lst' hc (hst b' ⟨hL.lt.le, le_rfl⟩)).antisymm h2'
  rw [← e1, ← e2]
  refine ⟨R.cht.bij.injOn (R.inside hE hs ⟨le_rfl, hL.lt.le⟩) (R.inside hE hs ⟨hL.lt.le, le_rfl⟩) ?_, fun _ => hE⟩
  rw [R.lift, R.lift]; exact hL.closed

/-- Off the tours the lift is on the trunk of the rest. -/
theorem on_trunk {t : ℝ≥0} (h : ¬ ∃ a b, E (s + a) (s + b) ∧ t ∈ Ioo a b) : β' t = tk c s β' (ck c s t) := by
  have hc := R.hck
  have h1 := fst'_le hc (rfl : ck c s t = _)
  have h2 := le_lst' hc (rfl : ck c s t = _)
  obtain ⟨k1, k2⟩ := R.ends (ck c s t)
  rcases h1.eq_or_lt with e | e
  · show β' t = β' (lst' (ck c s) _); rw [← k1, e]
  rcases h2.eq_or_lt with e' | e'
  · show β' t = β' (lst' (ck c s) _); rw [← e']
  exact absurd ⟨_, _, k2 (e.trans e'), e, e'⟩ h

theorem trunk_val (u : ℝ≥0) : f (tk c s β' u) = T (c s + u) := by
  have hc := R.hck
  have h1 : ¬ ∃ a b, E a b ∧ s + lst' (ck c s) u ∈ Ioo a b := by
    rintro ⟨a, b, hE, hI⟩
    obtain ⟨V, k, hV, -, hL⟩ := R.W.tour a b hE
    obtain ⟨b', rfl⟩ := exists_add_of_le (le_self_add.trans hI.2.le : s ≤ b)
    have : ck c s b' = u := by
      rw [← lst'_eq hc u, R.ck_eq, hL.still _ ⟨hL.lt.le, le_rfl⟩, hL.still _ (Ioo_subset_Icc_self hI)]
    exact absurd (le_lst' hc this) (not_le.2 (lt_of_add_lt_add_left hI.2))
  show f (β' _) = _
  rw [R.lift, R.W.off _ h1, ← ck_add R.W.clock.2.1, lst'_eq hc]

theorem trunk_inj : Function.Injective (tk c s β') := fun u v e => by
  have := R.trunk_val u
  rw [e, R.trunk_val v] at this
  exact (add_left_cancel (R.W.inj this)).symm

theorem trunk_cont : Continuous (tk c s β') := clock_cont R.hck R.cont fun u => (R.ends u).1

/-- The trunk of the rest meets the pulled loop exactly when the trunk meets the loop. -/
theorem meets {V : Set ℂ} {k : ℤ} (hV : Λ V k) (hU : closure V ⊆ U) (u : ℝ≥0) :
    tk c s β' u ∈ frontier (pre f V) ↔ T (c s + u) ∈ frontier V := by
  obtain ⟨o, p, q⟩ := R.loops V k hV
  have hK : IsCompact (closure V) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure (q.trans ball_subset_closedBall)
  rw [(pre_spec R.cht.diff R.cht.bij o hK hU).2.2.2.2.1, ← R.trunk_val u]
  refine ⟨fun h => h.2, fun h => ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne (R.le _) fun e => ?_), h⟩⟩
  exact R.cht.off e (hU (frontier_subset_closure h))

/-- A loop in the remaining domain is toured after `s`. -/
theorem late {V : Set ℂ} {k : ℤ} (hU : closure V ⊆ U) {a b : ℝ≥0} (hE : E a b) (hL : Lap β T c V k a b) : s < a := by
  by_contra hn
  have hb : b ≤ s := not_lt.1 fun h => R.free a b hE ⟨not_lt.1 hn, h⟩
  exact R.off b hb (hU (frontier_subset_closure (hL.onto ▸ ⟨b, ⟨hL.lt.le, le_rfl⟩, rfl⟩)))

theorem first_eq {V : Set ℂ} {k : ℤ} (hV : Λ V k) (hU : closure V ⊆ U) {a b : ℝ≥0} (hE : E a b) (hL : Lap β T c V k a b) :
    c s + first (tk c s β') (pre f V) = first T V := by
  have h1 : c s ≤ first T V := by
    rw [← hL.still a ⟨le_rfl, hL.lt.le⟩]; exact R.W.clock.2.1 (R.late hU hE hL).le
  obtain ⟨u, hu⟩ := exists_add_of_le h1
  have h2 : T (first T V) ∈ frontier V := by
    rw [← hL.still a ⟨le_rfl, hL.lt.le⟩, ← R.W.at_start hE]
    exact hL.onto ▸ ⟨a, ⟨le_rfl, hL.lt.le⟩, rfl⟩
  have h3 : first (tk c s β') (pre f V) = u := by
    refine (first_le ((R.meets hV hU u).2 (hu ▸ h2))).antisymm (not_lt.1 fun h => ?_)
    have h4 : tk c s β' (first (tk c s β') (pre f V)) ∈ frontier (pre f V) :=
      first_mem R.trunk_cont ⟨u, (R.meets hV hU u).2 (hu ▸ h2)⟩
    have h5 := first_le ((R.meets hV hU _).1 h4)
    rw [hu] at h5
    exact absurd (le_of_add_le_add_left h5) (not_le.2 h)
  rw [h3, ← hu]

/-- One tour in the chart. -/
theorem lap {V : Set ℂ} {k : ℤ} (hV : Λ V k) (hU : closure V ⊆ U) {a b : ℝ≥0} (hE : E (s + a) (s + b)) (hL : Lap β T c V k (s + a) (s + b)) :
    Lap β' (tk c s β') (ck c s) (pre f V) k a b := by
  obtain ⟨o, p, q⟩ := R.loops V k hV
  have hK : IsCompact (closure V) := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure (q.trans ball_subset_closedBall)
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := pre_spec R.cht.diff R.cht.bij o hK hU
  have hs := R.late hU hE hL
  have hab : a < b := lt_of_add_lt_add_left hL.lt
  have hI : ∀ t ∈ Icc a b, s + t ∈ Icc (s + a) (s + b) := fun t ht => ⟨by gcongr; exact ht.1, by gcongr; exact ht.2⟩
  have hin : ∀ t ∈ Icc a b, β' t ∈ ball (0 : ℂ) 1 := fun t ht => R.inside hE hs (hI t ht)
  have hcl : β' a = β' b := R.cht.bij.injOn (hin a ⟨le_rfl, hab.le⟩) (hin b ⟨hab.le, le_rfl⟩) (by rw [R.lift, R.lift]; exact hL.closed)
  refine ⟨hab, fun t ht => ?_, hcl, fun t ht t' ht' e => ?_, ?_, fun z hz => ?_⟩
  · refine add_left_cancel (a := c s) ?_
    rw [ck_add R.W.clock.2.1, R.first_eq hV hU hE hL, hL.still _ (hI t ht)]
  · have := hL.once ⟨by gcongr; exact ht.1, by gcongr; exact ht.2⟩ ⟨by gcongr; exact ht'.1, by gcongr; exact ht'.2⟩
      (by rw [← R.lift, ← R.lift, e] : β (s + t) = β (s + t'))
    exact add_left_cancel this
  · rw [p5]
    ext z; constructor
    · rintro ⟨t, ht, rfl⟩
      refine ⟨hin t ht, ?_⟩
      show f (β' t) ∈ frontier V
      rw [R.lift, ← hL.onto]; exact ⟨_, hI t ht, rfl⟩
    · rintro ⟨h1, h2⟩
      have h3 : f z ∈ frontier V := h2
      rw [← hL.onto] at h3
      obtain ⟨t, ht, e⟩ := h3
      obtain ⟨t, rfl⟩ := exists_add_of_le (le_self_add.trans ht.1 : s ≤ t)
      have ht' : t ∈ Icc a b := ⟨le_of_add_le_add_left ht.1, le_of_add_le_add_left ht.2⟩
      exact ⟨t, ht', R.cht.bij.injOn (hin t ht') h1 (by rw [R.lift]; exact e)⟩
  · refine winds_back R.cht.diff R.cht.bij.injOn R.cont.continuousOn hin hz.1 hcl ?_
    obtain ⟨θ, h1, h2, h3⟩ := hL.winds (f z) hz.2
    refine ⟨fun t => θ (s + t), h1.comp (continuous_const.add continuous_id).continuousOn hI, fun t ht => ?_, h3⟩
    simp only [R.lift]
    exact h2 _ (hI t ht)

/-- **The rest of a walk is a walk.** -/
theorem walk : Walk β' (tk c s β') (ck c s) (fun a b => E (s + a) (s + b)) (Inner f U Λ) := by
  refine ⟨R.cont, R.trunk_cont, R.trunk_inj, R.hck, fun t ht => R.on_trunk ht, fun t t' h e => ?_, fun a b hE => ?_, ?_, ?_⟩
  · obtain ⟨a, b, hE, h1, h2⟩ := R.W.pause (s + t) (s + t') (by gcongr) (R.ck_eq.1 e)
    have hs := R.after hE (lt_of_le_of_lt (le_self_add : s ≤ s + t) (by gcongr)) h2
    obtain ⟨a, rfl⟩ := exists_add_of_le hs.le
    obtain ⟨b, rfl⟩ := exists_add_of_le ((le_self_add : s ≤ s + t').trans h2)
    exact ⟨a, b, hE, le_of_add_le_add_left h1, le_of_add_le_add_left h2⟩
  · obtain ⟨V, k, hV, -, hL⟩ := R.W.tour _ _ hE
    have hs : s < s + a := lt_of_le_of_ne le_self_add fun e => R.free _ _ hE ⟨e.symm.le, le_self_add.trans_lt hL.lt⟩
    have hU := R.sub hE hs hV hL
    have hl := R.lap hV hU hE hL
    refine ⟨pre f V, k, ⟨V, hV, hU, rfl⟩, ⟨first (tk c s β') (pre f V), ?_⟩, hl⟩
    refine (R.meets hV hU _).2 ?_
    rw [R.first_eq hV hU hE hL, ← hL.still (s + a) ⟨le_rfl, hL.lt.le⟩, ← R.W.at_start hE]
    exact hL.onto ▸ ⟨_, ⟨le_rfl, hL.lt.le⟩, rfl⟩
  · rintro _ k ⟨V, hV, hU, rfl⟩ ⟨u, hu⟩
    obtain ⟨a, b, hE, hL⟩ := R.W.all V k hV ⟨_, (R.meets hV hU u).1 hu⟩
    have hs := R.late hU hE hL
    obtain ⟨a, rfl⟩ := exists_add_of_le hs.le
    obtain ⟨b, rfl⟩ := exists_add_of_le (hs.le.trans hL.lt.le : s ≤ b)
    exact ⟨a, b, hE, R.lap hV hU hE hL⟩
  · rintro _ k ⟨V, hV, hU, rfl⟩
    obtain ⟨⟨z, hz⟩, hk⟩ := R.W.good V k hV
    obtain ⟨w, hw, rfl⟩ := R.cht.bij.surjOn (hU (subset_closure hz))
    exact ⟨⟨w, hw, hz⟩, hk⟩

end Rest
end CriticalFK.P466
