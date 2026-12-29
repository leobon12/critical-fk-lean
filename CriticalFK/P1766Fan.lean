import CriticalFK.P1734Defs
import CriticalFK.P1734End
import CriticalFK.P1766Iso
import CriticalFK.P1766Step
import CriticalFK.P1380

/-! P1766: the two fans outside of the survivor at l, from the root disks and the two statements on routes. -/
noncomputable section
open Set
open scoped Classical
namespace CriticalFK.P1766
open S03 S48 I01 P490 P656 P594 P1158 P659 P1734

variable {x x' : PalmSample} {D : ED x} {D' : ED x'} {ρ : Sd x → Sd x' → Prop} {l : S12.Address}

theorem finite_append {a b : S12.Address} (ha : a ≠ []) : finiteCaller x (a ++ b) = (finiteCaller x a).bind fun d => descendCaller x.2.1 d b := by
  rcases a with _ | ⟨_ | i, a⟩
  · exact absurd rfl ha
  all_goals
    simp only [List.cons_append, finiteCaller, bind, Option.bind_assoc]
    refine Option.bind_congr fun pair _ => ?_
  · exact descend_append a b
  · exact descend_append (i :: a) b

/-- The survivor has the last disk of the route, and is apart from all disks which were cut off. -/
theorem survivor_last {k : ℕ} {y : FiniteSample k} {g d : FanCaller (ST1.representative y.1.1)} (hd : terminalCaller y g = some d) :
    (g.target y).isSome ∧ d.disk = ((callerTrace y g).getLast?.map (·.after.disk)).getD g.disk ∧
      d.sourceIndex = d.disk.boundary.idxOf (((callerTrace y g).getLast?.map (·.after.frame.active)).getD g.active) ∧
      ∀ a ∈ callerTrace y g, Disjoint (range a.child.dart) (range d.disk.dart) := by
  unfold terminalCaller at hd
  cases ht : g.target y with
  | none => simp [ht] at hd
  | some t =>
    simp only [ht, bind, Option.bind] at hd
    split_ifs at hd
    cases hd
    refine ⟨rfl, rfl, rfl, fun a ha => ?_⟩
    have he : callerTrace y g = peelTrace y (6 * (k + 1) + 1) ⟨g.disk, frameAt g.disk.boundary g.sourceIndex (g.disk.boundary.idxOf t)⟩ := by
      simp [callerTrace, ht, routeTrace]
    have h1 := ((P913.trace_split _ _).2.1 a (he ▸ ha)).2
    unfold finalState at h1
    rw [← he] at h1
    dsimp only
    cases hl : (callerTrace y g).getLast? <;> rw [hl] at h1 <;> exact h1

/-- A caller which is not below l is apart from D, or D is a last disk at or below it. -/
theorem above_or_apart {a : S12.Address} {c d g : FC x} (hc : finiteCaller x a = some c) (hd : finiteCaller x l = some d)
    (hD : core d.disk = core D) (hg : finiteCaller x l.dropLast = some g) (ht : terminalCaller x.2.1 g = some d) (ha : ¬ l <+: a) :
    Disjoint (rg c.disk) (rg D) ∨ StopBelow D d.sourceIndex c := by
  have hrg : rg d.disk = rg D := congrArg (fun q : Core x => Set.range q.1.2) hD
  by_cases hA : Above a l
  · right
    obtain ⟨t1, t2, t3, -⟩ := survivor_last ht
    have fin : ∀ b, descendCaller x.2.1 c b = some g → StopBelow D d.sourceIndex c := by
      intro b hb
      refine ⟨b, g, hb, t1, ?_, ?_⟩
      · rw [← hD, t2]; rfl
      · rw [t3, t2]; rfl
    rcases hA with ⟨rfl, h1, h2⟩ | ⟨h0, ⟨b, rfl⟩, h2⟩
    · rcases l with _ | ⟨_ | i, m⟩
      · exact absurd rfl h1
      · exact absurd rfl h2
      · rcases List.eq_nil_or_concat m with rfl | ⟨m, j, rfl⟩
        · exact fin [] (hc.symm.trans hg)
        · refine fin (i :: m) ?_
          have e1 : ((i + 1) :: (m ++ [j])).dropLast = (i + 1) :: m := by
            rw [← List.cons_append, List.dropLast_concat]
          rw [List.concat_eq_append, e1] at hg
          unfold finiteCaller at hg hc
          simp only [bind, Option.bind_eq_some_iff] at hg hc
          obtain ⟨pair, hp, hg⟩ := hg
          obtain ⟨pair', hp', hc⟩ := hc
          obtain rfl : pair = pair' := Option.some.inj (hp.symm.trans hp')
          cases hc
          exact hg
    · have hb : b ≠ [] := fun h => h2 (by rw [h, List.append_nil])
      rw [List.dropLast_append_of_ne_nil hb, finite_append h0, hc] at hg
      exact fin _ hg
  · left
    rw [← hrg]
    exact callers_apart hc hd ha hA

theorem core_slot {C E : ED x} (h : core C = core E) {i : ℕ} {b} (hb : boundaryDart E.filling.2 i = some b) :
    ∃ b', boundaryDart C.filling.2 i = some b' ∧ C.dart b' = E.dart b := by
  obtain ⟨F, f, t, c⟩ := C
  obtain ⟨G, g, u, d⟩ := E
  cases h
  exact ⟨b, hb, rfl⟩

/-- Every address which is not below l. -/
theorem callers_lift (h : Outside x x' D D' ρ) (ht : Tape x x' ρ)
    (h0 : ∀ a : S12.Address, a = [] ∨ a = [0] → Option.Rel (CallerLift D D' ρ) (finiteCaller x a) (finiteCaller x' a))
    (hr : ∀ a, ¬ l <+: a → ∀ c c', finiteCaller x a = some c → finiteCaller x' a = some c' → CallerLift D D' ρ c c' →
      List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 c) (callerTrace x'.2.1 c')) (a : S12.Address) :
    (l <+: a → a = l) → Option.Rel (CallerLift D D' ρ) (finiteCaller x a) (finiteCaller x' a) := by
  induction a using List.reverseRecOn with
  | nil => exact fun _ => h0 _ (.inl rfl)
  | append_singleton a i ih =>
    intro hl
    by_cases h1 : a ++ [i] = [0]
    · exact h0 _ (.inr h1)
    have hn : ¬ l <+: a := by
      intro h2
      have h3 := congrArg List.length (hl (h2.trans (List.prefix_append a [i])))
      have h4 := h2.length_le
      simp only [List.length_append, List.length_singleton] at h3
      omega
    have h2 := ih fun h => absurd h hn
    obtain ⟨j, hj⟩ := P1380.append_child a i h1
    rw [hj, P873.finiteCaller_child, P873.finiteCaller_child]
    cases hc : finiteCaller x a with
    | none =>
      cases hc' : finiteCaller x' a with
      | none => exact .none
      | some c' => rw [hc, hc'] at h2; cases h2
    | some c =>
      cases hc' : finiteCaller x' a with
      | none => rw [hc, hc'] at h2; cases h2
      | some c' =>
        rw [hc, hc'] at h2
        have h2 : CallerLift D D' ρ c c' := by cases h2; assumption
        exact forall₂_get (children_lift h ht h2 (finiteCaller_valid hc) (finiteCaller_valid hc')
          (P1311.caller_located h.bit hc) (P1311.caller_located h.bit' hc') (hr a hn c c' hc hc' h2)) j

/-- The caller of x' at l has the disk D'. -/
theorem hole_lift (h : Outside x x' D D' ρ) {d : FC x} {d' : FC x'} (hd' : finiteCaller x' l = some d') (hD : core d.disk = core D)
    (hl : CallerLift D D' ρ d d') : core d'.disk = core D' := by
  have e1 : d.disk.filling = D.filling := congrArg (fun q : Core x => q.1.1) hD
  have e2 : d.disk.blue = D.blue := congrArg (fun q : Core x => q.2) hD
  refine core_eq (P1311.caller_located h.bit' hd') h.located' (finiteCaller_valid hd').1 h.inj' ?_ ?_ fun i b b' hb hb' => ?_
  · rw [h.per, hl.disk.per, e1]
  · rw [h.blue, hl.disk.blue, e2]
  · obtain ⟨a, ha⟩ := bd_exists D.filling.2 h.pos i
    obtain ⟨a', h1, h2⟩ := core_slot hD ha
    exact (h.one _ _ _ _ (hl.disk.slots i a' b h1 hb) (h.slots i a b' ha hb')).1 h2

/-- It was not cut off. -/
theorem not_cut (h : Outside x x' D D' ρ) {d g : FC x} (hD : core d.disk = core D) (ht : terminalCaller x.2.1 g = some d)
    (hH : HoleDisk l x' D') (hr : ∀ g', finiteCaller x' l.dropLast = some g' →
      List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 g) (callerTrace x'.2.1 g')) : ¬ Cut x' l := by
  rintro ⟨d', g', h1, h2, a', ha', rfl⟩
  have key : ∀ {L L'}, List.Forall₂ (EventLift D D' ρ) L L' → a' ∈ L' → ∃ a ∈ L, EventLift D D' ρ a a' := by
    intro L L' h
    induction h with
    | nil => intro h; cases h
    | cons hab _ ih =>
      intro h
      rcases List.mem_cons.1 h with rfl | h
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨a, h3, h4⟩ := ih h
        exact ⟨a, List.mem_cons_of_mem _ h3, h4⟩
  obtain ⟨a, ha, he⟩ := key (hr g' h2) ha'
  have hs := hH.range h1
  rw [P505.detachedCaller_disk] at hs
  obtain ⟨b, hb⟩ := bd_exists D.filling.2 h.pos 0
  obtain ⟨b', hb'⟩ := bd_exists D'.filling.2 (by rw [h.per]; exact h.pos) 0
  have h3 : D.dart b ∈ range a.child.dart := (he.child.mem _ _ (h.slots 0 b b' hb hb')).2 (by change D'.dart b' ∈ range a'.child.dart; rw [hs]; exact ⟨b', rfl⟩)
  have h4 : rg d.disk = rg D := congrArg (fun q : Core x => Set.range q.1.2) hD
  exact disjoint_left.1 ((survivor_last ht).2.2.2 a ha) h3 (show D.dart b ∈ rg d.disk by rw [h4]; exact ⟨b, rfl⟩)

/-- **Both fans**, from the two root callers. -/
theorem fan_of (hT : TraceLift) (hS : StopRoute) {d : FC x} (h : Outside x x' D D' ρ) (ht : Tape x x' ρ)
    (h0 : ∀ a : S12.Address, a = [] ∨ a = [0] → Option.Rel (CallerLift D D' ρ) (finiteCaller x a) (finiteCaller x' a))
    (hd : finiteCaller x l = some d) (hD : core d.disk = core D) (l1 : l ≠ []) (l2 : l ≠ [0]) (hc : ¬ Cut x l)
    (hp : SameProf x x' D D' d.sourceIndex) : Lifts l x x' D D' ρ ∧ ¬ Cut x' l := by
  obtain ⟨g, hg, hgd⟩ := survivor hd l1 l2 hc
  have hr : ∀ a, ¬ l <+: a → ∀ c c', finiteCaller x a = some c → finiteCaller x' a = some c' → CallerLift D D' ρ c c' →
      List.Forall₂ (EventLift D D' ρ) (callerTrace x.2.1 c) (callerTrace x'.2.1 c') := by
    intro a ha c c' hc hc' hl
    have v := finiteCaller_valid hc
    have v' := finiteCaller_valid hc'
    have k := P1311.caller_located h.bit hc
    have k' := P1311.caller_located h.bit' hc'
    rcases above_or_apart hc hd hD hg hgd ha with h1 | h1
    · exact hT x x' D D' ρ h ht c c' v v' k k' hl (.inl h1)
    · exact hS x x' D D' ρ _ h ht hp c c' v v' k k' hl h1
  have hcl := callers_lift h ht h0 hr
  have some_lift : ∀ {a c c'}, (l <+: a → a = l) → finiteCaller x a = some c → finiteCaller x' a = some c' → CallerLift D D' ρ c c' := by
    intro a c c' ha hc hc'
    have h1 := hcl a ha
    rw [hc, hc'] at h1
    cases h1; assumption
  have hole : HoleDisk l x' D' := by
    have h1 := hcl l fun _ => rfl
    rw [hd] at h1
    cases hd' : finiteCaller x' l with
    | none => rw [hd'] at h1; cases h1
    | some d' => exact ⟨d', hd', hole_lift h hd' hD (some_lift (fun _ => rfl) hd hd')⟩
  have hn : ¬ l <+: l.dropLast := by
    intro h1
    have h2 := h1.length_le
    have h3 := List.length_pos_of_ne_nil l1
    rw [List.length_dropLast] at h2
    omega
  exact ⟨⟨hole, hcl, fun a ha c c' hc hc' => hr a ha c c' hc hc' (some_lift (fun h => absurd h ha) hc hc')⟩,
    not_cut h hD hgd hole fun g' hg' => hr _ hn g g' hg hg' (some_lift (fun h => absurd h hn) hg hg')⟩

end CriticalFK.P1766
