import CriticalFK.P1471Sweep
import CriticalFK.P1159Owner

/-! P1471: where the callers below an entry stand in the tree. Either there is none from some size on, or the caller has the disk of one caller l of the
tree which is stopped at an end f of a window (`Site`); f = 0 if it is this caller itself. The addresses e whose disks lie strictly inside are from
some size on those below the children of l which are cut off after f (`Region`). -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1471
open I01 S08 P1153 P1159 P560

/-! States of a caller of the tree. -/

theorem state_next {x : PalmSample} {a : S12.Address} {s : ℕ} {e} (h : (requestTrace x a)[s]? = some e) : requestState x a (s + 1) = some e.after := by
  cases hc : finiteCaller x a with
  | none => simp [requestTrace, hc] at h
  | some c =>
    simp only [requestTrace, hc, Option.map_some, Option.getD_some] at h
    simp [requestState, hc, h]

theorem state_prev {x : PalmSample} {a : S12.Address} {s : ℕ} {z} (h : requestState x a (s + 1) = some z) :
    ∃ y e, requestState x a s = some y ∧ (requestTrace x a)[s]? = some e ∧ z = e.after := by
  cases hc : finiteCaller x a with
  | none => simp [requestState, hc] at h
  | some c =>
    simp only [requestState, hc, Option.bind_eq_bind, Option.bind_some, Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel] at h
    obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.1 h
    have ht : (requestTrace x a)[s]? = some e := by simp only [requestTrace, hc, Option.map_some, Option.getD_some]; exact he
    cases s with
    | zero => exact ⟨_, e, by simp only [requestState, hc, Option.bind_eq_bind, Option.bind_some, ite_true]; rfl, ht, rfl⟩
    | succ s =>
      have hl := (List.getElem?_eq_some_iff.1 ht).1
      exact ⟨_, e, state_next (List.getElem?_eq_getElem (by omega : s < _)), ht, rfl⟩

theorem state_anti {x : PalmSample} {a : S12.Address} {i j : ℕ} (hij : i ≤ j) {y w} (hy : requestState x a i = some y)
    (hw : requestState x a j = some w) : range w.disk.dart ⊆ range y.disk.dart := by
  induction j generalizing w with
  | zero => obtain rfl : i = 0 := by omega
            cases hy.symm.trans hw; exact subset_rfl
  | succ j ih =>
    rcases hij.lt_or_eq with h | rfl
    · obtain ⟨u, e, h1, h2, rfl⟩ := state_prev hw
      exact (P913.event_split (P872.request_step h1 h2).1).2.1.trans (ih (by omega) h1)
    · cases hy.symm.trans hw; exact subset_rfl

theorem state_at {x : PalmSample} {a : S12.Address} {s : ℕ} {e} (h : (requestTrace x a)[s]? = some e) : ∃ y, requestState x a s = some y := by
  obtain ⟨y, _, h1, -, -⟩ := state_prev (state_next h)
  exact ⟨y, h1⟩

/-- What is cut off after the stop lies in the stopped disk. -/
theorem late_sub {x : PalmSample} {a : S12.Address} {i s : ℕ} (h : i ≤ s) {y e} (hy : requestState x a i = some y)
    (he : (requestTrace x a)[s]? = some e) : range e.child.dart ⊆ range y.disk.dart := by
  obtain ⟨u, hu⟩ := state_at he
  exact (P913.event_split (P872.request_step hu he).1).1.trans (state_anti h hy hu)

/-- What is cut off before the stop is apart from the stopped disk. -/
theorem early_apart {x : PalmSample} {a : S12.Address} {i s : ℕ} (h : s < i) {y e} (hy : requestState x a i = some y)
    (he : (requestTrace x a)[s]? = some e) : Disjoint (range e.child.dart) (range y.disk.dart) := by
  obtain ⟨u, hu⟩ := state_at he
  exact (P913.event_split (P872.request_step hu he).1).2.2.mono_right (state_anti h (state_next he) hy)

theorem state_zero {x : PalmSample} {a : S12.Address} {c} (hc : finiteCaller x a = some c) :
    ∃ y, requestState x a 0 = some y ∧ y.disk = c.disk := by
  exact ⟨_, by simp only [requestState, hc, Option.bind_eq_bind, Option.bind_some, ite_true]; rfl, rfl⟩

theorem dart_nonempty {n : ℕ+} {M : ST1.Decorated n} {D : EmbeddedDisk M} (h : 0 < D.filling.1) : (range D.dart).Nonempty := by
  by_contra h0
  rw [not_nonempty_iff_eq_empty] at h0
  exact P874.key_ne_of_disjoint h (by rw [h0]; exact disjoint_empty _ : Disjoint (range D.dart) (range D.dart)) rfl

/-! Places. -/

section
variable {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)} {l : S12.Address} {v : S12.PrimaryNode}
  {f : ℕ → ℕ} {θ : ℝ≥0}

/-- The callers E j have the disk of the caller at l, stopped at f. -/
structure Site (P : ℕ → ℝ) (x : ℕ → PalmSample) (t : S12.PrimaryInput) (H : ∀ j, Placement (x j))
    (E : ∀ j, Option (FanCaller (ST1.representative (x j).2.1.1.1))) (l : S12.Address) (v : S12.PrimaryNode) (f : ℕ → ℕ) (θ : ℝ≥0) : Prop where
  node : t l = .inr v
  stop : P1374.End (seqData P x t H) () l v f θ
  early : (θ : ℝ) < (life v).toReal
  spot : ∀ᶠ j in atTop, ∃ d z, E j = some d ∧ requestState (x j) l (f j) = some z ∧ range d.disk.dart = range z.disk.dart ∧ d.disk.cell = z.disk.cell

/-- Addresses below a child of l which is cut off after f. -/
def Region (x : ℕ → PalmSample) (l : S12.Address) (f : ℕ → ℕ) : Set S12.Address := {e | ∃ k, Kept x l f k ∧ Under (P873.child l k) e}

/-- A caller of the tree, not stopped. -/
theorem site_full (K : Good P x t H) {E : ∀ j, Option (FanCaller (ST1.representative (x j).2.1.1.1))}
    (h : ∀ᶠ j in atTop, E j = finiteCaller (x j) l) : ∃ v, Site P x t H E l v (fun _ => 0) 0 := by
  obtain ⟨v, hv, -⟩ := K.fine.good.node l
  have G0 := K.jumps hv
  refine ⟨v, hv, Or.inl ⟨P966.G_zero _, fun j => by simp⟩, by rw [NNReal.coe_zero]; exact ENNReal.toReal_pos G0.life_pos.ne' G0.life_top, ?_⟩
  filter_upwards [h, K.full l] with j h1 ⟨d, h2, _⟩
  have h2 : finiteCaller (x j) l = some d := h2
  obtain ⟨y, h3, h4⟩ := state_zero h2
  exact ⟨d, y, h1.trans h2, h3, by rw [h4], by rw [h4]⟩

/-- **Which callers of the tree lie strictly inside.** -/
theorem Site.region (K : Good P x t H) {E : ∀ j, Option (FanCaller (ST1.representative (x j).2.1.1.1))} (S : Site P x t H E l v f θ)
    (e : S12.Address) :
    (e ∈ Region x l f → ∀ᶠ j in atTop, ∃ d d', E j = some d ∧ finiteCaller (x j) e = some d' ∧ range d'.disk.dart ⊂ range d.disk.dart) ∧
      (e ∉ Region x l f → ∀ᶠ j in atTop, ¬ ∃ d d', E j = some d ∧ finiteCaller (x j) e = some d' ∧ range d'.disk.dart ⊂ range d.disk.dart) := by
  have step : ∀ k, ∃ I, P1696.Cuts x l k I := fun k => by
    obtain ⟨I, -, -, -, h⟩ := P1483.kid_step K.base K.full S.node k; exact ⟨I, h⟩
  constructor
  · rintro ⟨k, hk, hu⟩
    obtain ⟨k', hk', hne⟩ : ∃ k', Kept x l f k' ∧ k' ≠ k := by
      obtain ⟨k', h1, h2⟩ := (kept_infinite K S.node S.stop S.early).exists_notMem_finite (finite_singleton k)
      exact ⟨k', h1, h2⟩
    obtain ⟨I, hI⟩ := step k
    obtain ⟨I', hI'⟩ := step k'
    filter_upwards [S.spot, hI, hI', hk I hI, hk' I' hI', K.full e, K.full (P873.child l k'),
      P1483.names_ev K.full (P873.child l k)] with j ⟨d, z, h1, h2, h3, _⟩ ⟨ev, ca, q1, q2, q3⟩ ⟨ev', ca', q1', q2', q3'⟩ h5 h6 ⟨d', h7, _⟩ ⟨g, h8, h9⟩ h10
    have h7 : finiteCaller (x j) e = some d' := h7
    have h8 : finiteCaller (x j) (P873.child l k') = some g := h8
    refine ⟨d, d', h1, h7, ?_⟩
    have r1 := sub_of_under h7 q3 hu
    rw [P505.detachedCaller_disk] at r1
    rw [h3]
    refine ⟨r1.trans (late_sub h5 h2 q1), fun h => ?_⟩
    have r2 := late_sub h6 h2 q1'
    have hgd : g.disk = ev'.child := by rw [Option.some.inj (h8.symm.trans q3'), P505.detachedCaller_disk]
    have r3 := (r2.trans h).trans r1
    have h9 : 0 < g.disk.filling.1 := h9
    rw [hgd] at h9
    have r4 := step_eq q1' q1 h9 subset_rfl r3
    rw [r4] at q1'
    cases q1.symm.trans q1'
    cases q2.symm.trans q2'
    exact hne (P1696.child_inj (h10 _ _ q3 q3'))
  · intro hn
    by_cases hc : ∃ k, Under (P873.child l k) e
    · obtain ⟨k, hu⟩ := hc
      have hk : ¬ Kept x l f k := fun h => hn ⟨k, h, hu⟩
      obtain ⟨I, hI⟩ := step k
      obtain ⟨h, -⟩ | ⟨-, hlt⟩ := kept_or K S.node S.stop k hI
      · exact absurd h hk
      filter_upwards [S.spot, hI, hlt, K.full e] with j ⟨d, z, h1, h2, h3, _⟩ ⟨ev, ca, q1, q2, q3⟩ h5 ⟨g, h7, h8⟩
      rintro ⟨d₁, d', r1, r2, r3⟩
      cases h1.symm.trans r1
      cases (show finiteCaller (x j) e = some g from h7).symm.trans r2
      have r4 := sub_of_under r2 q3 hu
      rw [P505.detachedCaller_disk] at r4
      obtain ⟨y, hy⟩ := dart_nonempty h8
      exact disjoint_left.1 (early_apart h5 h2 q1) (r4 hy) (h3 ▸ r3.1 hy)
    · filter_upwards [S.spot, K.full e, K.full l] with j ⟨d, z, h1, h2, h3, _⟩ ⟨g, h7, h8⟩ ⟨ca, h9, _⟩
      have h9 : finiteCaller (x j) l = some ca := h9
      rintro ⟨d₁, d', r1, r2, r3⟩
      cases h1.symm.trans r1
      cases (show finiteCaller (x j) e = some g from h7).symm.trans r2
      obtain ⟨y, hy, hyd⟩ := state_zero h9
      have r4 : range z.disk.dart ⊆ range ca.disk.dart := by rw [← hyd]; exact state_anti (Nat.zero_le _) hy h2
      rw [h3] at r3
      by_cases hu : Under e l
      · exact r3.2 (r4.trans (sub_of_under h9 r2 hu))
      · have hu' : ¬ Under l e := fun h => hc (strict_child h hu)
        obtain ⟨y, hy⟩ := dart_nonempty h8
        exact disjoint_left.1 (apart_of h9 r2 hu' hu) (r4 (r3.1 hy)) hy

end
end CriticalFK.P1471
#print axioms CriticalFK.P1471.Site.region
