import CriticalFK.P1375Plan
import CriticalFK.P1374
import CriticalFK.P1483Names

/-! P1483: `P1375.Gap2`. The caller of a terminal is one fixed primary cell `A`. A primary address which is no child of `A` is
never selected; a child of `A` is detached at the step of one jump of the limit, and this step stays on one side of the cut. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1483
open S48 S08 I01 P1153 P1374 P1375

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {a : S12.Address} {v : S12.PrimaryNode}

/-- Every address has a caller with a boundary, from some size on. -/
def Full (p : PrimaryData Ω) (ω : Ω) : Prop :=
  ∀ A, ∀ᶠ j in atTop, ∃ c, finiteCaller (p.finite j ω) A = some c ∧ 0 < c.disk.filling.1

/-- **Names are different** from some size on, against all other addresses at the same time. -/
theorem names_ev (hF : Full p ω) (b : S12.Address) : ∀ᶠ j in atTop, ∀ b' d,
    finiteCaller (p.finite j ω) b = some d → finiteCaller (p.finite j ω) b' = some d → b' = b := by
  obtain ⟨s, l, rfl⟩ : ∃ s l, b = sideAddress s l := ⟨_, _, (P661.sideAddress_sideOf b).symm⟩
  have h1 : ∀ᶠ j in atTop, ∀ A ∈ l.inits.toFinset, ∀ i ∈ Finset.range 2, ∃ k,
      finiteCaller (p.finite j ω) (sideAddress s (A ++ [i])) = some k ∧ 0 < k.disk.filling.1 :=
    (eventually_all_finset _).2 fun A _ => (eventually_all_finset _).2 fun i _ => hF _
  filter_upwards [h1, hF (sideAddress s l)] with j h2 ⟨c, h3, h4⟩ b' d h5 h6
  cases h3.symm.trans h5
  rw [← P661.sideAddress_sideOf b'] at h6 ⊢
  obtain ⟨h7, h8⟩ := finite_inj h4
    (fun A hA i hi => h2 A (List.mem_toFinset.2 ((List.mem_inits _ _).2 hA)) i (Finset.mem_range.2 hi)) h3 h6
  rw [← h7, ← h8]

/-- A detached caller has a number among the children. -/
theorem kid_name {x : PalmSample} {a : S12.Address} {c} {s : ℕ} {e} (hc : finiteCaller x a = some c)
    (he : (requestTrace x a)[s]? = some e) : ∃ i, finiteCaller x (P873.child a i) = some (detachedCaller x.2.1 c e) := by
  have ht : requestTrace x a = callerTrace x.2.1 c := by simp [requestTrace, hc]
  have hm : detachedCaller x.2.1 c e ∈ callerChildren x.2.1 c := by
    rw [callerChildren, List.mem_mergeSort]
    exact List.mem_append_left _ (List.mem_map_of_mem (ht ▸ List.mem_of_getElem? he))
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
  exact ⟨i, by rw [P873.finiteCaller_child, hc]; exact hi⟩

/-- The step which detaches a fixed child is the step at one jump of the limit. -/
theorem kid_step (g : Base p ω) (hF : Full p ω) (hv : (p.limit ω).tree a = .inr v) (i : ℕ) :
    ∃ (I : ℕ → ℕ) (τ : ℝ≥0), G (path v) τ ≠ 0 ∧ At p ω a v I τ ∧ ∀ᶠ j in atTop, ∃ e c,
      (requestTrace (p.finite j ω) a)[I j]? = some e ∧ finiteCaller (p.finite j ω) a = some c ∧
      finiteCaller (p.finite j ω) (P873.child a i) = some (detachedCaller (p.finite j ω).2.1 c e) := by
  obtain ⟨f, κ, r, η, hκ, hη, h⟩ := g.req a i ((hF (P873.child a i)).mono fun j ⟨c, hc, _⟩ => ⟨c, hc⟩).frequently
  obtain ⟨I, τ, -, h1, h2, h3⟩ := jump_selected g hv hκ (f := f) (r := r)
    (h.mono fun j ⟨_, s, e, c, q, _⟩ => by rw [q]; rfl).frequently
  refine ⟨I, τ, h1, h2, ?_⟩
  filter_upwards [h, h3] with j ⟨_, s, e, c, q1, q2, q3, q4⟩ h4
  cases q1.symm.trans h4
  exact ⟨e, c, q2, q3, q4⟩

/-- A jump step stays on one side of an end of a window. -/
theorem side_ev (g : Base p ω) (hv : (p.limit ω).tree a = .inr v) {f I : ℕ → ℕ} {t τ : ℝ≥0} (hf : End p ω a v f t)
    (h0 : G (path v) τ ≠ 0) (hI : At p ω a v I τ) : (∀ᶠ j in atTop, f j ≤ I j) ∨ ∀ᶠ j in atTop, ¬ f j ≤ I j := by
  rcases lt_trichotomy t τ with h | rfl | h
  · exact Or.inl ((lt_ev g tendsto_id (hf.tendsto g hv) (at_tendsto g hv hI) (NNReal.coe_lt_coe.2 h)).mono fun j h => h.le)
  · obtain ⟨-, I', c, hc, h1, h2⟩ := hf.resolve_left fun h => h0 h.1
    have h3 := h1.same g hv hI
    rcases Nat.eq_zero_or_pos c with rfl | hc
    · exact Or.inl (by filter_upwards [h2, h3] with j h4 h5; omega)
    · exact Or.inr (by filter_upwards [h2, h3] with j h4 h5; omega)
  · exact Or.inr ((lt_ev g tendsto_id (at_tendsto g hv hI) (hf.tendsto g hv) (NNReal.coe_lt_coe.2 h)).mono fun j h => not_le.2 h)

/-- **Selection at one sample.** -/
theorem stable_of {p : PrimaryData Unit} (g : Base p ()) (hF : Full p ()) {h : ℕ} {m : MosaicMarks}
    (hm : ∀ a v, (p.limit ()).tree a = .inr v → ∀ lo hi k, 0 ≤ ((lo:ℚ):ℝ) → lo < hi →
      G (path v) (mosaicTime m (.mark lo hi k)).toNNReal = 0)
    (hV : P1179.EventuallyValid p h m) {i : ℕ} {n : S12.Address} {t : MosaicTime}
    (hr : (mosaicRequests h)[i]? = some (.terminal n t)) (b : S12.Address) :
    (∀ᶠ j in atTop, TerminalSelect (p.finite j ()) (p.scale j) h m n t b) ∨
      ∀ᶠ j in atTop, ¬ TerminalSelect (p.finite j ()) (p.scale j) h m n t b := by
  have hq : Positive (mosaicRequests h) := P1311.Legal.positive (p := p) (ω := ()) (m := m) hV
  have hv := P1311.Legal.at (p := p) (ω := ()) (m := m) hV hr
  obtain ⟨a, v, ha, hf⟩ := follow g n (hv.mono fun j hj => P1311.state_caller hj.2.1)
  by_cases h0 : t = .start
  · subst h0
    simp only [TerminalSelect, ite_true]
    by_cases hb : a = b
    · subst hb
      left
      filter_upwards [hf, hF a] with j h1 ⟨c, h2, _⟩
      exact ⟨c, h1.trans h2, h2⟩
    · right
      filter_upwards [hf, names_ev hF b] with j h1 h2
      rintro ⟨c, h3, h4⟩
      exact hb (h2 a c h4 (h1 ▸ h3))
  have ht : ∀ᶠ j in atTop, ValidTime (p.finite j ()) (p.scale j) (mosaicRequests h) m n t := hv.mono fun j hj => hj.2.2.2.1
  obtain ⟨f, s, hf1, hf2⟩ := end_of g ha hf hq ht fun lo hi k e => by
    subst e
    obtain ⟨j, hj⟩ := ht.exists
    exact hm a v ha lo hi k hj.1.1 hj.1.2.1
  have hsel : ∀ᶠ j in atTop, (TerminalSelect (p.finite j ()) (p.scale j) h m n t b ↔
      ∃ s e c, f j ≤ s ∧ (requestTrace (p.finite j ()) a)[s]? = some e ∧ finiteCaller (p.finite j ()) a = some c ∧
        finiteCaller (p.finite j ()) b = some (detachedCaller (p.finite j ()).2.1 c e)) := by
    filter_upwards [hf, hf2] with j h1 h2
    simp only [TerminalSelect, ite_eq_right h0, h2, trace_same h1, h1]
  by_cases hb : ∃ i, P873.child a i = b
  · obtain ⟨i, rfl⟩ := hb
    obtain ⟨I, τ, h1, h2, h3⟩ := kid_step g hF ha i
    refine (side_ev g ha hf1 h1 h2).imp (fun h4 => ?_) fun h4 => ?_
    · filter_upwards [hsel, h3, h4] with j h5 ⟨e, c, q1, q2, q3⟩ h6
      exact h5.2 ⟨I j, e, c, h6, q1, q2, q3⟩
    · filter_upwards [hsel, h3, h4, hF (P873.child a i)] with j h5 ⟨e, c, q1, q2, q3⟩ h6 ⟨d, h7, h8⟩ h9
      obtain ⟨s', e', c', r0, r1, r2, r3⟩ := h5.1 h9
      cases q2.symm.trans r2
      cases h7.symm.trans q3
      rw [P505.detachedCaller_disk] at h8
      have htr : requestTrace (p.finite j ()) a = callerTrace (p.finite j ()).2.1 c := by simp [requestTrace, q2]
      rw [htr] at q1 r1
      obtain rfl := step_unique q1 r1 h8 (Option.some.inj (q3.symm.trans r3))
      exact h6 r0
  · right
    filter_upwards [hsel, names_ev hF b] with j h5 h6 h9
    obtain ⟨s', e', c', -, r1, r2, r3⟩ := h5.1 h9
    obtain ⟨i, hi⟩ := kid_name r2 r1
    exact hb ⟨i, h6 _ _ r3 hi⟩

theorem full_of {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {T : TreeSpace Ω} {Φ : FanSpace T Z}
    {P : ℕ → ℝ} {x : ℕ → PalmSample} {q : ℝ × (Bool → Z)} {e : Bool → S08.SphereClosureMap}
    {H : ∀ j, ST1.FlagSphere (ST1.representative (x j).2.1.1.1).1.val ≃ₜ ST1.Sphere} {L : PrimaryLimit}
    (hq : P1376.Typical Φ q) (hS : P660.Seen Φ P x q e H L) : Full (P660.oneData P x H L) () := by
  intro A
  obtain ⟨h1, -, hr, -, hp, -⟩ := hS
  have hl : 0 < q.1 * Φ.size (q.2 (P661.sideOf A).1) (P661.sideOf A).2 := mul_pos hr (P660.size_pos (hq.pair _).2.1 _ [])
  filter_upwards [(hp _ hl).2 (P661.sideOf A).1 (P661.sideOf A).2] with j ⟨c, hc, hn⟩
  rw [P661.sideAddress_sideOf] at hc
  refine ⟨c, hc, Nat.pos_of_ne_zero fun h0 => ?_⟩
  have h2 := (abs_lt.1 hn.1).1
  rw [h0, Nat.cast_zero, zero_div] at h2
  linarith

/-- **`P1375.Gap2`**, without hypotheses. -/
theorem Gap2_of : CriticalFK.P1375.Gap2 := by
  intro Ω Z _ _ _ _ T Φ hΦ h0
  filter_upwards [P1376.typical_ae hΦ] with q hq
  intro P x e H L hS hE hR h
  filter_upwards [P1179.marks_avoid_nodes Φ q] with m hm hv i n t hr b
  refine stable_of (base_of h0 hq hS hE hR) (full_of hq hS) (fun a v ha lo hi k hlo hlt => ?_) hv hr b
  refine quiet h0 hq hS ha ?_
  obtain ⟨h1, -, h2⟩ := hm lo hi k hlt
  rwa [Real.coe_toNNReal _ (hlo.trans h1.le)]

end CriticalFK.P1483
#print axioms CriticalFK.P1483.Gap2_of
#check (CriticalFK.P1483.Gap2_of : CriticalFK.P1375.Gap2)
