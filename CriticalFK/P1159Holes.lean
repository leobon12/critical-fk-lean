import CriticalFK.P1159Piece

/-! P1159: `HoleSweeps`: whether a disk is a hole is decided by the sweeps which own it. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal NNReal Classical
namespace CriticalFK.P1159
open I01 S08 P1153 P594

variable {c : FiniteChartCode} {P : ℕ → ℝ} {x : ℕ → PalmSample} {t : S12.PrimaryInput} {H : ∀ j, Placement (x j)}
  {m : ℕ → MosaicMarks}

/-- Every disk has a triangle from some size on. -/
theorem flag_ev (hT : TreeGood t) (hS : Seq P x t) (hF : P1483.Full (seqData P x t H) ()) (a : S12.Address) :
    ∀ᶠ j in atTop, ∃ d, finiteCaller (x j) a = some d ∧ 0 < d.disk.filling.1 ∧ ∃ y, Sum.inl y ∈ range d.disk.dart := by
  obtain ⟨v, -, -, -, h0⟩ := hT.node a
  have hc : Continuous nodeArea := by
    unfold nodeArea
    refine continuous_sum_dom.2 ⟨continuous_const, ?_⟩
    change Continuous fun v : S12.PrimaryNode => v.2.2.2.2.2.1
    fun_prop
  filter_upwards [hF a, (hc.tendsto _).comp (hS.node a) |>.eventually_const_lt h0] with j ⟨d, h1, h2⟩ h3
  change finiteCaller (x j) a = some d at h1
  refine ⟨d, h1, h2, flag_of (P872.exact_caller (x j) a h1).good ?_⟩
  by_contra hn
  have h4 : S03.diskVolume d.disk.filling.2 = 0 := by omega
  simp only [Function.comp, finitePrimary, h1, nodeArea, Sum.elim_inr, callerNode, h4, Nat.cast_zero, mul_zero,
    ENNReal.ofReal_zero, lt_self_iff_false] at h3

/-- Whether a disk is cut off by a step is settled. -/
theorem cutAway_settles (hT : TreeGood t) (g : P1374.Base (seqData P x t H) ()) (hF : P1483.Full (seqData P x t H) ())
    (l : S12.Address) : Settles fun j => CutAway (x j) l := by
  by_cases h : ∃ k, P873.child l.dropLast k = l
  · obtain ⟨k, hk⟩ := h
    obtain ⟨v, hv, -⟩ := hT.node l.dropLast
    obtain ⟨I, τ, -, -, h3⟩ := P1483.kid_step g hF (a := l.dropLast) (v := v) hv k
    left
    filter_upwards [h3] with j ⟨e, b, q1, q2, q3⟩
    change finiteCaller (x j) _ = _ at q2 q3
    change (requestTrace (x j) _)[_]? = _ at q1
    rw [hk] at q3
    refine ⟨_, b, q3, q2, e, ?_, rfl⟩
    have h4 : e ∈ requestTrace (x j) l.dropLast := List.mem_of_getElem? q1
    have h5 : requestTrace (x j) l.dropLast = callerTrace (x j).2.1 b := by unfold requestTrace; rw [q2]; rfl
    exact h5 ▸ h4
  · right
    filter_upwards [P1483.names_ev hF l] with j h1
    rintro ⟨d, b, q1, q2, e, he, rfl⟩
    obtain ⟨s, hs⟩ := List.getElem?_of_mem he
    obtain ⟨i, hi⟩ := P1483.kid_name (x := x j) (a := l.dropLast) q2 (s := s) (e := e) (by simpa [requestTrace, q2] using hs)
    exact h ⟨i, h1 _ _ q1 hi⟩

/-- The callers of the requests along the sequence. -/
theorem names_settle (hT : TreeGood t) (g : P1374.Base (seqData P x t H) ()) (hF : P1483.Full (seqData P x t H) ())
    (hR : ∀ j, c.Realized (x j) (P j) (m j)) (l : S12.Address) :
    (∀ᶠ j in atTop, ∀ d, finiteCaller (x j) l = some d → ¬ ∀ q ∈ mosaicRequests c.key.requests, ∀ e, mosaicCaller (x j) q.address = some e →
      ¬ range e.disk.dart ⊆ range d.disk.dart) ∨
    ∃ ad, ∀ᶠ j in atTop, Names (x j) (mosaicRequests c.key.requests) l ad ∧
      ∀ d, finiteCaller (x j) l = some d → ∀ q ∈ mosaicRequests c.key.requests, ∀ e, mosaicCaller (x j) q.address = some e →
        ¬ range e.disk.dart ⊆ range d.disk.dart := by
  have h1 : ∀ i : ℕ, ∃ a, ∀ r, (mosaicRequests c.key.requests)[i]? = some r →
      ∀ᶠ j in atTop, mosaicCaller (x j) r.address = finiteCaller (x j) a := by
    intro i
    cases hr : (mosaicRequests c.key.requests)[i]? with
    | none => exact ⟨[], by simp⟩
    | some r =>
      obtain ⟨a, v, -, h⟩ := follow_at g hR hr
      exact ⟨a, by rintro r' h'; cases h'; exact h⟩
  choose ad had using h1
  by_cases hu : ∃ i r, (mosaicRequests c.key.requests)[i]? = some r ∧ Under l (ad i)
  · left
    obtain ⟨i, r, hr, hu⟩ := hu
    filter_upwards [had i r hr, hF (ad i)] with j h2 ⟨e, h3, _⟩ d hd h4
    change finiteCaller (x j) _ = _ at h3
    exact h4 r (List.mem_of_getElem? hr) e (h2.trans h3) (sub_of_under h3 hd hu)
  · right
    push Not at hu
    refine ⟨ad, ?_⟩
    have h2 : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (mosaicRequests c.key.requests).length, ∀ r, (mosaicRequests c.key.requests)[i]? = some r →
        (mosaicCaller (x j) r.address = finiteCaller (x j) (ad i) ∧ ¬ Under l (ad i) ∧
          ∀ k, Under (P873.child (ad i) k) l → ∃ (s : ℕ) (e : PeelEvent (ST1.representative (x j).2.1.1.1)) (K : _),
            (mosaicTrace (x j) r.address)[s]? = some e ∧ finiteCaller (x j) (P873.child (ad i) k) = some K ∧ K.disk = e.child) ∧
        ∀ d, finiteCaller (x j) l = some d → ∀ e, mosaicCaller (x j) r.address = some e → ¬ range e.disk.dart ⊆ range d.disk.dart := by
      refine (Filter.eventually_all_finset _).2 fun i hi => ?_
      obtain ⟨r, hr⟩ : ∃ r, (mosaicRequests c.key.requests)[i]? = some r := ⟨_, List.getElem?_eq_getElem (Finset.mem_range.1 hi)⟩
      have h3 : ∀ᶠ j in atTop, ∀ k, Under (P873.child (ad i) k) l → ∃ (s : ℕ) (e : PeelEvent (ST1.representative (x j).2.1.1.1)) (K : _),
          (requestTrace (x j) (ad i))[s]? = some e ∧ finiteCaller (x j) (P873.child (ad i) k) = some K ∧ K.disk = e.child := by
        by_cases hk : ∃ k, Under (P873.child (ad i) k) l
        · obtain ⟨k, hk⟩ := hk
          obtain ⟨v, hv, -⟩ := hT.node (ad i)
          obtain ⟨I, τ, -, -, h3⟩ := P1483.kid_step g hF (a := ad i) (v := v) hv k
          filter_upwards [h3] with j ⟨e, b, q1, q2, q3⟩ k' hk'
          cases child_unique hk hk'
          exact ⟨I j, e, _, q1, q3, P505.detachedCaller_disk _ _ _⟩
        · exact .of_forall fun j k hk' => absurd ⟨k, hk'⟩ hk
      filter_upwards [had i r hr, h3, hF (ad i), hF (P873.child (ad i) 0), hF (P873.child (ad i) 1)] with j h4 h5 ⟨b, h6, h7⟩ k0 k1 r' hr'
      cases hr.symm.trans hr'
      refine ⟨⟨h4, hu i r hr, ?_⟩, fun d hd e he hs => ?_⟩
      · rw [P1374.trace_same h4]; exact h5
      · cases (h4.symm.trans he).symm.trans h6
        refine hu i r hr (under_of_sub h6 h7 (fun i hi => ?_) hd hs)
        interval_cases i
        exacts [k0, k1]
    filter_upwards [h2] with j h2
    refine ⟨fun i r hr => (h2 i (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1) r hr).1, fun d hd q hq e he => ?_⟩
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hq
    exact (h2 i (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hi).1) q hi).2 d hd e he

theorem HoleSweeps_of : HoleSweeps := by
  intro c _ _ l P x t H m hT hS g hF hR hown
  rcases names_settle hT g hF hR l with h | ⟨ad, had⟩
  · right
    filter_upwards [h] with j h
    rintro ⟨-, d, hd, h2, -⟩
    exact h d hd h2
  rcases cutAway_settles hT g hF l with hcut | hcut
  swap
  · exact Or.inr (hcut.mono fun j h h' => h h'.1)
  -- one owner from some size on
  have key : ∃ i, ∀ᶠ j in atTop, ∃ d, finiteCaller (x j) l = some d ∧ 0 < d.disk.filling.1 ∧
      (Owned c (P j) l i (x j, m j) ∨ Kept (x j) (P j) (mosaicRequests c.key.requests) (m j) d.disk i) := by
    by_cases h : ∃ i, ∀ᶠ j in atTop, Owned c (P j) l i (x j, m j)
    · obtain ⟨i, h⟩ := h
      refine ⟨i, ?_⟩
      filter_upwards [h, hF l] with j h1 ⟨d, h2, h3⟩
      exact ⟨d, h2, h3, Or.inl h1⟩
    · rw [not_exists] at h
      have h1 : ∀ᶠ j in atTop, ∀ i, ¬ Owned c (P j) l i (x j, m j) := by
        have h2 : ∀ᶠ j in atTop, ∀ i ∈ Finset.range (mosaicRequests c.key.requests).length, ¬ Owned c (P j) l i (x j, m j) :=
          (Filter.eventually_all_finset _).2 fun i _ => (hown i).resolve_left (h i)
        filter_upwards [h2] with j h2 i h3
        obtain ⟨d, p, -, h4, -⟩ := id h3
        obtain ⟨r, hr, -⟩ := piece_request h4
        exact h2 i (Finset.mem_range.2 (List.getElem?_eq_some_iff.1 hr).1) h3
      have h2 : ∀ᶠ j in atTop, Names (x j) (mosaicRequests c.key.requests) l ad ∧ ∃ d, finiteCaller (x j) l = some d ∧
          0 < d.disk.filling.1 ∧ ∃ i, Kept (x j) (P j) (mosaicRequests c.key.requests) (m j) d.disk i ∧ Under (ad i) l := by
        filter_upwards [h1, had, flag_ev hT hS hF l] with j h3 h4 ⟨d, h5, h6, y, hy⟩
        exact ⟨h4.1, d, h5, h6, (owner_exists (hR j) h4.1 h5 hy).resolve_left fun ⟨i, hi⟩ => h3 i hi⟩
      obtain ⟨j₀, hN₀, d₀, h3, h4, i₀, h5, h6⟩ := h2.exists
      refine ⟨i₀, ?_⟩
      filter_upwards [h2] with j ⟨hN, d, h7, h8, i, h9, h10⟩
      refine ⟨d, h7, h8, Or.inr ?_⟩
      have hi : i = i₀ := by
        obtain ⟨n, u, hr, -⟩ := id h9
        obtain ⟨n', u', hr', -⟩ := id h5
        rcases List.prefix_or_prefix_of_prefix h6.2 h10.2 with q | q
        · exact (kept_unique (hR j₀) hN₀ h3 h4 h5 hr ⟨h6.1.trans h10.1.symm, q⟩ h10).symm
        · exact kept_unique (hR j) hN h7 h8 h9 hr' ⟨h10.1.trans h6.1.symm, q⟩ h6
      exact hi ▸ h9
  obtain ⟨i, hi⟩ := key
  by_cases hg : ∀ g ∈ c.groups, i ∉ g
  · left
    filter_upwards [hi, had, hcut] with j ⟨d, h1, h2, h3⟩ h4 h5
    exact (hole_iff (hR j) h2 h3 h1).2 ⟨h5, h4.2 d h1, hg⟩
  · right
    filter_upwards [hi] with j ⟨d, h1, h2, h3⟩ h4
    exact hg ((hole_iff (hR j) h2 h3 h1).1 h4).2.2

end CriticalFK.P1159
#print axioms CriticalFK.P1159.HoleSweeps_of
