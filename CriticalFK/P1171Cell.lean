import CriticalFK.P1171Defs
import CriticalFK.P209Enc

/-! P1171: deterministic facts on the selected cells. Every side of the inner system below the
marked wall is a selected cell, for some rational point, rank and height step. -/
noncomputable section
set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint
open scoped Classical ENNReal
namespace CriticalFK.P1171
open S10 P801 P1080 P202

variable {p : Bool} {S : WallSystem} {V W W' : S10.Wall} {t s : Side}

theorem strictBetween_finite (hS : ValidSystem p S) (hV : V.Valid) (hW : W.Valid) :
    (strictBetween S V t W s).Finite := by
  have ntr : ∀ {Y : S10.Wall}, Y.Valid → ∀ w, (Y.side w).Nontrivial := by
    intro Y hY w
    have h := P209.sides hY w
    by_contra hn
    rw [not_nontrivial_iff] at hn
    obtain ⟨x, hx⟩ := h.connA.nonempty
    have e : Y.side w = {x} := hn.eq_singleton_of_mem hx
    have hc := h.clA
    rw [e, closure_singleton] at hc
    exact (P209.simple_trace_nontrivial hY.1).not_subsingleton (subsingleton_singleton.anti hc)
  refine (P209.sep_finite hS (ntr hW s) (ntr hV t.opp)
    (P209.sides hW s).connA.isPreconnected).subset ?_
  rintro A ⟨X, r, hX, rfl, h1, h2⟩
  refine ⟨X, r, hX, h1.subset, ?_, rfl⟩
  rw [P209.sub_iff (valid_of hS hX) (P209.side_open hV _), P209.opp_opp]
  exact ((P209.sides hV t).disj.mono_left h2).symm

/-- Two sides of one system with a common point, both inside a proper side, are nested. -/
theorem side_nested (hS : ValidSystem p S) (hV : V.Valid) (hW : Occurs S W) (hW' : Occurs S W')
    {r r' : Side} {x : ST3.Sphere} (hx : x ∈ W.side r) (hx' : x ∈ W'.side r')
    (h1 : W.side r ⊆ V.side t) (h2 : W'.side r' ⊆ V.side t) :
    W.side r ⊆ W'.side r' ∨ W'.side r' ⊆ W.side r := by
  have hWv := valid_of hS hW
  have hWv' := valid_of hS hW'
  by_cases he : W.loop = W'.loop
  · have hww : W = W' := by
      obtain ⟨n, hn⟩ := hW
      obtain ⟨m, hm⟩ := hW'
      have := hS.2.1 n m W W' hn hm he
      subst this
      exact Option.some.inj (hn.symm.trans hm)
    subst hww
    have : r' = r := by
      refine (P209.side_cases r r').resolve_right fun h => ?_
      subst h
      exact (P209.sides hWv r).disj.le_bot ⟨hx, hx'⟩
    exact Or.inl (this ▸ subset_rfl)
  have hd := disj_of hS hW hW' he
  have hA := P209.sides hWv r
  have hA' := P209.sides hWv' r'
  obtain ⟨u, hu⟩ := exists_side hWv (trace_connected hWv').isPreconnected hd.symm
  obtain ⟨u', hu'⟩ := exists_side hWv' (trace_connected hWv).isPreconnected hd
  rcases P209.side_cases r u with rfl | rfl
  · rcases P209.side_cases r' u' with rfl | rfl
    · -- both loops inside the other side: the two sides cover the sphere
      exfalso
      have hB : W'.side u'.opp ⊆ W.side u := by
        have hdis : Disjoint (W'.side u'.opp ∪ W'.loop.trace) W.loop.trace :=
          disjoint_union_left.2 ⟨hA'.disj.symm.mono_right hu', hd.symm⟩
        obtain ⟨y, hy⟩ := (trace_connected hWv').nonempty
        exact subset_union_left.trans (sub_side hWv
          (side_union_connected hWv' _).isPreconnected hdis ⟨y, Or.inr hy, hu hy⟩)
      obtain ⟨y, hy⟩ := (trace_connected hV).nonempty
      refine (side_disj hV t).le_bot ⟨?_, hy⟩
      rcases P1087.univ_of_side hWv' u' y with h | h | h
      · exact h2 h
      · exact h1 (hB h)
      · exact h1 (hu h)
    · right
      exact sub_side hWv hA'.connA.isPreconnected (hA'.disj.mono_right hu') ⟨x, hx', hx⟩
  · left
    exact sub_side hWv' hA.connA.isPreconnected (hA.disj.mono_right hu) ⟨x, hx, hx'⟩

/-- Rank and point determine the side. -/
theorem side_unique (hS : ValidSystem p S) (hV : V.Valid) (hW : Occurs S W) (hW' : Occurs S W')
    {x : ST3.Sphere} (hx : x ∈ W.side s) (hx' : x ∈ W'.side s)
    (h1 : W.side s ⊆ V.side t) (h2 : W'.side s ⊆ V.side t)
    (hk : (strictBetween S V t W s).encard = (strictBetween S V t W' s).encard) :
    W.side s = W'.side s := by
  have key : ∀ {W W' : S10.Wall}, Occurs S W → Occurs S W' → W'.side s ⊆ V.side t →
      (strictBetween S V t W s).encard = (strictBetween S V t W' s).encard →
      W.side s ⊆ W'.side s → W.side s = W'.side s := by
    intro W W' hW hW' h2 hk hsub
    by_contra hne
    have hss : W.side s ⊂ W'.side s := hsub.ssubset_of_ne hne
    have hfin := strictBetween_finite (t := t) (s := s) hS hV (valid_of hS hW)
    have hst : strictBetween S V t W' s ⊂ strictBetween S V t W s := by
      refine ⟨?_, fun h => ?_⟩
      · rintro A ⟨X, r, hX, rfl, h3, h4⟩
        exact ⟨X, r, hX, rfl, hss.trans h3, h4⟩
      · obtain ⟨X, r, -, he, h3, -⟩ := h ⟨W', s, hW', rfl, hss, h2⟩
        exact h3.ne rfl
    exact (hfin.subset hst.subset).encard_lt_encard hst |>.ne hk.symm
  rcases side_nested hS hV hW hW' hx hx' h1 h2 with h | h
  · exact key hW hW' h2 hk h
  · exact (key hW' hW h1 hk.symm h).symm

theorem sideWindow_congr (h : W.side s = W'.side s) : sideWindow W s = sideWindow W' s := by
  unfold sideWindow; rw [h]

/-- A selected cell is empty or a side of the inner system below the marked wall. -/
theorem selCell_cases (i : Idx) (y : Marked) : selCell i y = ⊥ ∨
    ∃ W, Selects i y W ∧ selCell i y = sideWindow W i.2.1 := by
  by_cases h : ∃ W, Selects i y W
  · exact Or.inr ⟨h.choose, h.choose_spec, by rw [selCell, dite_eq_left h]⟩
  · exact Or.inl (by rw [selCell, dite_eq_right h])

/-- **Coverage.** Every inner side below the marked wall is a selected cell. -/
theorem exists_selCell {T : WallSystem} {J : AuxiliaryField} (hS : ValidSystem p S)
    (hT : ValidSystem p T) (hgS : SphericalHierarchy J.rep S) (hgT : SphericalHierarchy J.rep T)
    (hW : Occurs S W) (hV : Occurs T V) (hsub : W.side s ⊆ V.side t) :
    ∃ (m k : ℕ) (n : ℤ),
      selCell (t, s, m, k, n) ((J, S, T), V) = sideWindow W s ∧
      realSideMean J.rep W s - realSideMean J.rep V t = (n : ℝ) * (2 * heightGap) := by
  have hWv := valid_of hS hW
  have hVv := valid_of hT hV
  obtain ⟨n, hn⟩ := side_mean_difference (hS.1 W hW).2.1 (hT.1 V hV).2.1
    (hgS.1 W hW) (hgT.1 V hV) s t
  obtain ⟨m, hm⟩ := P209.exists_rp (P209.side_open hWv s) (P209.sides hWv s).connA.nonempty
  obtain ⟨k, hk⟩ := (strictBetween_finite (t := t) (s := s) hS hVv hWv).exists_encard_eq_coe
  refine ⟨m, k, n, ?_, hn⟩
  have hsel : Selects (t, s, m, k, n) ((J, S, T), V) W := ⟨hW, hm, hsub, hk, hn⟩
  rcases selCell_cases (t, s, m, k, n) ((J, S, T), V) with h | ⟨W', h', he⟩
  · exfalso
    have hex : ∃ W, Selects (t, s, m, k, n) ((J, S, T), V) W := ⟨W, hsel⟩
    rw [selCell, dite_eq_left hex] at h
    have hv := valid_of hS hex.choose_spec.1
    obtain ⟨z, hz⟩ := sideWindow_nonempty hv s
    have hz' : z ∈ points (⊥ : Window) := h ▸ hz
    exact hz'
  · rw [he]
    exact sideWindow_congr (side_unique hS hVv h'.1 hW h'.2.1 hm h'.2.2.1 hsub
      (h'.2.2.2.1.trans hk.symm))

end CriticalFK.P1171
