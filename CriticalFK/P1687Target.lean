import CriticalFK.P1687Sides
import CriticalFK.P1337Mark

/-! P1687: the target of a listed caller is not in the window. -/
noncomputable section
open Set MeasureTheory Filter Topology
open scoped Classical ENNReal NNReal
namespace CriticalFK.P1687
open I01 S08 S03 P799 P961 P965 P1645 P872 P865 P1514 P1647
open P873 (IsCentral nameDarts)
open P1343 (Has Sits RingLabel)

variable {Ω : Type} [MeasurableSpace Ω] {p : PrimaryData Ω} {ω : Ω} {m : MosaicMarks} {n q a : S12.Address} {h i M : ℕ} {s : F14.Side}
  {T : ℕ → List (ℕ × ℕ)} {r : MosaicRequest}

/-- The side `s` from the height `lo` on, numbered from there. -/
def tail (x : PalmSample) (n : S12.Address) (l : ℕ) (s : F14.Side) (lo : ℕ) : List (ℕ × ℕ) :=
  ((mosaicState x n l).map fun z => ((z.frame.sideList s).drop lo).zipIdx).getD []

theorem mem_tail {x : PalmSample} {l : ℕ} {s : F14.Side} {lo : ℕ} {z} (hz : mosaicState x n l = some z) {v d : ℕ} :
    (v, d) ∈ tail x n l s lo ↔ (z.frame.sideList s)[lo + d]? = some v := by
  unfold tail
  rw [hz, Option.map_some, Option.getD_some, List.mem_zipIdx_iff_getElem?, List.getElem?_drop]

theorem tail_rel {x : PalmSample} {l : ℕ} {s : F14.Side} {lo : ℕ} {z} (hz : mosaicState x n l = some z) (vz : z.Valid) (s' : F14.Side) (k d : ℤ) :
    Rel (z.frame.sideList s') (tail x n l s lo) k d ↔ s' = s ∧ (lo : ℤ) ≤ k ∧ k < sideLen x n l s ∧ d = (0 - lo) + 1 * k := by
  rw [sideLen_eq hz]
  constructor
  · rintro ⟨q, v, b, rfl, rfl, h1, h2⟩
    have h3 := (mem_tail hz).1 h2
    obtain ⟨rfl, rfl⟩ := side_unique vz.2.1 h1 h3
    have := (List.getElem?_eq_some_iff.1 h1).1
    exact ⟨rfl, by omega, by omega, by omega⟩
  · rintro ⟨rfl, h1, h2, rfl⟩
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le ((Int.natCast_nonneg _).trans h1)
    have h3 : q < (z.frame.sideList s').length := by exact_mod_cast h2
    have h1 : lo ≤ q := by exact_mod_cast h1
    refine ⟨q, _, q - lo, rfl, by omega, List.getElem?_eq_getElem h3, (mem_tail hz).2 ?_⟩
    rw [Nat.add_sub_cancel' h1]; exact List.getElem?_eq_getElem h3

theorem tail_anch (Z : Setting p ω h m) {t : MosaicTime} (hc : IsCut h q t) (hl : Live p ω h m q t) (s : F14.Side) {lo : ℕ → ℕ}
    (h1 : KK p ω h m q fun j => (lo j : ℤ)) : Anch p ω h m (fun j => tail (p.finite j ω) q (stp p ω h m q t j) s (lo j)) q t := by
  have C := cls Z q
  have no : ∀ᶠ j in atTop, ∃ z, mosaicState (p.finite j ω) q (stp p ω h m q t j) = some z ∧ z.Valid ∧
      ∀ d, ¬ P1647.Has (tail (p.finite j ω) q (stp p ω h m q t j) s (lo j)) z.frame.active d ∧ ¬ P1647.Has (tail (p.finite j ω) q (stp p ω h m q t j) s (lo j)) z.frame.target d := by
    filter_upwards [hl] with j ⟨c, z, k1, k2, k3⟩
    have vz := valid_state k1 k2 k3
    refine ⟨z, k3, vz, fun d => ⟨?_, ?_⟩⟩
    · rintro ⟨b, -, k4⟩; exact active_side vz.2.1 ((mem_tail k3).1 k4) rfl
    · rintro ⟨b, -, k4⟩; exact target_side vz.2.1 ((mem_tail k3).1 k4) rfl
  refine ⟨hc, hl, ?_, fun s' => ⟨1, .inl rfl, ?_⟩, fun σ y _ _ => .none ?_, fun σ y _ _ => .none ?_⟩
  · filter_upwards [no] with j ⟨z, k3, vz, _⟩
    refine ⟨z, k3, oldBoundary_of_subset vz.1 fun v hv => ?_⟩
    obtain ⟨⟨v, d⟩, h1, rfl⟩ := List.mem_map.1 hv
    exact (mem_boundary vz).2 (.inr (.inr ⟨s, _, (mem_tail k3).1 h1⟩))
  · by_cases h0 : s' = s
    · refine .one h1 (seen_len hc s) (C.sub (C.const 0) h1) ?_
      filter_upwards [no] with j ⟨z, k3, vz, _⟩ k d
      rw [AtS.iff k3, tail_rel k3 vz]
      simp only [h0, true_and]
    · refine .none ?_
      filter_upwards [no] with j ⟨z, k3, vz, _⟩ k d
      rw [AtS.iff k3, tail_rel k3 vz]
      exact fun h => h0 h.1
  · filter_upwards [no] with j ⟨z, k1, _, k2⟩ d b k3
    rw [AtS.iff k1] at k3; exact (k2 d).1 k3.1
  · filter_upwards [no] with j ⟨z, k1, _, k2⟩ d b k3
    rw [AtS.iff k1] at k3; exact (k2 d).2 k3.1

/-- A listed caller has a request which is no fresh birth. -/
theorem plain_req (E : Env p ω h m) {k : ℕ} {r : MosaicRequest} (hk : (mosaicRequests h)[k]? = some r) (hc : ¬ IsCentral r) :
    ∃ (k' : ℕ) (r' : MosaicRequest), (mosaicRequests h)[k']? = some r' ∧ r'.address = r.address ∧ ¬ IsCentral r' ∧ ∀ a, r' ≠ .fresh a := by
  by_cases hf : ∃ a, r = .fresh a
  · obtain ⟨a, rfl⟩ := hf
    obtain ⟨j, hv⟩ := (E.set.legal.at hk).exists
    obtain ⟨-, -, -, c, hc, -, -, -, r', hr, ha, h1, h2, h3⟩ := hv
    obtain ⟨k', hk'⟩ := List.mem_iff_getElem?.1 hr
    exact ⟨k', r', hk', ha, by rintro ⟨s, u, h⟩; exact h3 s u h, fun b h => h1 (by rw [h] at ha ⊢; rw [← ha]; rfl)⟩
  · push Not at hf
    exact ⟨k, r, hk, rfl, hc, hf⟩

/-- The target is a slot of the caller. -/
theorem target_has {x : PalmSample} {c t} (hc : mosaicCaller x n = some c) (ht : c.target x.2.1 = some t) :
    t ∈ c.disk.boundary ∧ Has (nameDarts x n) t := by
  have h1 := (P964.clear_mosaic n hc).el t |>.1 (P656.target_spec ht).1 |>.2
  exact ⟨h1, mem_name hc (P874.requestState_zero hc) h1⟩

namespace Jmp
variable (A : Jmp p ω h m n i r s)
include A

/-- **A target of a caller below the window is not in it.** -/
theorem target_below {k : ℕ} {r₁ : MosaicRequest} (hk : (mosaicRequests h)[k]? = some r₁) (hc : ¬ IsCentral r₁) (hf : ∀ a, r₁ ≠ .fresh a) {s' : ℕ}
    (hu : Under (P873.child n s') r₁.address) (M : ℕ) :
    ∀ᶠ j in atTop, ∀ c t, mosaicCaller (p.finite j ω) r₁.address = some c → c.target (p.finite j ω).2.1 = some t → t ∉ Win p ω h m n i s M j := by
  have E := A.spot.env
  have oa : Occurs (mosaicRequests h) r₁.address := occurs_of hk hc
  have ho : Occurs (mosaicRequests h) (P873.child n s') := oa.up hu
  obtain ⟨u, l1, l2⟩ := P1648.cut_lab (typ_of E.set) A.cut
  -- the last step to the caller
  obtain ⟨a₀, s₀, hu₀, ha⟩ : ∃ a₀ s₀, Under n a₀ ∧ r₁.address = P873.child a₀ s₀ := by
    rcases Relation.ReflTransGen.cases_tail hu with h1 | ⟨v, h1, s, h2⟩
    · exact ⟨n, s', .refl, h1⟩
    · exact ⟨v, s, .head ⟨s', rfl⟩ h1, h2⟩
  have low : (∀ᶠ j in atTop, stp p ω h m n (.beforeJump i) j < birthStep (p.finite j ω) n s') ∨
      (∀ᶠ j in atTop, stp p ω h m n (.beforeJump i) j = birthStep (p.finite j ω) n s') →
      ∀ᶠ j in atTop, ∀ c t, mosaicCaller (p.finite j ω) r₁.address = some c → c.target (p.finite j ω).2.1 = some t → t ∉ Win p ω h m n i s M j := by
    intro hle
    obtain ⟨i₁, r₂, hi₁, ha₁, hj₁, -, hb₁, born, kind⟩ := birth_ev E (n := a₀) (s := s₀) hk hc hf (ha ▸ .refl)
    rcases kind with kind | kind
    · -- the caller is the inside of a ring: its slots are new
      filter_upwards [born, kind, A.win_mem M, E.adm, hle.elim (·.mono fun _ h => h.le) (·.mono fun _ h => h.le), E.set.legal.at hi₁, hb₁] with
        j ⟨z, e, h1, c₀, h2, h3⟩ h4 ⟨c', z', _, _, h5, _, h6⟩ hA hle hv hb₁ c t hct ht hw
      obtain ⟨s2, runs, hs⟩ := h4 z e h1
      have ht0 := (target_has hct ht).1
      rw [ha, h3] at hct
      have hd : c.disk = e.child := by cases hct; exact P505.detachedCaller_disk _ _ _
      have ht' : t ∈ e.child.boundary := hd ▸ ht0
      obtain ⟨z1, hz1, hpe, -, hsp, -⟩ := step_data h2 h1.2
      cases h1.1.symm.trans hz1
      obtain ⟨d, hd, hdt⟩ := slot_of ht'
      have hS : Sits z e t := ⟨⟨d, hsp.child hd, hdt⟩, P961.face_child_new hpe (oldBoundary_of_subset hpe.1.1 fun t ht => ht) hs t ht', fun _ _ _ => ht',
        fun d' hd' h' => by
          obtain rfl := P656.sideNumber_injective (h'.trans hdt.symm)
          exact (Set.disjoint_left.1 hsp.disj hd hd').elim⟩
      have hl := hu₀.length
      refine P1686.off_state (unique_of hA) (oa.up (ha ▸ .single ⟨s₀, rfl⟩)) (.inl A.occ) h2 ⟨z, e, h1.1, h1.2, hS⟩ h5 ?_ (h6 t hw).1
      rcases hl.1.lt_or_eq with h7 | h7
      · exact .inl h7
      · refine .inr ⟨h7, fun h8 => ?_⟩
        subst h8
        have h9 : birthStep (p.finite j ω) n s₀ = requestStep (p.finite j ω) (p.scale j) (mosaicRequests h) m n (.beforeJump i₁) := hb₁.symm
        rw [← h9]
        have h10 : P873.child n s' = P873.child n s₀ := by
          have h11 := hu.length
          rw [ha, P873.child_length, P873.child_length] at h11
          have h12 := h11.2
          rw [List.take_of_length_le (by rw [P873.child_length])] at h12
          exact h12.symm
        have h13 : s' = s₀ := P865.child_inj h10
        rw [← h13]; exact hle
    · -- all steps of the line carry the window
      have H : P1680.Parent p ω h m a₀ r₁.address := ⟨i₁, r₂, hi₁, ha₁, hj₁, by
        filter_upwards [born, kind] with j ⟨z, e, h1⟩ h4
        obtain ⟨s2, k, h5⟩ := h4 z e h1.1
        exact ⟨z, e, s2, k, ha ▸ h1, h5⟩⟩
      set lo : ℕ → ℕ := fun j => (len' p ω h m n i s j - M).toNat with hlo
      have klo : KK p ω h m n fun j => (lo j : ℤ) := by
        refine ((cls E.set n).max ((cls E.set n).addc (seen_len (p := p) (ω := ω) (m := m) (.after A.get A.adr A.jump) s) (-M)) ((cls E.set n).const 0)).congr
          (.of_forall fun j => ?_)
        simp only [hlo, Int.toNat_eq_max, len']
        rfl
      have R := above_rimK (e := fun _ => False) A.spot (tail_anch E.set A.cut A.live s klo) hk hc hf hu .refl hle
      obtain ⟨τ, hτ, L, k1, k2⟩ := R.rim
      have C := cls E.set r₁.address
      have Ho : Here p ω r₁.address := H.here.2
      have far : ∀ᶠ j in atTop, ∀ b ∈ L, (2 * M + 1 : ℤ) ≤ |targetAt (p.finite j ω) r₁.address - (-τ) * b.2.2 j| := by
        refine (L.finite_toSet.eventually_all).2 fun b hb => ?_
        have hy : Old p ω h m r₁.address (fun _ => False) fun j => (-τ) * b.2.2 j :=
          (clsOld E.set _ _).sgn (k1 b hb).2.2 (by rcases hτ with rfl | rfl <;> simp)
        rcases C.sharp (C.sub (seen_target E.set Ho) hy.kk) with k | k | k
        · exact (targ A.spot H hy k).elim
        · exact (k.eventually_ge_atTop (2 * M + 1 : ℤ)).mono fun j hj => hj.trans (le_abs_self _)
        · exact (k.eventually_le_atBot (-(2 * M + 1 : ℤ))).mono fun j hj => by rw [le_abs]; right; omega
      filter_upwards [far, k2, A.win_mem M] with j k3 k4 ⟨c', z', _, _, h5, _, _⟩ c t hct ht hw
      obtain ⟨z1, h6, k, h7, h8, h9⟩ := hw
      cases h5.symm.trans h6
      have hb := (target_has hct ht).1
      have hT : targetAt (p.finite j ω) r₁.address = (c.disk.boundary.idxOf t : ℤ) := by simp [targetAt, hct, ht]
      have h10 : lo j ≤ k := by simp only [hlo]; omega
      have hr : ∃ c₁, mosaicCaller (p.finite j ω) r₁.address = some c₁ ∧ Rel c₁.disk.boundary
          (tail (p.finite j ω) n (stp p ω h m n (.beforeJump i) j) s (lo j)) (c.disk.boundary.idxOf t : ℤ) ((k - lo j : ℕ) : ℤ) :=
        ⟨c, hct, _, t, _, rfl, rfl, List.getElem?_idxOf hb, (mem_tail h5).2 (by rw [Nat.add_sub_cancel' h10]; exact h9)⟩
      obtain ⟨b, hbL, -, -, h11⟩ := (k4 (c.disk.boundary.idxOf t : ℤ) ((k - lo j : ℕ) : ℤ)).1 hr
      have h12 := k3 b hbL
      rw [hT] at h12
      have h13 : ((k - lo j : ℕ) : ℤ) ≤ 2 * M := by simp only [hlo] at h10 ⊢; omega
      have h14 : (0 : ℤ) ≤ ((k - lo j : ℕ) : ℤ) := Int.natCast_nonneg _
      rcases hτ with rfl | rfl
      · rw [show (c.disk.boundary.idxOf t : ℤ) - -1 * b.2.2 j = ((k - lo j : ℕ) : ℤ) by rw [h11]; ring, abs_of_nonneg h14] at h12; omega
      · rw [show (c.disk.boundary.idxOf t : ℤ) - - -1 * b.2.2 j = -((k - lo j : ℕ) : ℤ) by rw [h11]; ring, abs_neg, abs_of_nonneg h14] at h12; omega
  rcases order (typ_of E.set) A.named l1 (w := .birth s') ho with c | c | c
  · exact low (.inl (by filter_upwards [c, l2] with j a b; exact lt_of_eq_of_lt b.symm a))
  · exact low (.inr (by filter_upwards [c, l2] with j a b; exact b.symm.trans a))
  · filter_upwards [c, l2, A.win_mem M] with j c1 c2 ⟨c', z', h4, _, h5, _, h6⟩ c t hct ht hw
    obtain ⟨e, c'', h7, _, h8, h9⟩ := below_birth hu hct
    obtain ⟨d', hd', hdv'⟩ := slot_of (h6 t hw).1
    exact Has.clash ((target_has hct ht).2.mono (h8.trans h9)) (T := St (p.finite j ω) n _) ⟨d', ⟨z', h5, hd'⟩, hdv'⟩ (at_st h7 (lt_of_lt_of_eq c1 c2))

/-- **Targets are not in the window.** -/
theorem target_off {k : ℕ} {r₁ : MosaicRequest} (hk : (mosaicRequests h)[k]? = some r₁) (hc : ¬ IsCentral r₁) (M : ℕ) :
    ∀ᶠ j in atTop, ∀ c t, mosaicCaller (p.finite j ω) r₁.address = some c → c.target (p.finite j ω).2.1 = some t → t ∉ Win p ω h m n i s M j := by
  have E := A.spot.env
  obtain ⟨k', r', hk', ha, hc', hf⟩ := plain_req E hk hc
  rw [← ha]
  rcases A.place (named_of_occurs (occurs_of hk' hc')) with he | ⟨s', hu⟩ | ⟨s', hu⟩ | hd
  · rw [he]
    filter_upwards [A.win_mem M] with j ⟨c', z', h1, h2, h3, h4, h5⟩ c t hct ht hw
    cases h1.symm.trans hct
    obtain ⟨h6, -⟩ := P1337.first_frame hct ht
    have h7 : z'.frame.target = t := (target_later hct h6 h3).trans (by
      have h8 := (target_has hct ht).1
      have h9 := List.idxOf_lt_length_iff.2 h8
      simp only [frameAt, Nat.mod_eq_of_lt h9]
      rw [List.getElem?_rotate (by omega), Nat.zero_add, Nat.mod_eq_of_lt h9, List.getElem?_idxOf h8]; rfl)
    obtain ⟨u, hu⟩ := List.mem_iff_getElem?.1 (h5 t hw).2
    exact target_side h4.2.1 hu h7.symm
  · filter_upwards [A.win_has M, A.here] with j h1 ⟨c', h2⟩ c t hct ht hw
    obtain ⟨d, hd, hdv⟩ := h1 t hw
    obtain ⟨e, c'', h3, h4, h5, -⟩ := below_birth hu h2
    exact P1337.target_out hct ht h4 (h5 hd) hdv
  · exact A.target_below hk' hc' hf hu M
  · filter_upwards [hd, A.win_has M] with j h1 h2 c t hct ht hw
    exact (h2 t hw).clash (target_has hct ht).2 h1

end Jmp
end CriticalFK.P1687
