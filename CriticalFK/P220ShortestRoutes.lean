import CriticalFK.P220DepthBounds

/-! Finite distances are attained by actual finite routes. The infima in the
statement are not silently replaced by unattained geometric distances. -/
noncomputable section
open Set IGBlueprint
open scoped Classical
namespace CriticalFK.P220
open S11

theorem localWallDistance_attained (S : S10.WallSystem) (U : Set Sph)
    (x y : WallPoint) (h : localWallDistance S U x y < ⊤) :
    ∃ r, IsLocalRoute S U x y r ∧ (routeCost r : ℕ∞) =
      localWallDistance S U x y := by
  have : Nonempty {r // IsLocalRoute S U x y r} :=
    nonempty_subtype.mpr ((localWallDistance_lt_top_iff S U x y).mp h)
  obtain ⟨r, hr⟩ := ENat.exists_eq_iInf
    (fun r : {r // IsLocalRoute S U x y r} => (routeCost r.val : ℕ∞))
  exact ⟨r.val, r.property, hr⟩

theorem graphDepth_lt_top_iff {d : DepthReader} (hd : IsGraphDepth d)
    (S : S10.WallSystem) (root j : ℕ) : d S root j < ⊤ ↔
      ∃ x y r, IsLocalRoute S univ (root, x) (j, y) r := by
  rw [hd]
  simp only [iInf_lt_iff, localWallDistance_lt_top_iff]
  constructor
  · rintro ⟨x, y, r, hr⟩
    exact ⟨x.val, y.val, r, hr⟩
  · rintro ⟨x, y, r, hr⟩
    have hxy := route_endpoints hr
    exact ⟨⟨x, hxy.1.2⟩, ⟨y, hxy.2.2⟩, r, hr⟩

theorem graphDepth_attained {d : DepthReader} (hd : IsGraphDepth d)
    (S : S10.WallSystem) (root j : ℕ) (h : d S root j < ⊤) :
    ∃ x y r, IsLocalRoute S univ (root, x) (j, y) r ∧
      (routeCost r : ℕ∞) = d S root j := by
  have he := (hd S root j).symm.trans (ENat.natCast_toNat h.ne).symm
  obtain ⟨x, hx⟩ := (ENat.iInf_eq_natCast_iff.mp he).1
  obtain ⟨y, hy⟩ := (ENat.iInf_eq_natCast_iff.mp hx).1
  have hy' : localWallDistance S univ (root, x.val) (j, y.val) = d S root j :=
    hy.trans (ENat.natCast_toNat h.ne)
  obtain ⟨r, hr, hc⟩ := localWallDistance_attained S univ _ _ (hy' ▸ h)
  exact ⟨x.val, y.val, r, hr, hc.trans hy'⟩

theorem shieldDistance_attained (S : S10.WallSystem) (H : Shield)
    (i : Fin (H.size + 1)) (w : WallPoint) (h : shieldDistance S H i w < ⊤) :
    ∃ z ∈ (H.arcs i).arc.trace, ∃ r,
      IsLocalRoute S H.comparison ((H.arcs i).vertex, z) w r ∧
      (routeCost r : ℕ∞) = shieldDistance S H i w := by
  have he : (⨅ z : {z // z ∈ (H.arcs i).arc.trace},
      localWallDistance S H.comparison ((H.arcs i).vertex, z.val) w) =
        ((shieldDistance S H i w).toNat : ℕ∞) :=
    (ENat.natCast_toNat h.ne).symm
  obtain ⟨z, hz⟩ := (ENat.iInf_eq_natCast_iff.mp he).1
  have hz' := hz.trans (ENat.natCast_toNat h.ne)
  obtain ⟨r, hr, hc⟩ := localWallDistance_attained S H.comparison _ _ (hz' ▸ h)
  exact ⟨z.val, z.property, r, hr, hc.trans hz'⟩

/-- The finite term in (6.4) can be witnessed by both a full entry route and
an actual local suffix, with their costs adding to the displayed minimum. -/
theorem shieldMinimum_attained {d : DepthReader} (hd : IsGraphDepth d)
    (S : S10.WallSystem) (root : ℕ) (H : Shield) (w : WallPoint)
    (h : shieldMinimum S (d S root) H w < ⊤) :
    ∃ i x y z r t, z ∈ (H.arcs i).arc.trace ∧
      IsLocalRoute S univ (root, x) ((H.arcs i).vertex, y) r ∧
      IsLocalRoute S H.comparison ((H.arcs i).vertex, z) w t ∧
      (routeCost r : ℕ∞) + routeCost t = shieldMinimum S (d S root) H w := by
  obtain ⟨i, hi⟩ := ENat.exists_eq_iInf
    (fun i => d S root (H.arcs i).vertex + shieldDistance S H i w)
  have hsum : d S root (H.arcs i).vertex + shieldDistance S H i w < ⊤ := hi ▸ h
  have hd' : d S root (H.arcs i).vertex < ⊤ :=
    (le_add_right le_rfl).trans_lt hsum
  have hl : shieldDistance S H i w < ⊤ := (le_add_left le_rfl).trans_lt hsum
  obtain ⟨x, y, r, hr, hc⟩ := graphDepth_attained hd S root _ hd'
  obtain ⟨z, hz, t, ht, he⟩ := shieldDistance_attained S H i w hl
  exact ⟨i, x, y, z, r, t, hz, hr, ht, by rw [hc, he]; exact hi⟩

end CriticalFK.P220
