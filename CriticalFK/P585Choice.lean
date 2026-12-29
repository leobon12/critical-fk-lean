import CriticalFK.P585Gain

/-! P585: total count minus cost for one exact choice of a retained code, p.210. -/
noncomputable section
open scoped BigOperators ENNReal Classical
namespace CriticalFK.P585
open CriticalFK.I01

variable {d : ℕ} {f : AddressFrame d} {w : TagTable d f.scales.J}

/-- Covered singletons of level `j`, as in the cost of the actual family. -/
def covAt (f : AddressFrame d) (w : TagTable d f.scales.J)
    (D : S21.EqualityData (d + w.links) w.links) (j : ℕ) : ℕ :=
  (S21.coveredSingletons D f.scales j (fun _ => S21.coveredAt f.scales f.aPlus f.bMinus
    f.stride f.omission f.phase (f.failed w) j)).card

/-- The cost of one exact choice. -/
def costOf (f : AddressFrame d) (w : TagTable d f.scales.J)
    (D : S21.EqualityData (d + w.links) w.links) (lambda : ℝ) : ℝ :=
  f.scales.g * ∑ j ∈ Finset.range (f.scales.J+1),
    ((D.v (f.scales.r j) j : ℝ) - D.c (f.scales.r j) j + lambda * D.v (f.scales.r j) j +
      (3/2:ℝ) * lambda * covAt f w D j)

/-- The two bounds (11.9) for all equality graphs whose bases lie in one short interval. -/
def Coverage (f : AddressFrame d) (w : TagTable d f.scales.J) (X₁ X₂ : ℝ) : Prop :=
  ∀ D : S21.EqualityData (d + w.links) w.links, D.Valid f.scales.J → D.bases.card ≤ d →
    (∀ e ∈ D.bases, ∀ e' ∈ D.bases, |(D.leaves.time e : ℝ) - D.leaves.time e'| ≤
      1 * f.scales.T * Real.exp (-f.scales.N)) →
    f.scales.g * (∑ j ∈ Finset.range (f.scales.J + 1),
      ((D.u (f.scales.r j) j : ℝ) - covAt f w D j)) ≤ X₁ ∧
    f.scales.g * (∑ j ∈ Finset.range (f.scales.J + 1), (covAt f w D j : ℝ)) ≤ X₂

/-- `V` of a code. -/
def vol (f : AddressFrame d) (w : TagTable d f.scales.J) (c : f.Code w) : ℝ :=
  Real.log f.scales.R * c.total w.depth

theorem base_time {c : f.Code w} (hc : f.Keep w c) (q : f.Assignment w c)
    (e : Fin (d + w.links)) (he : e ∈ (AddressFrame.graphOf q).bases) :
    (AddressFrame.graphOf q).leaves.time e ∈ f.candidates := by
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 he
  have h1 : (AddressFrame.graphOf q).leaves.time (Fin.castAdd w.links a) = f.baseTime w c a := by
    simp [AddressFrame.graphOf, S21.ExactAssignment.graph, S21.ExactAssignment.leaves,
      AddressFrame.codeLayout, TagTable.layout]
  rw [h1]; exact hc.2.2 a

theorem leaves_depth {c : f.Code w} (q : f.Assignment w c) :
    (AddressFrame.leavesOf q).depth = w.depth := rfl

theorem vol_eq (hT : 0 < f.scales.T) (hR : 2 ≤ f.scales.R) {c : f.Code w}
    (q : f.Assignment w c) (hE : S21.Encodes c (AddressFrame.leavesOf q) f.scales f.shift) :
    vol f w c = (AddressFrame.leavesOf q).V f.scales f.shift := by
  have h := P412.total_of_encodes f.scales hT hR hE
  rw [leaves_depth] at h
  unfold vol S21.Leaves.V S21.Scales.g
  rw [h]

/-- Nodes are at most boxes, and the difference is the grid excess. -/
theorem nodes_vol {n : ℕ} (F : S21.Leaves n) (s : S21.Scales) (U : ℝ) (hT : 0 < s.T)
    (hR : 2 ≤ s.R) :
    s.g * ∑ j ∈ Finset.range (s.J+1), ((F.nodes (s.r j) j).card : ℝ) ≤ F.V s U ∧
    F.V s U - s.g * ∑ j ∈ Finset.range (s.J+1), ((F.nodes (s.r j) j).card : ℝ) =
      S21.gridExcess F s U := by
  constructor
  · rw [S21.Leaves.V, S21.Leaves.total]
    push_cast
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => by
      exact_mod_cast P404.nodes_card_le F s hT hR U j) (P666.g_pos hR).le
  · rw [S21.gridExcess, S21.Leaves.V, S21.Leaves.total, Finset.sum_sub_distrib]
    push_cast; ring

theorem choice_gain (hT : 0 < f.scales.T) (hR : 2 ≤ f.scales.R)
    (hbN : 0 ≤ f.scales.b * f.scales.N) {lambda X₁ X₂ : ℝ} (hl : lambda ≤ 1/2)
    (hX : Coverage f w X₁ X₂)
    (hcand : ∀ t ∈ f.candidates, ∀ t' ∈ f.candidates,
      |(t : ℝ) - t'| ≤ 1 * f.scales.T * Real.exp (-f.scales.N))
    {δ : ℕ × ℕ × ℕ} {c : f.Code w} (hc : f.Keep w c) (q : f.Assignment w c)
    (hq : q ∈ f.admissible w δ c) :
    vol f w c - costOf f w (AddressFrame.graphOf q) lambda ≤
      -(1/2:ℝ) * max (vol f w c - 2 * d * f.scales.b * f.scales.N) 0 + X₁ + 1/4 * X₂ +
        3/2 * (1/2 - lambda) * vol f w c +
        3/2 * (f.gridBase * ((d + w.links : ℕ) : ℝ) +
          f.gridSlope / f.scales.R * vol f w c) + d * f.scales.g := by
  have hm := Finset.mem_filter.1 hq
  have hv : q.Valid c (f.codeLayout w c) f.scales f.shift := (Finset.mem_filter.1 hm.1).2
  have hfacts := P401.EnumerationFacts_of.1 _ _ _ _ _ _ _ _ q c (f.codeLayout w c) f.scales
    f.shift 2 f.L hv
  have hDv : (AddressFrame.graphOf q).Valid f.scales.J := hfacts.1
  have hDb : (AddressFrame.graphOf q).bases.card = d := hfacts.2.1
  obtain ⟨hx1, hx2⟩ := hX _ hDv hDb.le fun e he e' he' =>
    hcand _ (base_time hc q e he) _ (base_time hc q e' he')
  obtain ⟨hn1, hn2⟩ := nodes_vol (AddressFrame.graphOf q).leaves f.scales f.shift hT hR
  have hgrid : S21.gridExcess (AddressFrame.graphOf q).leaves f.scales f.shift ≤
      f.gridBase * ((d + w.links : ℕ) : ℝ) + f.gridSlope / f.scales.R *
        (AddressFrame.graphOf q).leaves.V f.scales f.shift := hm.2.2.1
  rw [vol_eq hT hR q hv.2.2.2.2.2.2.1]
  have h := levels (AddressFrame.graphOf q) f.scales (lambda := lambda) hDv hT hR hbN hl
    (covAt f w (AddressFrame.graphOf q))
    (fun j => Finset.card_le_card (Finset.filter_subset _ _)) hn1 (hn2.le.trans hgrid) hx1 hx2
  rwa [hDb] at h

end CriticalFK.P585
