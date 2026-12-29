import CriticalFK.P348Geo
import CriticalFK.S15DefsTrials

/-! P348: the selection of codes: aligned, successful, and not shadowed by an aligned code of the same label many generations before.
Its overlap, and that it depends only on the readings at the candidates. -/
noncomputable section
open Set IGBlueprint
open scoped Classical BigOperators
namespace CriticalFK.P348
open S15

/-- The candidates: all generations up to J, all indices of the box, radius at most ρ, centre near the disk of radius Rc. -/
def cand (g : ShellGeometry) (k0 J : ℕ) (R Rc ρ : ℝ) (G : Finset ℤ) : Finset GridCode :=
  (((Finset.range (J + 1)).biUnion fun j => (box R g.gridMesh (g.base ^ k0) j ×ˢ G).image fun p => cd k0 j p.1 p.2)).filter
    fun c => (gridShell g c).radius ≤ ρ ∧ ‖(gridShell g c).center‖ ≤ Rc + g.gridMesh * (gridShell g c).radius

theorem mem_cand {g : ShellGeometry} {k0 J : ℕ} {R Rc ρ : ℝ} {G : Finset ℤ} {c : GridCode} : c ∈ cand g k0 J R Rc ρ G ↔
    ∃ j ≤ J, ∃ n ∈ box R g.gridMesh (g.base ^ k0) j, ∃ i ∈ G, c = cd k0 j n i ∧ rr (g.base ^ k0) j ≤ ρ ∧
      ‖lat g.gridMesh (g.base ^ k0) j n‖ ≤ Rc + g.gridMesh * rr (g.base ^ k0) j := by
  unfold cand
  rw [Finset.mem_filter, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨j, hj, h⟩, hr⟩
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h
    rw [cd_shell] at hr
    exact ⟨j, by rw [Finset.mem_range] at hj; omega, p.1, (Finset.mem_product.1 hp).1, p.2, (Finset.mem_product.1 hp).2, rfl, hr⟩
  · rintro ⟨j, hj, n, hn, i, hi, rfl, hr⟩
    refine ⟨⟨j, Finset.mem_range.2 (by omega), Finset.mem_image.2 ⟨(n, i), Finset.mem_product.2 ⟨hn, hi⟩, rfl⟩⟩, ?_⟩
    rw [cd_shell]; exact hr

/-- The selection, from circle readings and successes. -/
def sel (g : ShellGeometry) (k0 L : ℕ) (H : ℝ) (F : Finset GridCode) (q : ℂ → ℝ → ℝ) (suc : GridCode → Prop) : Finset GridCode :=
  F.filter fun c => Aligned g q H (gridShell g c) ∧ suc c ∧ ∀ c' ∈ F, (gridShell g c').label = (gridShell g c).label →
    c'.1 + k0 * L < c.1 → Aligned g q H (gridShell g c') → ¬ (enlargedDisk g (gridShell g c') ∩ enlargedDisk g (gridShell g c)).Nonempty

/-- The conclusion, from circle readings and successes. -/
def Cover (g : ShellGeometry) (K : Set ℂ) (β a H : ℝ) (M N : ℕ) (G : Finset ℤ) (q : ℂ → ℝ → ℝ) (suc : GridCode → Prop) (S : Finset GridCode) : Prop :=
  (∀ c ∈ S, (gridShell g c).label ∈ G ∧ 0 < (gridShell g c).radius ∧ (gridShell g c).radius ≤ Real.exp (-a * N) ∧
    Aligned g q H (gridShell g c) ∧ suc c) ∧
  (∀ x ∈ K, β * N ≤ ((S.filter (fun c => inAncestry g x (gridShell g c) ∧ x ∈ shellHole g (gridShell g c))).card : ℝ)) ∧
  OverlapAtMost g M (S.image (gridShell g))

theorem cover_iff {U : IGBlueprint.Window} {V : Type*} (t : ShellTests U V) (g : ShellGeometry) (K : Set ℂ) (β a H : ℝ) (M N : ℕ) (G : Finset ℤ)
    (ω : ShellSample) (S : Finset GridCode) : successfulCover t g K β a H M N G ω S ↔
      Cover g K β a H M N G (fun z r => quantumCircle (gaugeField ω.1) z r) (t.success g ω) S := Iff.rfl

/-- The alignment depends on one reading. -/
theorem aligned_congr {g : ShellGeometry} {q q' : ℂ → ℝ → ℝ} {H : ℝ} {s : Shell}
    (h : q s.center (g.outerCircle * s.radius) = q' s.center (g.outerCircle * s.radius)) : Aligned g q H s ↔ Aligned g q' H s := by
  unfold Aligned; rw [h]

theorem sel_congr {g : ShellGeometry} {k0 L : ℕ} {H : ℝ} {F : Finset GridCode} {q q' : ℂ → ℝ → ℝ} {suc suc' : GridCode → Prop}
    (hq : ∀ c ∈ F, q (gridShell g c).center (g.outerCircle * (gridShell g c).radius) = q' (gridShell g c).center (g.outerCircle * (gridShell g c).radius))
    (hs : ∀ c ∈ F, suc c ↔ suc' c) : sel g k0 L H F q suc = sel g k0 L H F q' suc' := by
  unfold sel
  refine Finset.filter_congr fun c hc => ?_
  rw [aligned_congr (hq c hc), hs c hc]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall₂_congr fun c' hc' => ?_))
  rw [aligned_congr (hq c' hc')]

theorem cover_congr {g : ShellGeometry} {K : Set ℂ} {β a H : ℝ} {M N : ℕ} {G : Finset ℤ} {F S : Finset GridCode} (hS : S ⊆ F)
    {q q' : ℂ → ℝ → ℝ} {suc suc' : GridCode → Prop}
    (hq : ∀ c ∈ F, q (gridShell g c).center (g.outerCircle * (gridShell g c).radius) = q' (gridShell g c).center (g.outerCircle * (gridShell g c).radius))
    (hs : ∀ c ∈ F, suc c ↔ suc' c) : Cover g K β a H M N G q suc S ↔ Cover g K β a H M N G q' suc' S := by
  unfold Cover
  refine and_congr (forall₂_congr fun c hc => ?_) Iff.rfl
  rw [aligned_congr (hq c (hS hc)), hs c (hS hc)]

/-- The multiplicity. -/
def mult (E μ : ℝ) (L : ℕ) : ℕ := (L + 1) * (⌊2 * (E / μ)⌋₊ + 1) ^ 2

/-- **Bounded overlap of the selection.** -/
theorem sel_overlap {g : ShellGeometry} (hμ : 0 < g.gridMesh) {k0 : ℕ} (hk0 : 0 < k0) (hM : 2 ≤ g.base ^ k0) {L J : ℕ} {H R Rc ρ : ℝ} {G : Finset ℤ}
    {q : ℂ → ℝ → ℝ} {suc : GridCode → Prop} :
    OverlapAtMost g (mult g.enlargement g.gridMesh L) ((sel g k0 L H (cand g k0 J R Rc ρ G) q suc).image (gridShell g)) := by
  intro i x
  set S := sel g k0 L H (cand g k0 J R Rc ρ G) q suc with hS
  set S' := S.filter fun c => (gridShell g c).label = i ∧ x ∈ enlargedDisk g (gridShell g c) with hS'
  have h1 : (S.image (gridShell g)).filter (fun s : Shell => s.label = i ∧ x ∈ enlargedDisk g s) = S'.image (gridShell g) := by
    rw [hS', Finset.filter_image]
  rw [h1]
  refine Finset.card_image_le.trans ?_
  rcases S'.eq_empty_or_nonempty with h0 | h0
  · rw [h0]; simp
  obtain ⟨c0, hc0, hmin⟩ := Finset.exists_min_image S' (fun c => c.1) h0
  have hcand : ∀ c ∈ S', ∃ j, ∃ n, c = cd k0 j n i ∧ x ∈ enlargedDisk g (gridShell g c) ∧ c ∈ S := fun c hc => by
    obtain ⟨hcS, hl, hx⟩ := Finset.mem_filter.1 hc
    obtain ⟨j, -, n, -, i', -, rfl, -⟩ := mem_cand.1 (Finset.mem_filter.1 hcS).1
    have : i' = i := by rw [cd_shell] at hl; exact hl
    subst this
    exact ⟨j, n, rfl, hx, hcS⟩
  obtain ⟨j0, n0, rfl, hx0, hc0S⟩ := hcand c0 hc0
  have hsub : S' ⊆ (Finset.Icc j0 (j0 + L)).biUnion fun j => (near g.enlargement g.gridMesh (g.base ^ k0) x j).image fun n => cd k0 j n i := by
    intro c hc
    obtain ⟨j, n, rfl, hx, hcS⟩ := hcand c hc
    have h2 : k0 * j0 ≤ k0 * j := hmin _ hc
    have h3 : j0 ≤ j := Nat.le_of_mul_le_mul_left h2 hk0
    have h4 : j ≤ j0 + L := by
      by_contra h
      have h5 := (Finset.mem_filter.1 hcS).2.2.2 _ (Finset.mem_filter.1 hc0S).1 (by rw [cd_shell, cd_shell])
        (by change k0 * j0 + k0 * L < k0 * j; rw [← mul_add]; exact Nat.mul_lt_mul_of_pos_left (by omega) hk0)
        (Finset.mem_filter.1 hc0S).2.1
      exact h5 ⟨x, hx0, hx⟩
    refine Finset.mem_biUnion.2 ⟨j, Finset.mem_Icc.2 ⟨h3, h4⟩, Finset.mem_image.2 ⟨n, mem_near hμ hM ?_, rfl⟩⟩
    rw [cd_shell] at hx
    have h6 : dist x (lat g.gridMesh (g.base ^ k0) j n) < g.enlargement * rr (g.base ^ k0) j := hx
    rw [dist_comm, dist_eq_norm] at h6
    exact h6.le
  refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans ?_)
  refine (Finset.sum_le_card_nsmul _ _ ((⌊2 * (g.enlargement / g.gridMesh)⌋₊ + 1) ^ 2) fun j _ => Finset.card_image_le.trans (card_near x j)).trans ?_
  rw [Nat.card_Icc, smul_eq_mul, mult, show j0 + L + 1 - j0 = L + 1 by omega]

theorem sel_basic {g : ShellGeometry} {k0 L J : ℕ} {H R Rc ρ : ℝ} {G : Finset ℤ}
    {q : ℂ → ℝ → ℝ} {suc : GridCode → Prop} : ∀ c ∈ sel g k0 L H (cand g k0 J R Rc ρ G) q suc, (gridShell g c).label ∈ G ∧
      0 < (gridShell g c).radius ∧ (gridShell g c).radius ≤ ρ ∧ Aligned g q H (gridShell g c) ∧ suc c := by
  intro c hc
  obtain ⟨h1, h2, h3, -⟩ := Finset.mem_filter.1 hc
  refine ⟨?_, h2.1, (Finset.mem_filter.1 h1).2.1, h2, h3⟩
  obtain ⟨j, -, n, -, i, hi, rfl, -⟩ := mem_cand.1 h1
  rw [cd_shell]; exact hi

end CriticalFK.P348
