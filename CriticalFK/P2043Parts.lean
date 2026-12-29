import CriticalFK.P2043Child
import CriticalFK.H24Split

/-! P2043, part 7: **`Children` from the neighbouring statements** (`children`). The piece is connected, so it lies in one of finitely many parts of W, each inside a connected window; there `same_child`
applies. The windows P, O of the statement are used for the piece itself only (`Jumps`). No probability. -/
noncomputable section
open Set MeasureTheory Filter Topology IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P2043
open CriticalFK.I01
open P1552 P1553
open P598 (core kid)

/-- The cell of an address is connected and not empty. -/
theorem core_joined {w : Full} {V : Visits} (h : Good w V) (hF : Finish w V) (a : S12.Address) :
    IsPreconnected (core .marks w.1.1 a) ∧ (core .marks w.1.1 a).Nonempty := by
  rw [core_remnant h hF]
  exact ⟨hF.joined _ ⟨a,rfl⟩ _ _ (hF.starts a),⟨_,hF.around _ ⟨a,rfl⟩ _ _ _ le_rfl (hF.starts a)⟩⟩

/-- A connected closed set in W lies in one part. -/
theorem one_part {N : ℕ} {W : Window} {P O : Fin N → Window} (hW : (W : Set ℂ) = ⋃ i, (P i : Set ℂ)) (hP : ∀ i, P598.Inside (P i) (O i))
    (hO : ∀ i j, i ≠ j → Disjoint (closure (O i : Set ℂ)) (closure (O j : Set ℂ))) {A : Set Sph} (hc : IsPreconnected A) (hne : A.Nonempty)
    (hA : A ⊆ onSphere W) : ∃ i, A ⊆ onSphere (P i) := by
  have hE := image_preimage_eq_of_subset (f := pt) (hA.trans (image_subset_range _ _))
  have hpc : IsPreconnected (pt ⁻¹' A) := OnePoint.isOpenEmbedding_coe.isInducing.isPreconnected_image.1 (hE.symm ▸ hc)
  obtain ⟨i,hi⟩ := H24.one_part hW hP hO hpc (by rw [← hE] at hne; exact hne.of_image) fun z hz => by
    obtain ⟨y,hy,hyz⟩ := hA hz
    rwa [← OnePoint.coe_injective hyz]
  exact ⟨i,by rw [← hE]; exact image_mono hi⟩

/-- **Children**, from the comparison in every part of W. -/
theorem children {N : ℕ} {W P O : Window} {P' O' : Fin N → Window} (hW : (W : Set ℂ) = ⋃ i, (P' i : Set ℂ)) (hP : ∀ i, P598.Inside (P' i) (O' i))
    (hO : ∀ i j, i ≠ j → Disjoint (closure (O' i : Set ℂ)) (closure (O' j : Set ℂ))) {w w' : Full} {V V' : Visits}
    (h : Good w V) (h' : Good w' V') (hF : Finish w V) (hF' : Finish w' V') (hs : Solo w V) (hs' : Solo w' V') (hU : Unique w')
    (hN : ∀ i, Near W (P' i) (O' i) w V w' V' ∧ Sized (P' i) (O' i) w V w' V') (hJ : Jumps W P O w V w' V') : Children W P O w V w' V' := by
  intro n j u r m k γ ρ M b b' hb hb' σ i i' hc hc' hin
  have hu : 0 < u := hc.1.1.1
  have hγ : 0 < γ := hc'.1.1.1
  obtain ⟨-,-,h3,h4⟩ := hJ _ _ _ _ _ _ _ _ M hu hγ σ
  rw [inter_eq_left.2 hin, inter_eq_left.2 (h3.1 hin)] at h4
  obtain ⟨rfl,-,R,c3,-,-,c6⟩ := id hb
  obtain ⟨rfl,-,R',d3,-,-,d6⟩ := id hb'
  have k1 := h.births.core _ _ _ _ hc
  rw [(((c6 u c3.le).2 σ).2 hu).2] at k1
  have k2 := h'.births.core _ _ _ _ hc'
  rw [(((d6 γ d3.le).2 σ).2 hγ).2] at k2
  obtain ⟨j1,j2⟩ := core_joined h hF (kid b i)
  obtain ⟨l,hl⟩ := one_part hW hP hO j1 j2 (by rw [k1]; exact hin)
  have hPO : onSphere (P' l) ⊆ onSphere (O' l) := image_mono (subset_closure.trans (hP l).2)
  have hPW : onSphere (P' l) ⊆ onSphere W := image_mono (by
    change (P' l : Set ℂ) ⊆ (W : Set ℂ)
    rw [hW]; exact subset_iUnion (fun i => (P' i : Set ℂ)) l)
  have B : Both W (P' l) (O' l) w V w' V' := ⟨h,h',hF,hF',(hN l).1,hPO,hPW,hs,hs',hU,(hN l).2⟩
  obtain ⟨c,hT⟩ := exists_tied h h' hF (hN l).1 hPO hPW hl
  obtain ⟨H,hr⟩ := B.read hT
  obtain rfl := hU c (kid b' i') ((hr.core h h' hF hF').symm.trans (k1.trans (h4.trans k2.symm)))
  refine B.same_child hT fun h0 => ?_
  rw [kid_touch h hc h0, kid_touch h' hc' (hr.zero.1 h0), (c6 u c3.le).1, (d6 γ d3.le).1]
  exact M.point

end CriticalFK.P2043
#print axioms CriticalFK.P2043.children
