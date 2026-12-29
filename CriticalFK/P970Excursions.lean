import CriticalFK.P970Outline

/-! Whole excursions, including both endpoints, match on a closed clock prefix. -/
set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory IGBlueprint
open scoped ENNReal NNReal Classical
namespace CriticalFK.P970
open S05 S44 P474

theorem excursionsMatch_of : ExcursionsMatch := by
  intro d e g h s φ hp j a b hj hb
  obtain ⟨hab, na, nb⟩ := hp.ends j a b hj
  obtain ⟨r, har, hrb⟩ := exists_between hab
  have hle : ∀ t ≤ b, t ∈ Icc 0 s := fun t ht => ⟨zero_le, ht.trans hb⟩
  have hlt : ∀ {t u : ℝ≥0}, t ≤ b → u ≤ b → (φ t < φ u ↔ t < u) :=
    fun ht hu => hp.mono.lt_iff_lt (hle _ ht) (hle _ hu)
  have hon : ∀ u ≤ φ b, ∃ t ∈ Icc 0 b, φ t = u := by
    intro u hu
    have : u ∈ φ '' Icc 0 b := by
      rw [prefix_image hp.cont hp.mono hp.zero hb]
      exact ⟨zero_le, hu⟩
    exact this
  obtain ⟨k, c, f, hk, hcr, hrf⟩ :=
    (hp.tours r (hrb.le.trans hb)).1 ⟨j, a, b, hj, har, hrb⟩
  obtain ⟨_, nc, nf⟩ := hp.ends' k c f hk
  have hcb : c ≤ φ b :=
    hcr.le.trans (hp.mono.monotoneOn (hle r hrb.le) (hle b le_rfl) hrb.le)
  have ec : c = φ a := by
    rcases lt_trichotomy c (φ a) with hca | hca | hca
    · exact (na ((hp.tours a (hab.le.trans hb)).2
        ⟨k, c, f, hk, hca, ((hlt hab.le hrb.le).2 har).trans hrf⟩)).elim
    · exact hca
    · obtain ⟨t, ht, et⟩ := hon c hcb
      have hat : a < t := (hlt hab.le ht.2).1 (et ▸ hca)
      have htr : t < r := (hlt ht.2 hrb.le).1 (et ▸ hcr)
      apply (nc ?_).elim
      rw [← et]
      exact (hp.tours t (ht.2.trans hb)).1 ⟨j, a, b, hj, hat, htr.trans hrb⟩
  have ef : f = φ b := by
    rcases lt_trichotomy f (φ b) with hfb | hfb | hfb
    · obtain ⟨t, ht, et⟩ := hon f hfb.le
      have hrt : r < t := (hlt hrb.le ht.2).1 (et ▸ hrf)
      have htb : t < b := (hlt ht.2 le_rfl).1 (et ▸ hfb)
      apply (nf ?_).elim
      rw [← et]
      exact (hp.tours t (ht.2.trans hb)).1 ⟨j, a, b, hj, har.trans hrt, htb⟩
    · exact hfb
    · exact (nb ((hp.tours b hb).2
        ⟨k, c, f, hk, hcr.trans ((hlt hrb.le le_rfl).2 hrb), hfb⟩)).elim
  exact ⟨k, by rw [hk, ec, ef]⟩

end CriticalFK.P970
