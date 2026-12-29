import CriticalFK.P873Schema
import CriticalFK.P873Stuff

/-! P873: good blocks which speak about different callers, put side by side. Nothing is refined,
only request numbers are moved. The blocks have different mark keys already (`Block.Marks`). -/
noncomputable section
open Set MeasureTheory Filter
open scoped Classical ENNReal
namespace CriticalFK.P873
open I01

/-- Two blocks do not speak about the same caller. -/
def Foreign (b c : Block) : Prop := ∀ r ∈ b.q, ∀ s ∈ c.q,
  (IsCentral r ∧ ¬ IsCentral s) ∨ (¬ IsCentral r ∧ IsCentral s) ∨ r.address ≠ s.address

theorem Foreign.symm {b c : Block} (h : Foreign b c) : Foreign c b := fun r hr s hs => by
  rcases h s hs r hr with ⟨h, h'⟩ | ⟨h, h'⟩ | h
  · exact Or.inr (Or.inl ⟨h', h⟩)
  · exact Or.inl ⟨h', h⟩
  · exact Or.inr (Or.inr h.symm)

theorem isCentral_iff {x : PalmSample} (b : Block) (P : ℝ) (u : Seeds) (i : ℕ) (r) :
    IsCentral r ↔ ∃ t s, (b.piece x P u i r).request = .central t s := by
  rw [Block.piece, read_request]; rfl

def code (bs : List Block) : ℕ := Encodable.encode (joined bs)

theorem requests_code (bs : List Block) : mosaicRequests (code bs) = joined bs := by
  simp [mosaicRequests, code]

variable {bs : List Block} (hsh : ∀ b ∈ bs, b.Shape) (x : PalmSample) (P : ℝ) (u : Seeds)
include hsh

/-- The piece at place `k` of the long schedule is a piece of one block. -/
theorem joined_piece {k : ℕ} {e : ℕ × ℕ} (h : (slots bs)[k]? = some e) :
    ∃ b r, bs[e.1]? = some b ∧ b.q[e.2]? = some r ∧
      (finiteMosaicPieces x P (code bs) (u, joinedRanks bs))[k]? =
        some (renPiece (place bs e.1) id (b.piece x P u e.2 r)) := by
  obtain ⟨b, r, hb, hr, hk⟩ := slot_block h
  refine ⟨b, r, hb, hr, ?_⟩
  have hs := sits hb (hsh b (List.mem_of_getElem? hb)).1
  have hq : (joined bs)[k]? = some (renReq (place bs e.1) id r) := by
    rw [hk, (hs e.2).1, hr]; rfl
  rw [finiteMosaicPieces, requests_code, List.getElem?_map, List.getElem?_zipIdx, hq]
  simp only [Option.map_some, zero_add, Option.some.injEq]
  conv_lhs => rw [hk]
  rw [read_ren u hs x P e.2 r, renPiece, Block.piece, read_request]
  rfl

theorem joined_length : (finiteMosaicPieces x P (code bs) (u, joinedRanks bs)).length =
    (slots bs).length := by
  simp [finiteMosaicPieces, requests_code, joined]

theorem joined_get {k : ℕ} {p : MosaicPiece x}
    (h : (finiteMosaicPieces x P (code bs) (u, joinedRanks bs))[k]? = some p) :
    ∃ e b r, (slots bs)[k]? = some e ∧ bs[e.1]? = some b ∧ b.q[e.2]? = some r ∧
      p = renPiece (place bs e.1) id (b.piece x P u e.2 r) := by
  have hk := (List.getElem?_eq_some_iff.mp h).1
  rw [joined_length hsh] at hk
  obtain ⟨b, r, hb, hr, hp⟩ := joined_piece hsh x P u (List.getElem?_eq_getElem hk)
  exact ⟨_, b, r, List.getElem?_eq_getElem hk, hb, hr, Option.some.inj (h.symm.trans hp)⟩

/-- Conversely each request of each block has its place. -/
theorem joined_place {f i : ℕ} {b : Block} {r : MosaicRequest} (hb : bs[f]? = some b)
    (hr : b.q[i]? = some r) :
    (finiteMosaicPieces x P (code bs) (u, joinedRanks bs))[place bs f i]? =
      some (renPiece (place bs f) id (b.piece x P u i r)) := by
  have hm : (f, i) ∈ slots bs := mem_slots.mpr ⟨r, by simp [reqAt, hb, hr]⟩
  obtain ⟨b', r', hb', hr', hp⟩ := joined_piece hsh x P u (getElem?_place hm)
  cases hb.symm.trans hb'
  cases hr.symm.trans hr'
  exact hp

theorem joined_separate (hap : bs.Pairwise Foreign)
    (hv : ∀ (f : ℕ) (b : Block), bs[f]? = some b → b.Good x P u) :
    (finiteMosaicPieces x P (code bs) (u, joinedRanks bs)).Pairwise MosaicPiece.Separate := by
  rw [List.pairwise_iff_getElem]
  intro k k' hk hk' hkk
  obtain ⟨e, b, r, he, hb, hr, hp⟩ := joined_get hsh x P u (List.getElem?_eq_getElem hk)
  obtain ⟨e', b', r', he', hb', hr', hp'⟩ := joined_get hsh x P u (List.getElem?_eq_getElem hk')
  rw [hp, hp', separate_ren]
  by_cases hf : e.1 = e'.1
  · obtain ⟨f, i⟩ := e
    obtain ⟨f', i'⟩ := e'
    obtain rfl : f = f' := hf
    obtain rfl : b = b' := Option.some.inj (hb.symm.trans hb')
    refine (hv f b hb).separate i r i' r' hr hr' ?_
    rintro rfl
    obtain ⟨h1, h1'⟩ := List.getElem?_eq_some_iff.mp he
    obtain ⟨h2, h2'⟩ := List.getElem?_eq_some_iff.mp he'
    exact hkk.ne (((slots_nodup bs).getElem_inj_iff).mp (h1'.trans h2'.symm))
  · have hab : Foreign b b' := by
      obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.mp hb
      obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.mp hb'
      rcases Nat.lt_or_gt_of_ne hf with h | h
      · exact List.pairwise_iff_getElem.mp hap _ _ h1 h2 h
      · exact (List.pairwise_iff_getElem.mp hap _ _ h2 h1 h).symm
    rcases hab r (List.mem_of_getElem? hr) r' (List.mem_of_getElem? hr') with ⟨h, h'⟩ | ⟨h, h'⟩ | h
    · refine separate_central ((isCentral_iff b P _ e.2 r).mp h) fun t s hts => h' ?_
      exact (isCentral_iff b' P _ e'.2 r').mpr ⟨t, s, hts⟩
    · refine separate_symm (separate_central ((isCentral_iff b' P _ e'.2 r').mp h')
        fun t s hts => h ?_)
      exact (isCentral_iff b P _ e.2 r).mpr ⟨t, s, hts⟩
    · refine separate_of_address ?_
      simpa only [Block.piece, read_request] using h

end CriticalFK.P873
