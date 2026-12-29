import CriticalFK.P503Encoder
import CriticalFK.I01StatementsFinite

noncomputable section
open scoped Classical
namespace CriticalFK.P503

/-- Exact incidence-preserving disk encoding, with every prescribed direction tape. -/
theorem DiskEncoding_of : I01.DiskEncoding := by
  refine ⟨?_,?_,?_⟩
  · intro p D coins
    have h := encodes_exists D coins
    simpa only [I01.diskCode,dif_pos h] using h.choose_spec
  · intro c hc
    obtain ⟨D,hD⟩ := represents_exists c hc
    exact ⟨D,hD,fun E hE => represents_unique c hE hD⟩
  · intro c D h
    exact ⟨represents_perimeter h,represents_stats c h⟩

#print axioms DiskEncoding_of
end CriticalFK.P503
