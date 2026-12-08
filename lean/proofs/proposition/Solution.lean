-- trureturing-ref: e06a13acafb2078b0f9de23b9d7aeb845b287ea0
import Target
import D5.S3.Combinatorics.ShrunkenGrassmannianConjectureFifteenRefutation

open D5.S3.Combinatorics.ShrunkenGrassmannianConjectureFifteenRefutation

private theorem chervovFiveReach_eq (left : Bool) (m : ℕ) (x y : List Bool) :
    chervovFiveReach left m x y = ReachDir left 5 m x y := by
  induction m generalizing x y with
  | zero => rfl
  | succ m ih =>
    rw [chervovFiveReach, ReachDir]
    simp only [ih]
    cases left <;> rfl

private theorem chervovFiveCenter_eq (left : Bool) (L N : ℕ) :
    sInf (chervovFiveCenterBounds left L N) = eccDir left 5 L N := by
  simp only [chervovFiveCenterBounds, chervovFiveReach_eq, eccDir]
  rfl

private theorem chervovFiveDiameter_eq (left : Bool) (L N : ℕ) :
    sInf (chervovFiveDiameterBounds left L N) = diamDir left 5 L N := by
  simp only [chervovFiveDiameterBounds, chervovFiveReach_eq, diamDir]
  rfl

private theorem chervovFiveFormula_pos (L N : ℕ) (hL : 4 ≤ L) (hN : L + 9 ≤ N) :
    0 < chervovFiveFormula L N := by
  have hProduct : 0 < L * ((N - L) / 4) := Nat.mul_pos (by omega) (by omega)
  unfold chervovFiveFormula
  omega

private theorem chervovFive_isLeast_iff {bounds : Set ℕ} {m : ℕ} (hm : 0 < m) :
    IsLeast bounds m ↔ sInf bounds = m := by
  constructor
  · intro h
    exact le_antisymm (Nat.sInf_le h.1) (h.2 (Nat.sInf_mem ⟨m, h.1⟩))
  · intro h
    have hBounds : bounds.Nonempty := by
      by_contra hEmpty
      rw [Set.not_nonempty_iff_eq_empty] at hEmpty
      rw [hEmpty, Nat.sInf_empty] at h
      omega
    rw [← h]
    exact ⟨Nat.sInf_mem hBounds, fun _ hn => Nat.sInf_le hn⟩

private theorem chervovFiveClaim_iff : wishpool_target_prop ↔ claim := by
  unfold wishpool_target_prop claim clauseFive
  simp only [← chervovFiveCenter_eq, ← chervovFiveDiameter_eq]
  constructor
  · rintro ⟨left, hCenter | hDiameter⟩
    · exact ⟨left, Or.inl fun L N hL hN =>
        (chervovFive_isLeast_iff (chervovFiveFormula_pos L N hL hN)).mp (hCenter L N hL hN)⟩
    · exact ⟨left, Or.inr fun L N hL hN =>
        (chervovFive_isLeast_iff (chervovFiveFormula_pos L N hL hN)).mp (hDiameter L N hL hN)⟩
  · rintro ⟨left, hCenter | hDiameter⟩
    · exact ⟨left, Or.inl fun L N hL hN =>
        (chervovFive_isLeast_iff (chervovFiveFormula_pos L N hL hN)).mpr (hCenter L N hL hN)⟩
    · exact ⟨left, Or.inr fun L N hL hN =>
        (chervovFive_isLeast_iff (chervovFiveFormula_pos L N hL hN)).mpr (hDiameter L N hL hN)⟩

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  fun h => result (chervovFiveClaim_iff.mp h)
