import Mathlib.Data.Bool.Count
import Mathlib.Data.List.Rotate
import Mathlib.Order.Lattice.Nat

/-- A vertex is a binary word of length N with exactly L zeros. -/
def chervovFiveVertex (L N : ℕ) (word : List Bool) : Prop :=
  word.length = N ∧ word.count false = L

def chervovFiveCenter (L N : ℕ) : List Bool :=
  List.replicate L false ++ List.replicate (N - L) true

/-- Apply one cycle on an in-bounds window of five consecutive positions.
The same direction is used for every window. -/
def chervovFiveStep (left : Bool) (x y : List Bool) : Prop :=
  ∃ i : ℕ, i + 5 ≤ x.length ∧
    y = x.take i ++ ((x.drop i).take 5).rotate (if left then 1 else 4) ++ x.drop (i + 5)

/-- Directed reachability in at most m moves. -/
def chervovFiveReach (left : Bool) : ℕ → List Bool → List Bool → Prop
  | 0, x, y => y = x
  | m + 1, x, y => chervovFiveReach left m x y ∨
      ∃ z, chervovFiveReach left m x z ∧ chervovFiveStep left z y

def chervovFiveCenterBounds (left : Bool) (L N : ℕ) : Set ℕ :=
  {m | ∀ y, chervovFiveVertex L N y → chervovFiveReach left m (chervovFiveCenter L N) y}

def chervovFiveDiameterBounds (left : Bool) (L N : ℕ) : Set ℕ :=
  {m | ∀ x y, chervovFiveVertex L N x → chervovFiveVertex L N y → chervovFiveReach left m x y}

/-- The printed expression, with N - L = t + 1. -/
def chervovFiveFormula (L N : ℕ) : ℕ :=
  L * ((N - L) / 4) + (if (N - L) % 4 = 0 then 1 else 0)

/-- The printed k = 5 clause for one fixed cycle convention and distance reading. -/
def wishpool_target_prop : Prop :=
  ∃ left : Bool,
    (∀ L N : ℕ, 4 ≤ L → L + 9 ≤ N →
      IsLeast (chervovFiveCenterBounds left L N) (chervovFiveFormula L N)) ∨
    (∀ L N : ℕ, 4 ≤ L → L + 9 ≤ N →
      IsLeast (chervovFiveDiameterBounds left L N) (chervovFiveFormula L N))
