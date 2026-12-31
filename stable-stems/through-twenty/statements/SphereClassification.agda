{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SphereClassification where

-- A finite description and an equivalence for π_(n+s)(Sⁿ).
-- The description computes from n and s alone. Only its certificate
-- depends on the proof of a diagonal.
open import Summary using (Stable; StableStems; Unstable; StemFourteen;
  StemFifteen; StemSixteen; StemSeventeen; StemEighteen; StemNineteen; StemTwenty; C; _⊕_)
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; predℕ; _+_; +-assoc; +-comm; NonZero)
open import Cubical.Data.Nat.Order.Inductive using (_<ᵗ_)
open import Cubical.Data.Fin.Base using (Fin; fzero; fsuc)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import Cubical.Algebra.Group.Instances.Unit using (UnitGroup₀; contrGroupEquivUnit)

-- The two bounds on valid numerals reduce to Unit. Re-export its
-- instance so clients can call lookup and sphereEquiv directly.
open import Cubical.Data.Unit public using (tt)

-- The factors are ordered as in Summary. Cyclic modulus zero means ℤ.
infixr 6 _⊞_
data AbelianCode : Type where
  trivial : AbelianCode
  cyclic : ℕ → AbelianCode
  _⊞_ : AbelianCode → AbelianCode → AbelianCode

pattern free = cyclic 0

⟦_⟧ : AbelianCode → Group₀
⟦ trivial ⟧ = UnitGroup₀
⟦ cyclic m ⟧ = C m
⟦ a ⊞ b ⟧ = ⟦ a ⟧ ⊕ ⟦ b ⟧

Classified : Group₀ → Type
Classified G = Σ[ c ∈ AbelianCode ] GroupEquiv ⟦ c ⟧ G

-- The sphere dimension is 1 + m, including π₁(S¹).
SphereGroup : Fin 21 → ℕ → Group₀
SphereGroup s m = π'Gr (m + fst s) (S₊∙ (suc m))

record Diagonals : Type₁ where
  field
    stable : StableStems
    unstable : Unstable
    fourteen : StemFourteen
    fifteen : StemFifteen
    sixteen : StemSixteen
    seventeen : StemSeventeen
    eighteen : StemEighteen
    nineteen : StemNineteen
    twenty : StemTwenty

private
  open Diagonals renaming (stable to early)
  module S = StableStems
  module U = Unstable

  klein cube fourth : AbelianCode
  klein = cyclic 2 ⊞ cyclic 2
  cube = cyclic 2 ⊞ klein
  fourth = cyclic 2 ⊞ cube

  zeroGroup : {G : Group₀} → isContr (fst G) → GroupEquiv UnitGroup₀ G
  zeroGroup {G} p = invGroupEquiv (contrGroupEquivUnit {G = G} p)

-- The finite code is independent of the proofs of the entries.
private
  Entry : Fin 21 → ℕ → Type₁
  Entry s m = Σ[ c ∈ AbelianCode ]
    (Diagonals → GroupEquiv ⟦ c ⟧ (SphereGroup s m))

  -- A dependent table with a finite prefix and an infinite tail.
  table : {ℓ : Level} (s : ℕ) (P : ℕ → Type ℓ) →
    ((j : Fin s) → P (fst j)) → ((k : ℕ) → P (s + k)) → (i : ℕ) → P i
  table 0 P a b i = b i
  table (suc s) P a b 0 = a fzero
  table (suc s) P a b (suc i) = table s (λ j → P (suc j)) (λ j → a (fsuc j)) b i

  table-tail : {ℓ : Level} (s : ℕ) (P : ℕ → Type ℓ)
    (a : (j : Fin s) → P (fst j)) (b : (k : ℕ) → P (s + k)) (k : ℕ) →
    table s P a b (s + k) ≡ b k
  table-tail 0 P a b k = refl
  table-tail (suc s) P a b k = table-tail s (λ j → P (suc j)) (λ j → a (fsuc j)) b k

  stableEntry : (s : Fin 21) → Σ[ c ∈ AbelianCode ]
    (Diagonals → (k : ℕ) → GroupEquiv ⟦ c ⟧ (Stable (fst s) k))
  stableEntry (0 , _) = free , λ d k → S.zero (early d) k
  stableEntry (1 , _) = cyclic 2 , λ d k → S.one (early d) k
  stableEntry (2 , _) = cyclic 2 , λ d k → S.two (early d) k
  stableEntry (3 , _) = cyclic 24 , λ d k → S.three (early d) k
  stableEntry (4 , _) = trivial , λ d k → zeroGroup {G = Stable 4 k} (S.four (early d) k)
  stableEntry (5 , _) = trivial , λ d k → zeroGroup {G = Stable 5 k} (S.five (early d) k)
  stableEntry (6 , _) = cyclic 2 , λ d k → S.six (early d) k
  stableEntry (7 , _) = cyclic 240 , λ d k → S.seven (early d) k
  stableEntry (8 , _) = klein , λ d k → S.eight (early d) k
  stableEntry (9 , _) = cube , λ d k → S.nine (early d) k
  stableEntry (10 , _) = cyclic 6 , λ d k → S.ten (early d) k
  stableEntry (11 , _) = cyclic 504 , λ d k → S.eleven (early d) k
  stableEntry (12 , _) = trivial , λ d k → zeroGroup {G = Stable 12 k} (S.twelve (early d) k)
  stableEntry (13 , _) = cyclic 3 , λ d k → S.thirteen (early d) k
  stableEntry (14 , _) = klein , λ d k → StemFourteen.stable (fourteen d) k
  stableEntry (15 , _) = (cyclic 32 ⊞ cyclic 2) ⊞ cyclic 3 ⊞ cyclic 5 , λ d k → StemFifteen.stable (fifteen d) k
  stableEntry (16 , _) = klein , λ d k → StemSixteen.stable (sixteen d) k
  stableEntry (17 , _) = fourth , λ d k → StemSeventeen.stable (seventeen d) k
  stableEntry (18 , _) = cyclic 8 ⊞ cyclic 2 , λ d k → StemEighteen.stable (eighteen d) k
  stableEntry (19 , _) = (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 11 ⊞ cyclic 3 , λ d k → StemNineteen.stable (nineteen d) k
  stableEntry (20 , _) = cyclic 24 , λ d k → StemTwenty.stable (twenty d) k
  stableEntry (suc 20 , ())

  -- Only the certificate is reindexed. The description stays constant.
  tail : (s : Fin 21) (k : ℕ) → Entry s (suc (fst s + k))
  tail s k = fst e , λ d → subst (λ G → GroupEquiv ⟦ fst e ⟧ G) indices (snd e d k)
    where
    e = stableEntry s
    j = fst s
    indices : Stable j k ≡ SphereGroup s (suc (j + k))
    indices = cong₂ (λ a b → π'Gr (suc a) (S₊∙ (2 + b)))
      (+-assoc k j j ∙ cong (_+ j) (+-comm k j)) (+-comm k j)

  -- The second index counts from S² up to S^(s+1).
  row : (s : Fin 21) (j : Fin (fst s)) → Entry s (suc (fst j))
  row (0 , _) (0 , ())

  row (1 , _) (0 , _) = free , λ d → U.three-two (unstable d)
  row (1 , _) (1 , ())

  row (2 , _) (0 , _) = cyclic 2 , λ d → U.four-two (unstable d)
  row (2 , _) (1 , _) = cyclic 2 , λ d → U.five-three (unstable d)
  row (2 , _) (2 , ())

  row (3 , _) (0 , _) = cyclic 2 , λ d → U.five-two (unstable d)
  row (3 , _) (1 , _) = cyclic 12 , λ d → U.six-three (unstable d)
  row (3 , _) (2 , _) = free ⊞ cyclic 12 , λ d → U.seven-four (unstable d)
  row (3 , _) (3 , ())

  row (4 , _) (0 , _) = cyclic 12 , λ d → U.six-two (unstable d)
  row (4 , _) (1 , _) = cyclic 2 , λ d → U.seven-three (unstable d)
  row (4 , _) (2 , _) = klein , λ d → U.eight-four (unstable d)
  row (4 , _) (3 , _) = cyclic 2 , λ d → U.nine-five (unstable d)
  row (4 , _) (4 , ())

  row (5 , _) (0 , _) = cyclic 2 , λ d → U.seven-two (unstable d)
  row (5 , _) (1 , _) = cyclic 2 , λ d → U.eight-three (unstable d)
  row (5 , _) (2 , _) = klein , λ d → U.nine-four (unstable d)
  row (5 , _) (3 , _) = cyclic 2 , λ d → U.ten-five (unstable d)
  row (5 , _) (4 , _) = free , λ d → U.eleven-six (unstable d)
  row (5 , _) (5 , ())

  row (6 , _) (0 , _) = cyclic 2 , λ d → U.eight-two (unstable d)
  row (6 , _) (1 , _) = cyclic 3 , λ d → U.nine-three (unstable d)
  row (6 , _) (2 , _) = cyclic 24 ⊞ cyclic 3 , λ d → U.ten-four (unstable d)
  row (6 , _) (3 , _) = cyclic 2 , λ d → U.eleven-five (unstable d)
  row (6 , _) (4 , _) = cyclic 2 , λ d → U.twelve-six (unstable d)
  row (6 , _) (5 , _) = cyclic 2 , λ d → U.thirteen-seven (unstable d)
  row (6 , _) (6 , ())

  row (7 , _) (0 , _) = cyclic 3 , λ d → U.nine-two (unstable d)
  row (7 , _) (1 , _) = cyclic 15 , λ d → U.ten-three (unstable d)
  row (7 , _) (2 , _) = cyclic 15 , λ d → U.eleven-four (unstable d)
  row (7 , _) (3 , _) = cyclic 30 , λ d → U.twelve-five (unstable d)
  row (7 , _) (4 , _) = cyclic 60 , λ d → U.thirteen-six (unstable d)
  row (7 , _) (5 , _) = cyclic 120 , λ d → U.fourteen-seven (unstable d)
  row (7 , _) (6 , _) = free ⊞ cyclic 120 , λ d → U.fifteen-eight (unstable d)
  row (7 , _) (7 , ())

  row (8 , _) (0 , _) = cyclic 15 , λ d → U.ten-two (unstable d)
  row (8 , _) (1 , _) = cyclic 2 , λ d → U.eleven-three (unstable d)
  row (8 , _) (2 , _) = cyclic 2 , λ d → U.twelve-four (unstable d)
  row (8 , _) (3 , _) = cyclic 2 , λ d → U.thirteen-five (unstable d)
  row (8 , _) (4 , _) = cyclic 24 ⊞ cyclic 2 , λ d → U.fourteen-six (unstable d)
  row (8 , _) (5 , _) = cube , λ d → U.fifteen-seven (unstable d)
  row (8 , _) (6 , _) = cube ⊞ cyclic 2 , λ d → U.sixteen-eight (unstable d)
  row (8 , _) (7 , _) = cube , λ d → U.seventeen-nine (unstable d)
  row (8 , _) (8 , ())

  row (9 , _) (0 , _) = cyclic 2 , λ d → U.eleven-two (unstable d)
  row (9 , _) (1 , _) = klein , λ d → U.twelve-three (unstable d)
  row (9 , _) (2 , _) = cube , λ d → U.thirteen-four (unstable d)
  row (9 , _) (3 , _) = cube , λ d → U.fourteen-five (unstable d)
  row (9 , _) (4 , _) = cube , λ d → U.fifteen-six (unstable d)
  row (9 , _) (5 , _) = cube ⊞ cyclic 2 , λ d → U.sixteen-seven (unstable d)
  row (9 , _) (6 , _) = (cyclic 2 ⊞ cube) ⊞ cyclic 2 , λ d → U.seventeen-eight (unstable d)
  row (9 , _) (7 , _) = cyclic 2 ⊞ cube , λ d → U.eighteen-nine (unstable d)
  row (9 , _) (8 , _) = free ⊞ cube , λ d → U.nineteen-ten (unstable d)
  row (9 , _) (9 , ())

  row (10 , _) (0 , _) = klein , λ d → U.twelve-two (unstable d)
  row (10 , _) (1 , _) = cyclic 4 ⊞ cyclic 2 ⊞ cyclic 3 , λ d → U.thirteen-three (unstable d)
  row (10 , _) (2 , _) = cyclic 120 ⊞ cyclic 4 ⊞ cyclic 2 ⊞ cyclic 3 , λ d → U.fourteen-four (unstable d)
  row (10 , _) (3 , _) = (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 9 , λ d → U.fifteen-five (unstable d)
  row (10 , _) (4 , _) = (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 9 , λ d → U.sixteen-six (unstable d)
  row (10 , _) (5 , _) = cyclic 8 ⊞ cyclic 2 ⊞ cyclic 3 , λ d → U.seventeen-seven (unstable d)
  row (10 , _) (6 , _) = cyclic 24 ⊞ cyclic 8 ⊞ cyclic 2 ⊞ cyclic 3 , λ d → U.eighteen-eight (unstable d)
  row (10 , _) (7 , _) = cyclic 8 ⊞ cyclic 2 ⊞ cyclic 3 , λ d → U.nineteen-nine (unstable d)
  row (10 , _) (8 , _) = cyclic 4 ⊞ cyclic 2 ⊞ cyclic 3 , λ d → U.twenty-ten (unstable d)
  row (10 , _) (9 , _) = cyclic 2 ⊞ cyclic 2 ⊞ cyclic 3 , λ d → U.twenty-one-eleven (unstable d)
  row (10 , _) (10 , ())

  row (11 , _) (0 , _) = cyclic 4 ⊞ cyclic 2 ⊞ cyclic 3 , λ d → U.thirteen-two (unstable d)
  row (11 , _) (1 , _) = (cyclic 4 ⊞ klein) ⊞ cyclic 3 ⊞ cyclic 7 , λ d → U.fourteen-three (unstable d)
  row (11 , _) (2 , _) = cube ⊞ (cyclic 4 ⊞ klein) ⊞ cyclic 3 ⊞ cyclic 7 , λ d → U.fifteen-four (unstable d)
  row (11 , _) (3 , _) = klein ⊞ cyclic 504 , λ d → U.sixteen-five (unstable d)
  row (11 , _) (4 , _) = cyclic 4 ⊞ cyclic 504 , λ d → U.seventeen-six (unstable d)
  row (11 , _) (5 , _) = cyclic 2 ⊞ cyclic 504 , λ d → U.eighteen-seven (unstable d)
  row (11 , _) (6 , _) = cyclic 2 ⊞ cyclic 504 , λ d → U.nineteen-eight (unstable d)
  row (11 , _) (7 , _) = cyclic 2 ⊞ cyclic 504 , λ d → U.twenty-nine (unstable d)
  row (11 , _) (8 , _) = cyclic 504 , λ d → U.twenty-one-ten (unstable d)
  row (11 , _) (9 , _) = cyclic 504 , λ d → U.twenty-two-eleven (unstable d)
  row (11 , _) (10 , _) = free ⊞ cyclic 504 , λ d → U.twenty-three-twelve (unstable d)
  row (11 , _) (11 , ())

  row (12 , _) (0 , _) = (cyclic 4 ⊞ klein) ⊞ cyclic 3 ⊞ cyclic 7 , λ d → U.fourteen-two (unstable d)
  row (12 , _) (1 , _) = klein , λ d → U.fifteen-three (unstable d)
  row (12 , _) (2 , _) = (cube ⊞ cyclic 2) ⊞ klein , λ d → U.sixteen-four (unstable d)
  row (12 , _) (3 , _) = cube , λ d → U.seventeen-five (unstable d)
  row (12 , _) (4 , _) = cyclic 240 , λ d → U.eighteen-six (unstable d)
  row (12 , _) (5 , _) = trivial , λ d → zeroGroup {G = π'Gr 18 (S₊∙ 7)} (U.nineteen-seven (unstable d))
  row (12 , _) (6 , _) = trivial , λ d → zeroGroup {G = π'Gr 19 (S₊∙ 8)} (U.twenty-eight (unstable d))
  row (12 , _) (7 , _) = trivial , λ d → zeroGroup {G = π'Gr 20 (S₊∙ 9)} (U.twenty-one-nine (unstable d))
  row (12 , _) (8 , _) = cyclic 12 , λ d → U.twenty-two-ten (unstable d)
  row (12 , _) (9 , _) = cyclic 2 , λ d → U.twenty-three-eleven (unstable d)
  row (12 , _) (10 , _) = klein , λ d → U.twenty-four-twelve (unstable d)
  row (12 , _) (11 , _) = cyclic 2 , λ d → U.twenty-five-thirteen (unstable d)
  row (12 , _) (12 , ())

  row (13 , _) (0 , _) = klein , λ d → U.fifteen-two (unstable d)
  row (13 , _) (1 , _) = cyclic 2 ⊞ cyclic 3 , λ d → U.sixteen-three (unstable d)
  row (13 , _) (2 , _) = (cyclic 8 ⊞ cyclic 2 ⊞ cyclic 3) ⊞ cyclic 2 ⊞ cyclic 3 , λ d → U.seventeen-four (unstable d)
  row (13 , _) (3 , _) = (cyclic 3 ⊞ cyclic 2) ⊞ cyclic 2 , λ d → U.eighteen-five (unstable d)
  row (13 , _) (4 , _) = cyclic 3 ⊞ cyclic 2 , λ d → U.nineteen-six (unstable d)
  row (13 , _) (5 , _) = cyclic 3 ⊞ cyclic 2 , λ d → U.twenty-seven (unstable d)
  row (13 , _) (6 , _) = cyclic 2 ⊞ cyclic 3 ⊞ cyclic 2 , λ d → U.twenty-one-eight (unstable d)
  row (13 , _) (7 , _) = cyclic 2 ⊞ cyclic 3 , λ d → U.twenty-two-nine (unstable d)
  row (13 , _) (8 , _) = cyclic 2 ⊞ cyclic 3 , λ d → U.twenty-three-ten (unstable d)
  row (13 , _) (9 , _) = (cyclic 2 ⊞ cyclic 3) ⊞ cyclic 2 , λ d → U.twenty-four-eleven (unstable d)
  row (13 , _) (10 , _) = (cyclic 3 ⊞ cyclic 2) ⊞ cyclic 2 , λ d → U.twenty-five-twelve (unstable d)
  row (13 , _) (11 , _) = cyclic 3 ⊞ cyclic 2 , λ d → U.twenty-six-thirteen (unstable d)
  row (13 , _) (12 , _) = free ⊞ cyclic 3 , λ d → U.twenty-seven-fourteen (unstable d)
  row (13 , _) (13 , ())

  row (14 , _) (0 , _) = cyclic 2 ⊞ cyclic 3 , λ d → StemFourteen.sixteen-two (fourteen d)
  row (14 , _) (1 , _) = cyclic 2 ⊞ cyclic 3 ⊞ cyclic 5 , λ d → StemFourteen.seventeen-three (fourteen d)
  row (14 , _) (2 , _) = (cyclic 2 ⊞ cyclic 504) ⊞ cyclic 2 ⊞ cyclic 3 ⊞ cyclic 5 , λ d → StemFourteen.eighteen-four (fourteen d)
  row (14 , _) (3 , _) = klein ⊞ cyclic 3 , λ d → StemFourteen.nineteen-five (fourteen d)
  row (14 , _) (4 , _) = (cyclic 2 ⊞ cyclic 4) ⊞ cyclic 3 , λ d → StemFourteen.twenty-six (fourteen d)
  row (14 , _) (5 , _) = (cyclic 8 ⊞ cyclic 4) ⊞ cyclic 3 , λ d → StemFourteen.twenty-one-seven (fourteen d)
  row (14 , _) (6 , _) = cyclic 240 ⊞ (cyclic 8 ⊞ cyclic 4) ⊞ cyclic 3 , λ d → StemFourteen.twenty-two-eight (fourteen d)
  row (14 , _) (7 , _) = cyclic 16 ⊞ cyclic 4 , λ d → StemFourteen.twenty-three-nine (fourteen d)
  row (14 , _) (8 , _) = cyclic 16 ⊞ cyclic 2 , λ d → StemFourteen.twenty-four-ten (fourteen d)
  row (14 , _) (9 , _) = cyclic 16 ⊞ cyclic 2 , λ d → StemFourteen.twenty-five-eleven (fourteen d)
  row (14 , _) (10 , _) = cyclic 12 ⊞ cyclic 16 ⊞ cyclic 2 , λ d → StemFourteen.twenty-six-twelve (fourteen d)
  row (14 , _) (11 , _) = cyclic 16 ⊞ cyclic 2 , λ d → StemFourteen.twenty-seven-thirteen (fourteen d)
  row (14 , _) (12 , _) = cyclic 8 ⊞ cyclic 2 , λ d → StemFourteen.twenty-eight-fourteen (fourteen d)
  row (14 , _) (13 , _) = cyclic 4 ⊞ cyclic 2 , λ d → StemFourteen.twenty-nine-fifteen (fourteen d)
  row (14 , _) (14 , ())

  row (15 , _) (0 , _) = cyclic 2 ⊞ cyclic 3 ⊞ cyclic 5 , λ d → StemFifteen.seventeen-two (fifteen d)
  row (15 , _) (1 , _) = cyclic 2 ⊞ cyclic 3 ⊞ cyclic 5 , λ d → StemFifteen.eighteen-three (fifteen d)
  row (15 , _) (2 , _) = cyclic 2 ⊞ cyclic 3 ⊞ cyclic 5 , λ d → StemFifteen.nineteen-four (fifteen d)
  row (15 , _) (3 , _) = klein ⊞ cyclic 3 ⊞ cyclic 5 , λ d → StemFifteen.twenty-five (fifteen d)
  row (15 , _) (4 , _) = (cyclic 4 ⊞ cyclic 2) ⊞ cyclic 3 ⊞ cyclic 3 ⊞ cyclic 5 , λ d → StemFifteen.twenty-one-six (fifteen d)
  row (15 , _) (5 , _) = klein ⊞ (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 3 ⊞ cyclic 5 , λ d → StemFifteen.twenty-two-seven (fifteen d)
  row (15 , _) (6 , _) = klein ⊞ klein ⊞ (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 3 ⊞ cyclic 5 , λ d → StemFifteen.twenty-three-eight (fifteen d)
  row (15 , _) (7 , _) = klein ⊞ (cyclic 16 ⊞ cyclic 2) ⊞ cyclic 3 ⊞ cyclic 5 , λ d → StemFifteen.twenty-four-nine (fifteen d)
  row (15 , _) (8 , _) = cyclic 2 ⊞ (cyclic 16 ⊞ cyclic 2) ⊞ cyclic 3 ⊞ cyclic 5 , λ d → StemFifteen.twenty-five-ten (fifteen d)
  row (15 , _) (9 , _) = (cyclic 16 ⊞ cyclic 2) ⊞ cyclic 3 ⊞ cyclic 5 , λ d → StemFifteen.twenty-six-eleven (fifteen d)
  row (15 , _) (10 , _) = (cyclic 16 ⊞ cyclic 2) ⊞ cyclic 3 ⊞ cyclic 5 , λ d → StemFifteen.twenty-seven-twelve (fifteen d)
  row (15 , _) (11 , _) = (cyclic 32 ⊞ cyclic 2) ⊞ cyclic 3 ⊞ cyclic 5 , λ d → StemFifteen.twenty-eight-thirteen (fifteen d)
  row (15 , _) (12 , _) = (cyclic 32 ⊞ cyclic 2) ⊞ cyclic 3 ⊞ cyclic 5 , λ d → StemFifteen.twenty-nine-fourteen (fifteen d)
  row (15 , _) (13 , _) = (cyclic 32 ⊞ cyclic 2) ⊞ cyclic 3 ⊞ cyclic 5 , λ d → StemFifteen.thirty-fifteen (fifteen d)
  row (15 , _) (14 , _) = free ⊞ (cyclic 32 ⊞ cyclic 2) ⊞ cyclic 3 ⊞ cyclic 5 , λ d → StemFifteen.thirty-one-sixteen (fifteen d)
  row (15 , _) (15 , ())

  row (16 , _) (0 , _) = cyclic 2 ⊞ cyclic 3 ⊞ cyclic 5 , λ d → StemSixteen.eighteen-two (sixteen d)
  row (16 , _) (1 , _) = klein ⊞ cyclic 3 , λ d → StemSixteen.nineteen-three (sixteen d)
  row (16 , _) (2 , _) = (cyclic 3 ⊞ cyclic 2) ⊞ klein ⊞ cyclic 3 , λ d → StemSixteen.twenty-four (sixteen d)
  row (16 , _) (3 , _) = klein , λ d → StemSixteen.twenty-one-five (sixteen d)
  row (16 , _) (4 , _) = cyclic 504 ⊞ klein , λ d → StemSixteen.twenty-two-six (sixteen d)
  row (16 , _) (5 , _) = fourth , λ d → StemSixteen.twenty-three-seven (sixteen d)
  row (16 , _) (6 , _) = cube ⊞ fourth , λ d → StemSixteen.twenty-four-eight (sixteen d)
  row (16 , _) (7 , _) = (klein ⊞ cyclic 2) ⊞ cyclic 2 , λ d → StemSixteen.twenty-five-nine (sixteen d)
  row (16 , _) (8 , _) = cyclic 240 ⊞ cyclic 2 , λ d → StemSixteen.twenty-six-ten (sixteen d)
  row (16 , _) (9 , _) = cyclic 2 , λ d → StemSixteen.twenty-seven-eleven (sixteen d)
  row (16 , _) (10 , _) = cyclic 2 , λ d → StemSixteen.twenty-eight-twelve (sixteen d)
  row (16 , _) (11 , _) = cyclic 2 , λ d → StemSixteen.twenty-nine-thirteen (sixteen d)
  row (16 , _) (12 , _) = cyclic 2 ⊞ cyclic 24 , λ d → StemSixteen.thirty-fourteen (sixteen d)
  row (16 , _) (13 , _) = cube , λ d → StemSixteen.thirty-one-fifteen (sixteen d)
  row (16 , _) (14 , _) = cube ⊞ cyclic 2 , λ d → StemSixteen.thirty-two-sixteen (sixteen d)
  row (16 , _) (15 , _) = cube , λ d → StemSixteen.thirty-three-seventeen (sixteen d)
  row (16 , _) (16 , ())

  row (17 , _) (0 , _) = klein ⊞ cyclic 3 , λ d → StemSeventeen.nineteen-two (seventeen d)
  row (17 , _) (1 , _) = (cyclic 4 ⊞ klein) ⊞ cyclic 3 , λ d → StemSeventeen.twenty-three (seventeen d)
  row (17 , _) (2 , _) = ((cyclic 8 ⊞ cyclic 4) ⊞ cyclic 3) ⊞ (cyclic 4 ⊞ klein) ⊞ cyclic 3 , λ d → StemSeventeen.twenty-one-four (seventeen d)
  row (17 , _) (3 , _) = cyclic 4 ⊞ klein , λ d → StemSeventeen.twenty-two-five (seventeen d)
  row (17 , _) (4 , _) = fourth , λ d → StemSeventeen.twenty-three-six (seventeen d)
  row (17 , _) (5 , _) = fourth , λ d → StemSeventeen.twenty-four-seven (seventeen d)
  row (17 , _) (6 , _) = cyclic 6 ⊞ fourth , λ d → StemSeventeen.twenty-five-eight (seventeen d)
  row (17 , _) (7 , _) = fourth , λ d → StemSeventeen.twenty-six-nine (seventeen d)
  row (17 , _) (8 , _) = cube , λ d → StemSeventeen.twenty-seven-ten (seventeen d)
  row (17 , _) (9 , _) = cube , λ d → StemSeventeen.twenty-eight-eleven (seventeen d)
  row (17 , _) (10 , _) = fourth , λ d → StemSeventeen.twenty-nine-twelve (seventeen d)
  row (17 , _) (11 , _) = fourth , λ d → StemSeventeen.thirty-thirteen (seventeen d)
  row (17 , _) (12 , _) = fourth , λ d → StemSeventeen.thirty-one-fourteen (seventeen d)
  row (17 , _) (13 , _) = cyclic 2 ⊞ fourth , λ d → StemSeventeen.thirty-two-fifteen (seventeen d)
  row (17 , _) (14 , _) = cyclic 2 ⊞ cyclic 2 ⊞ fourth , λ d → StemSeventeen.thirty-three-sixteen (seventeen d)
  row (17 , _) (15 , _) = cyclic 2 ⊞ fourth , λ d → StemSeventeen.thirty-four-seventeen (seventeen d)
  row (17 , _) (16 , _) = free ⊞ fourth , λ d → StemSeventeen.thirty-five-eighteen (seventeen d)
  row (17 , _) (17 , ())
  row (18 , _) (0 , _) = (cyclic 4 ⊞ klein) ⊞ cyclic 3 , λ d → StemEighteen.twenty-two (eighteen d)
  row (18 , _) (1 , _) = (cyclic 4 ⊞ klein) ⊞ cyclic 3 , λ d → StemEighteen.twenty-one-three (eighteen d)
  row (18 , _) (2 , _) = (klein ⊞ (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 3 ⊞ cyclic 5) ⊞ (cyclic 4 ⊞ klein) ⊞ cyclic 3 , λ d → StemEighteen.twenty-two-four (eighteen d)
  row (18 , _) (3 , _) = (cyclic 8 ⊞ klein) ⊞ cyclic 3 , λ d → StemEighteen.twenty-three-five (eighteen d)
  row (18 , _) (4 , _) = (cyclic 8 ⊞ klein) ⊞ cyclic 3 ⊞ cyclic 3 , λ d → StemEighteen.twenty-four-six (eighteen d)
  row (18 , _) (5 , _) = (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 3 , λ d → StemEighteen.twenty-five-seven (eighteen d)
  row (18 , _) (6 , _) = cyclic 504 ⊞ (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 3 , λ d → StemEighteen.twenty-six-eight (eighteen d)
  row (18 , _) (7 , _) = (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 3 , λ d → StemEighteen.twenty-seven-nine (eighteen d)
  row (18 , _) (8 , _) = ((cyclic 2 ⊞ cyclic 8) ⊞ cyclic 2) ⊞ cyclic 3 , λ d → StemEighteen.twenty-eight-ten (eighteen d)
  row (18 , _) (9 , _) = cyclic 2 ⊞ cyclic 4 ⊞ cyclic 8 , λ d → StemEighteen.twenty-nine-eleven (eighteen d)
  row (18 , _) (10 , _) = (cyclic 2 ⊞ cyclic 4 ⊞ cyclic 4 ⊞ cyclic 32) ⊞ cyclic 15 , λ d → StemEighteen.thirty-twelve (eighteen d)
  row (18 , _) (11 , _) = cyclic 8 ⊞ cyclic 8 ⊞ cyclic 2 , λ d → StemEighteen.thirty-one-thirteen (eighteen d)
  row (18 , _) (12 , _) = cyclic 8 ⊞ cyclic 8 ⊞ cyclic 2 , λ d → StemEighteen.thirty-two-fourteen (eighteen d)
  row (18 , _) (13 , _) = cyclic 8 ⊞ cyclic 8 ⊞ cyclic 2 , λ d → StemEighteen.thirty-three-fifteen (eighteen d)
  row (18 , _) (14 , _) = (cyclic 8 ⊞ cyclic 8 ⊞ cyclic 2) ⊞ cyclic 24 , λ d → StemEighteen.thirty-four-sixteen (eighteen d)
  row (18 , _) (15 , _) = cyclic 8 ⊞ cyclic 8 ⊞ cyclic 2 , λ d → StemEighteen.thirty-five-seventeen (eighteen d)
  row (18 , _) (16 , _) = cyclic 4 ⊞ cyclic 8 ⊞ cyclic 2 , λ d → StemEighteen.thirty-six-eighteen (eighteen d)
  row (18 , _) (17 , _) = cyclic 2 ⊞ cyclic 8 ⊞ cyclic 2 , λ d → StemEighteen.thirty-seven-nineteen (eighteen d)
  row (18 , _) (18 , ())
  row (19 , _) (0 , _) = (cyclic 4 ⊞ klein) ⊞ cyclic 3 , λ d → StemNineteen.twenty-one-two (nineteen d)
  row (19 , _) (1 , _) = (cyclic 2 ⊞ cyclic 4) ⊞ cyclic 11 ⊞ cyclic 3 , λ d → StemNineteen.twenty-two-three (nineteen d)
  row (19 , _) (2 , _) = fourth ⊞ (cyclic 2 ⊞ cyclic 4) ⊞ cyclic 11 ⊞ cyclic 3 , λ d → StemNineteen.twenty-three-four (nineteen d)
  row (19 , _) (3 , _) = (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 11 ⊞ cyclic 3 , λ d → StemNineteen.twenty-four-five (nineteen d)
  row (19 , _) (4 , _) = (cyclic 32 ⊞ cyclic 8) ⊞ cyclic 11 ⊞ cyclic 3 , λ d → StemNineteen.twenty-five-six (nineteen d)
  row (19 , _) (5 , _) = (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 11 ⊞ cyclic 3 , λ d → StemNineteen.twenty-six-seven (nineteen d)
  row (19 , _) (6 , _) = (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 11 ⊞ cyclic 3 , λ d → StemNineteen.twenty-seven-eight (nineteen d)
  row (19 , _) (7 , _) = (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 11 ⊞ cyclic 3 , λ d → StemNineteen.twenty-eight-nine (nineteen d)
  row (19 , _) (8 , _) = (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 11 ⊞ cyclic 3 ⊞ cyclic 3 , λ d → StemNineteen.twenty-nine-ten (nineteen d)
  row (19 , _) (9 , _) = klein ⊞ (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 11 ⊞ cyclic 3 , λ d → StemNineteen.thirty-eleven (nineteen d)
  row (19 , _) (10 , _) = (klein ⊞ (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 11 ⊞ cyclic 3) ⊞ klein , λ d → StemNineteen.thirty-one-twelve (nineteen d)
  row (19 , _) (11 , _) = klein ⊞ (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 11 ⊞ cyclic 3 , λ d → StemNineteen.thirty-two-thirteen (nineteen d)
  row (19 , _) (12 , _) = cyclic 4 ⊞ (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 11 ⊞ cyclic 3 , λ d → StemNineteen.thirty-three-fourteen (nineteen d)
  row (19 , _) (13 , _) = cyclic 2 ⊞ (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 11 ⊞ cyclic 3 , λ d → StemNineteen.thirty-four-fifteen (nineteen d)
  row (19 , _) (14 , _) = cyclic 2 ⊞ (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 11 ⊞ cyclic 3 , λ d → StemNineteen.thirty-five-sixteen (nineteen d)
  row (19 , _) (15 , _) = cyclic 2 ⊞ (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 11 ⊞ cyclic 3 , λ d → StemNineteen.thirty-six-seventeen (nineteen d)
  row (19 , _) (16 , _) = (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 11 ⊞ cyclic 3 , λ d → StemNineteen.thirty-seven-eighteen (nineteen d)
  row (19 , _) (17 , _) = (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 11 ⊞ cyclic 3 , λ d → StemNineteen.thirty-eight-nineteen (nineteen d)
  row (19 , _) (18 , _) = free ⊞ (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 11 ⊞ cyclic 3 , λ d → StemNineteen.thirty-nine-twenty (nineteen d)
  row (19 , _) (19 , ())
  row (20 , _) (0 , _) = (cyclic 2 ⊞ cyclic 4) ⊞ cyclic 11 ⊞ cyclic 3 , λ d → StemTwenty.twenty-two-two (twenty d)
  row (20 , _) (1 , _) = klein , λ d → StemTwenty.twenty-three-three (twenty d)
  row (20 , _) (2 , _) = fourth ⊞ klein , λ d → StemTwenty.twenty-four-four (twenty d)
  row (20 , _) (3 , _) = cube ⊞ cyclic 3 , λ d → StemTwenty.twenty-five-five (twenty d)
  row (20 , _) (4 , _) = (cyclic 32 ⊞ cyclic 4) ⊞ cyclic 5 ⊞ cyclic 3 ⊞ cyclic 3 , λ d → StemTwenty.twenty-six-six (twenty d)
  row (20 , _) (5 , _) = cyclic 24 , λ d → StemTwenty.twenty-seven-seven (twenty d)
  row (20 , _) (6 , _) = cyclic 24 ⊞ cyclic 3 , λ d → StemTwenty.twenty-eight-eight (twenty d)
  row (20 , _) (7 , _) = cyclic 24 , λ d → StemTwenty.twenty-nine-nine (twenty d)
  row (20 , _) (8 , _) = cyclic 24 ⊞ cyclic 504 , λ d → StemTwenty.thirty-ten (twenty d)
  row (20 , _) (9 , _) = klein ⊞ cyclic 24 , λ d → StemTwenty.thirty-one-eleven (twenty d)
  row (20 , _) (10 , _) = (klein ⊞ cyclic 24) ⊞ cube , λ d → StemTwenty.thirty-two-twelve (twenty d)
  row (20 , _) (11 , _) = (klein ⊞ cyclic 2) ⊞ cyclic 24 , λ d → StemTwenty.thirty-three-thirteen (twenty d)
  row (20 , _) (12 , _) = (cyclic 16 ⊞ cyclic 8) ⊞ cyclic 5 ⊞ cyclic 3 ⊞ cyclic 3 , λ d → StemTwenty.thirty-four-fourteen (twenty d)
  row (20 , _) (13 , _) = cyclic 24 , λ d → StemTwenty.thirty-five-fifteen (twenty d)
  row (20 , _) (14 , _) = cyclic 24 , λ d → StemTwenty.thirty-six-sixteen (twenty d)
  row (20 , _) (15 , _) = cyclic 24 , λ d → StemTwenty.thirty-seven-seventeen (twenty d)
  row (20 , _) (16 , _) = cyclic 12 ⊞ cyclic 24 , λ d → StemTwenty.thirty-eight-eighteen (twenty d)
  row (20 , _) (17 , _) = cyclic 2 ⊞ cyclic 24 , λ d → StemTwenty.thirty-nine-nineteen (twenty d)
  row (20 , _) (18 , _) = (cyclic 2 ⊞ cyclic 24) ⊞ cyclic 2 , λ d → StemTwenty.forty-twenty (twenty d)
  row (20 , _) (19 , _) = cyclic 2 ⊞ cyclic 24 , λ d → StemTwenty.forty-one-twenty-one (twenty d)
  row (20 , _) (20 , ())
  row (suc 20 , ()) _

  entry : (s : Fin 21) (m : ℕ) → Entry s m
  entry s (suc i) = table (fst s) (λ j → Entry s (suc j)) (row s) (tail s) i
  entry (0 , _) 0 = free , λ d → invGroupEquiv (U.diagonal (unstable d) 0)
  entry (suc j , p) 0 = trivial , λ d →
    zeroGroup {G = SphereGroup (suc j , p) 0} (U.circle (unstable d) j)

-- Both bounds are implicit for concrete numbers.
lookup : (s n : ℕ) → ⦃ p : s <ᵗ 21 ⦄ → ⦃ q : NonZero n ⦄ → AbelianCode
lookup s 0 ⦃ p ⦄ ⦃ () ⦄
lookup s (suc m) ⦃ p ⦄ = fst (entry (s , p) m)

stableCode : Fin 21 → AbelianCode
stableCode s = fst (stableEntry s)

stableRange : (s : Fin 21) (k : ℕ) →
  lookup (fst s) (2 + (fst s + k)) ⦃ snd s ⦄ ≡ stableCode s
stableRange s k = cong fst
  (table-tail (fst s) (λ j → Entry s (suc j)) (row s) (tail s) k)

module From (d : Diagonals) where
  certificate : (s : Fin 21) (m : ℕ) →
    GroupEquiv ⟦ lookup (fst s) (suc m) ⦃ snd s ⦄ ⟧ (SphereGroup s m)
  certificate s m = snd (entry s m) d

  classify : (s : Fin 21) (m : ℕ) → Classified (SphereGroup s m)
  classify s m = fst (entry s m) , certificate s m

  stable : (s : Fin 21) (k : ℕ) → GroupEquiv ⟦ stableCode s ⟧ (Stable (fst s) k)
  stable s k = snd (stableEntry s) d k

  -- Use the same literal indices as lookup. The positivity proof rules
  -- out S⁰, and π'Gr counts from the first homotopy group.
  sphereEquiv : (s n : ℕ) → ⦃ p : s <ᵗ 21 ⦄ → ⦃ q : NonZero n ⦄ →
    GroupEquiv ⟦ lookup s n ⟧ (π'Gr (predℕ (n + s)) (S₊∙ n))
  sphereEquiv s 0 ⦃ p ⦄ ⦃ () ⦄
  sphereEquiv s (suc m) ⦃ p ⦄ = certificate (s , p) m

  stableEquiv : (s : ℕ) → ⦃ p : s <ᵗ 21 ⦄ → (k : ℕ) →
    GroupEquiv ⟦ stableCode (s , p) ⟧ (Stable s k)
  stableEquiv s ⦃ p ⦄ = stable (s , p)

-- Examples compute with no proof imports.
π₁S¹ : lookup 0 1 ≡ free
π₁S¹ = refl

π₆S² : lookup 4 2 ≡ cyclic 12
π₆S² = refl

π₁₉S⁷ : lookup 12 7 ≡ trivial
π₁₉S⁷ = refl

π₂₁S⁷ : lookup 14 7 ≡ (cyclic 8 ⊞ cyclic 4) ⊞ cyclic 3
π₂₁S⁷ = refl

π₂₃S⁹ : lookup 14 9 ≡ cyclic 16 ⊞ cyclic 4
π₂₃S⁹ = refl

π₃₁S¹⁶ : lookup 15 16 ≡ free ⊞ (cyclic 32 ⊞ cyclic 2) ⊞ cyclic 3 ⊞ cyclic 5
π₃₁S¹⁶ = refl

fifteenth : (k : ℕ) → lookup 15 (17 + k) ≡ (cyclic 32 ⊞ cyclic 2) ⊞ cyclic 3 ⊞ cyclic 5
fifteenth k = refl

π₂₀S³ : lookup 17 3 ≡ (cyclic 4 ⊞ klein) ⊞ cyclic 3
π₂₀S³ = refl

seventeenth : (k : ℕ) → lookup 17 (19 + k) ≡ fourth
seventeenth k = refl

π₃₀S¹² : lookup 18 12 ≡ (cyclic 2 ⊞ cyclic 4 ⊞ cyclic 4 ⊞ cyclic 32) ⊞ cyclic 15
π₃₀S¹² = refl

nineteenth : (k : ℕ) → lookup 19 (21 + k) ≡ (cyclic 8 ⊞ cyclic 2) ⊞ cyclic 11 ⊞ cyclic 3
nineteenth k = refl

π₃₂S¹² : lookup 20 12 ≡ (klein ⊞ cyclic 24) ⊞ cube
π₃₂S¹² = refl

twentieth : (k : ℕ) → lookup 20 (22 + k) ≡ cyclic 24
twentieth k = refl
