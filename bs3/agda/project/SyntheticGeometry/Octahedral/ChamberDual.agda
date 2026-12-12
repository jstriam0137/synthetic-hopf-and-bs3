{-# OPTIONS --safe --cubical --guardedness #-}

module SyntheticGeometry.Octahedral.ChamberDual where

-- Exact FlagParity tree and sign table. All 47 × 48 × 3 incidence
-- comparisons below are reduced by the safe native checker.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool; true; false; not; Bool≡; _and_; _or_)
open import Cubical.Data.Sigma
open import Cubical.Data.Nat using (ℕ)
import Cubical.Data.Vec.Base as V
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.FinSet.Base using (isFinSet)
open import Cubical.Relation.Nullary using (Discrete; EquivPresDiscrete)
import Cubical.Data.Fin.Recursive as RecursiveFin
import Cubical.HITs.PropositionalTruncation as PT
import SyntheticGeometry.Octahedral.NumericPresentation as N
import SyntheticGeometry.BS3.Octahedral.NumericDiskLabels as D
import SyntheticGeometry.BS3.Octahedral.FiniteCheck as FC
import SyntheticGeometry.BS3.Octahedral.BooleanReflection as BR
import SyntheticGeometry.Cellular.ChamberSlides as S
open N using (Triangle; Edge)

private
  -- The vector length fixes the finite index before any lookup is checked.
  table-at : {ℓ : Level} {A : Type ℓ} {n : ℕ}
    → V.Vec A n → FC.Fin n → A
  table-at V.[] ()
  table-at (x V.∷ xs) FC.fzero = x
  table-at (x V.∷ xs) (FC.fsuc i) = table-at xs i

triangle-index : Triangle → FC.Fin 48
triangle-index N.T-t00001 = FC.literal 47 0
triangle-index N.T-t00002 = FC.literal 47 1
triangle-index N.T-t00010 = FC.literal 47 2
triangle-index N.T-t00012 = FC.literal 47 3
triangle-index N.T-t00020 = FC.literal 47 4
triangle-index N.T-t00021 = FC.literal 47 5
triangle-index N.T-t10001 = FC.literal 47 6
triangle-index N.T-t10002 = FC.literal 47 7
triangle-index N.T-t10010 = FC.literal 47 8
triangle-index N.T-t10012 = FC.literal 47 9
triangle-index N.T-t10020 = FC.literal 47 10
triangle-index N.T-t10021 = FC.literal 47 11
triangle-index N.T-t01001 = FC.literal 47 12
triangle-index N.T-t01002 = FC.literal 47 13
triangle-index N.T-t01010 = FC.literal 47 14
triangle-index N.T-t01012 = FC.literal 47 15
triangle-index N.T-t01020 = FC.literal 47 16
triangle-index N.T-t01021 = FC.literal 47 17
triangle-index N.T-t11001 = FC.literal 47 18
triangle-index N.T-t11002 = FC.literal 47 19
triangle-index N.T-t11010 = FC.literal 47 20
triangle-index N.T-t11012 = FC.literal 47 21
triangle-index N.T-t11020 = FC.literal 47 22
triangle-index N.T-t11021 = FC.literal 47 23
triangle-index N.T-t00101 = FC.literal 47 24
triangle-index N.T-t00102 = FC.literal 47 25
triangle-index N.T-t00110 = FC.literal 47 26
triangle-index N.T-t00112 = FC.literal 47 27
triangle-index N.T-t00120 = FC.literal 47 28
triangle-index N.T-t00121 = FC.literal 47 29
triangle-index N.T-t10101 = FC.literal 47 30
triangle-index N.T-t10102 = FC.literal 47 31
triangle-index N.T-t10110 = FC.literal 47 32
triangle-index N.T-t10112 = FC.literal 47 33
triangle-index N.T-t10120 = FC.literal 47 34
triangle-index N.T-t10121 = FC.literal 47 35
triangle-index N.T-t01101 = FC.literal 47 36
triangle-index N.T-t01102 = FC.literal 47 37
triangle-index N.T-t01110 = FC.literal 47 38
triangle-index N.T-t01112 = FC.literal 47 39
triangle-index N.T-t01120 = FC.literal 47 40
triangle-index N.T-t01121 = FC.literal 47 41
triangle-index N.T-t11101 = FC.literal 47 42
triangle-index N.T-t11102 = FC.literal 47 43
triangle-index N.T-t11110 = FC.literal 47 44
triangle-index N.T-t11112 = FC.literal 47 45
triangle-index N.T-t11120 = FC.literal 47 46
triangle-index N.T-t11121 = FC.literal 47 47

triangle-at : FC.Fin 48 → Triangle
triangle-at = table-at (
  N.T-t00001 V.∷ N.T-t00002 V.∷ N.T-t00010 V.∷
  N.T-t00012 V.∷ N.T-t00020 V.∷ N.T-t00021 V.∷
  N.T-t10001 V.∷ N.T-t10002 V.∷ N.T-t10010 V.∷
  N.T-t10012 V.∷ N.T-t10020 V.∷ N.T-t10021 V.∷
  N.T-t01001 V.∷ N.T-t01002 V.∷ N.T-t01010 V.∷
  N.T-t01012 V.∷ N.T-t01020 V.∷ N.T-t01021 V.∷
  N.T-t11001 V.∷ N.T-t11002 V.∷ N.T-t11010 V.∷
  N.T-t11012 V.∷ N.T-t11020 V.∷ N.T-t11021 V.∷
  N.T-t00101 V.∷ N.T-t00102 V.∷ N.T-t00110 V.∷
  N.T-t00112 V.∷ N.T-t00120 V.∷ N.T-t00121 V.∷
  N.T-t10101 V.∷ N.T-t10102 V.∷ N.T-t10110 V.∷
  N.T-t10112 V.∷ N.T-t10120 V.∷ N.T-t10121 V.∷
  N.T-t01101 V.∷ N.T-t01102 V.∷ N.T-t01110 V.∷
  N.T-t01112 V.∷ N.T-t01120 V.∷ N.T-t01121 V.∷
  N.T-t11101 V.∷ N.T-t11102 V.∷ N.T-t11110 V.∷
  N.T-t11112 V.∷ N.T-t11120 V.∷ N.T-t11121 V.∷
  V.[])

triangle-back : (t : Triangle) → triangle-at (triangle-index t) ≡ t
triangle-back N.T-t00001 = refl
triangle-back N.T-t00002 = refl
triangle-back N.T-t00010 = refl
triangle-back N.T-t00012 = refl
triangle-back N.T-t00020 = refl
triangle-back N.T-t00021 = refl
triangle-back N.T-t10001 = refl
triangle-back N.T-t10002 = refl
triangle-back N.T-t10010 = refl
triangle-back N.T-t10012 = refl
triangle-back N.T-t10020 = refl
triangle-back N.T-t10021 = refl
triangle-back N.T-t01001 = refl
triangle-back N.T-t01002 = refl
triangle-back N.T-t01010 = refl
triangle-back N.T-t01012 = refl
triangle-back N.T-t01020 = refl
triangle-back N.T-t01021 = refl
triangle-back N.T-t11001 = refl
triangle-back N.T-t11002 = refl
triangle-back N.T-t11010 = refl
triangle-back N.T-t11012 = refl
triangle-back N.T-t11020 = refl
triangle-back N.T-t11021 = refl
triangle-back N.T-t00101 = refl
triangle-back N.T-t00102 = refl
triangle-back N.T-t00110 = refl
triangle-back N.T-t00112 = refl
triangle-back N.T-t00120 = refl
triangle-back N.T-t00121 = refl
triangle-back N.T-t10101 = refl
triangle-back N.T-t10102 = refl
triangle-back N.T-t10110 = refl
triangle-back N.T-t10112 = refl
triangle-back N.T-t10120 = refl
triangle-back N.T-t10121 = refl
triangle-back N.T-t01101 = refl
triangle-back N.T-t01102 = refl
triangle-back N.T-t01110 = refl
triangle-back N.T-t01112 = refl
triangle-back N.T-t01120 = refl
triangle-back N.T-t01121 = refl
triangle-back N.T-t11101 = refl
triangle-back N.T-t11102 = refl
triangle-back N.T-t11110 = refl
triangle-back N.T-t11112 = refl
triangle-back N.T-t11120 = refl
triangle-back N.T-t11121 = refl

triangle-forward : (i : FC.Fin 48) → triangle-index (triangle-at i) ≡ i
triangle-forward = BR.check-equality (BR.fin-exhaustion 48)
  (FC.eq-fin 48) (FC.eq-fin-sound 48)
  (λ i → triangle-index (triangle-at i)) (λ i → i) refl

triangle-equiv : Triangle ≃ FC.Fin 48
triangle-equiv = isoToEquiv (iso triangle-index triangle-at triangle-forward triangle-back)

triangle-discrete : Discrete Triangle
triangle-discrete = EquivPresDiscrete (invEquiv triangle-equiv) RecursiveFin.discreteFin

triangle-exhaustion : BR.Exhaustion Triangle
BR.Exhaustion.all triangle-exhaustion p = FC.all-fin 48 (λ i → p (triangle-at i))
BR.Exhaustion.sound triangle-exhaustion p h t =
  sym (cong p (triangle-back t)) ∙ FC.all-fin-sound 48 (λ i → p (triangle-at i)) h (triangle-index t)

same-face : Triangle → Triangle → Bool
same-face a b = FC.eq-fin 48 (triangle-index a) (triangle-index b)
same-face-sound : (a b : Triangle) → same-face a b ≡ true → a ≡ b
same-face-sound a b p = sym (triangle-back a)
  ∙ cong triangle-at (FC.eq-fin-sound 48 (triangle-index a) (triangle-index b) p) ∙ triangle-back b

same-edge : Edge → Edge → Bool
same-edge N.E-a0001 N.E-a0001 = true
same-edge N.E-a0002 N.E-a0002 = true
same-edge N.E-a0011 N.E-a0011 = true
same-edge N.E-a0012 N.E-a0012 = true
same-edge N.E-a0101 N.E-a0101 = true
same-edge N.E-a0102 N.E-a0102 = true
same-edge N.E-a0111 N.E-a0111 = true
same-edge N.E-a0112 N.E-a0112 = true
same-edge N.E-a1000 N.E-a1000 = true
same-edge N.E-a1002 N.E-a1002 = true
same-edge N.E-a1010 N.E-a1010 = true
same-edge N.E-a1012 N.E-a1012 = true
same-edge N.E-a1100 N.E-a1100 = true
same-edge N.E-a1102 N.E-a1102 = true
same-edge N.E-a1110 N.E-a1110 = true
same-edge N.E-a1112 N.E-a1112 = true
same-edge N.E-a2000 N.E-a2000 = true
same-edge N.E-a2001 N.E-a2001 = true
same-edge N.E-a2010 N.E-a2010 = true
same-edge N.E-a2011 N.E-a2011 = true
same-edge N.E-a2100 N.E-a2100 = true
same-edge N.E-a2101 N.E-a2101 = true
same-edge N.E-a2110 N.E-a2110 = true
same-edge N.E-a2111 N.E-a2111 = true
same-edge N.E-b0000 N.E-b0000 = true
same-edge N.E-c0000 N.E-c0000 = true
same-edge N.E-b0001 N.E-b0001 = true
same-edge N.E-c0001 N.E-c0001 = true
same-edge N.E-b0002 N.E-b0002 = true
same-edge N.E-c0002 N.E-c0002 = true
same-edge N.E-b1000 N.E-b1000 = true
same-edge N.E-c1000 N.E-c1000 = true
same-edge N.E-b1001 N.E-b1001 = true
same-edge N.E-c1001 N.E-c1001 = true
same-edge N.E-b1002 N.E-b1002 = true
same-edge N.E-c1002 N.E-c1002 = true
same-edge N.E-b0100 N.E-b0100 = true
same-edge N.E-c0100 N.E-c0100 = true
same-edge N.E-b0101 N.E-b0101 = true
same-edge N.E-c0101 N.E-c0101 = true
same-edge N.E-b0102 N.E-b0102 = true
same-edge N.E-c0102 N.E-c0102 = true
same-edge N.E-b1100 N.E-b1100 = true
same-edge N.E-c1100 N.E-c1100 = true
same-edge N.E-b1101 N.E-b1101 = true
same-edge N.E-c1101 N.E-c1101 = true
same-edge N.E-b1102 N.E-b1102 = true
same-edge N.E-c1102 N.E-c1102 = true
same-edge N.E-b0010 N.E-b0010 = true
same-edge N.E-c0010 N.E-c0010 = true
same-edge N.E-b0011 N.E-b0011 = true
same-edge N.E-c0011 N.E-c0011 = true
same-edge N.E-b0012 N.E-b0012 = true
same-edge N.E-c0012 N.E-c0012 = true
same-edge N.E-b1010 N.E-b1010 = true
same-edge N.E-c1010 N.E-c1010 = true
same-edge N.E-b1011 N.E-b1011 = true
same-edge N.E-c1011 N.E-c1011 = true
same-edge N.E-b1012 N.E-b1012 = true
same-edge N.E-c1012 N.E-c1012 = true
same-edge N.E-b0110 N.E-b0110 = true
same-edge N.E-c0110 N.E-c0110 = true
same-edge N.E-b0111 N.E-b0111 = true
same-edge N.E-c0111 N.E-c0111 = true
same-edge N.E-b0112 N.E-b0112 = true
same-edge N.E-c0112 N.E-c0112 = true
same-edge N.E-b1110 N.E-b1110 = true
same-edge N.E-c1110 N.E-c1110 = true
same-edge N.E-b1111 N.E-b1111 = true
same-edge N.E-c1111 N.E-c1111 = true
same-edge N.E-b1112 N.E-b1112 = true
same-edge N.E-c1112 N.E-c1112 = true
same-edge _ _ = false

edge-self : (e : Edge) → same-edge e e ≡ true
edge-self N.E-a0001 = refl
edge-self N.E-a0002 = refl
edge-self N.E-a0011 = refl
edge-self N.E-a0012 = refl
edge-self N.E-a0101 = refl
edge-self N.E-a0102 = refl
edge-self N.E-a0111 = refl
edge-self N.E-a0112 = refl
edge-self N.E-a1000 = refl
edge-self N.E-a1002 = refl
edge-self N.E-a1010 = refl
edge-self N.E-a1012 = refl
edge-self N.E-a1100 = refl
edge-self N.E-a1102 = refl
edge-self N.E-a1110 = refl
edge-self N.E-a1112 = refl
edge-self N.E-a2000 = refl
edge-self N.E-a2001 = refl
edge-self N.E-a2010 = refl
edge-self N.E-a2011 = refl
edge-self N.E-a2100 = refl
edge-self N.E-a2101 = refl
edge-self N.E-a2110 = refl
edge-self N.E-a2111 = refl
edge-self N.E-b0000 = refl
edge-self N.E-c0000 = refl
edge-self N.E-b0001 = refl
edge-self N.E-c0001 = refl
edge-self N.E-b0002 = refl
edge-self N.E-c0002 = refl
edge-self N.E-b1000 = refl
edge-self N.E-c1000 = refl
edge-self N.E-b1001 = refl
edge-self N.E-c1001 = refl
edge-self N.E-b1002 = refl
edge-self N.E-c1002 = refl
edge-self N.E-b0100 = refl
edge-self N.E-c0100 = refl
edge-self N.E-b0101 = refl
edge-self N.E-c0101 = refl
edge-self N.E-b0102 = refl
edge-self N.E-c0102 = refl
edge-self N.E-b1100 = refl
edge-self N.E-c1100 = refl
edge-self N.E-b1101 = refl
edge-self N.E-c1101 = refl
edge-self N.E-b1102 = refl
edge-self N.E-c1102 = refl
edge-self N.E-b0010 = refl
edge-self N.E-c0010 = refl
edge-self N.E-b0011 = refl
edge-self N.E-c0011 = refl
edge-self N.E-b0012 = refl
edge-self N.E-c0012 = refl
edge-self N.E-b1010 = refl
edge-self N.E-c1010 = refl
edge-self N.E-b1011 = refl
edge-self N.E-c1011 = refl
edge-self N.E-b1012 = refl
edge-self N.E-c1012 = refl
edge-self N.E-b0110 = refl
edge-self N.E-c0110 = refl
edge-self N.E-b0111 = refl
edge-self N.E-c0111 = refl
edge-self N.E-b0112 = refl
edge-self N.E-c0112 = refl
edge-self N.E-b1110 = refl
edge-self N.E-c1110 = refl
edge-self N.E-b1111 = refl
edge-self N.E-c1111 = refl
edge-self N.E-b1112 = refl
edge-self N.E-c1112 = refl

edge-index : Edge → FC.Fin 72
edge-index N.E-a0001 = FC.literal 71 0
edge-index N.E-a0002 = FC.literal 71 1
edge-index N.E-a0011 = FC.literal 71 2
edge-index N.E-a0012 = FC.literal 71 3
edge-index N.E-a0101 = FC.literal 71 4
edge-index N.E-a0102 = FC.literal 71 5
edge-index N.E-a0111 = FC.literal 71 6
edge-index N.E-a0112 = FC.literal 71 7
edge-index N.E-a1000 = FC.literal 71 8
edge-index N.E-a1002 = FC.literal 71 9
edge-index N.E-a1010 = FC.literal 71 10
edge-index N.E-a1012 = FC.literal 71 11
edge-index N.E-a1100 = FC.literal 71 12
edge-index N.E-a1102 = FC.literal 71 13
edge-index N.E-a1110 = FC.literal 71 14
edge-index N.E-a1112 = FC.literal 71 15
edge-index N.E-a2000 = FC.literal 71 16
edge-index N.E-a2001 = FC.literal 71 17
edge-index N.E-a2010 = FC.literal 71 18
edge-index N.E-a2011 = FC.literal 71 19
edge-index N.E-a2100 = FC.literal 71 20
edge-index N.E-a2101 = FC.literal 71 21
edge-index N.E-a2110 = FC.literal 71 22
edge-index N.E-a2111 = FC.literal 71 23
edge-index N.E-b0000 = FC.literal 71 24
edge-index N.E-c0000 = FC.literal 71 25
edge-index N.E-b0001 = FC.literal 71 26
edge-index N.E-c0001 = FC.literal 71 27
edge-index N.E-b0002 = FC.literal 71 28
edge-index N.E-c0002 = FC.literal 71 29
edge-index N.E-b1000 = FC.literal 71 30
edge-index N.E-c1000 = FC.literal 71 31
edge-index N.E-b1001 = FC.literal 71 32
edge-index N.E-c1001 = FC.literal 71 33
edge-index N.E-b1002 = FC.literal 71 34
edge-index N.E-c1002 = FC.literal 71 35
edge-index N.E-b0100 = FC.literal 71 36
edge-index N.E-c0100 = FC.literal 71 37
edge-index N.E-b0101 = FC.literal 71 38
edge-index N.E-c0101 = FC.literal 71 39
edge-index N.E-b0102 = FC.literal 71 40
edge-index N.E-c0102 = FC.literal 71 41
edge-index N.E-b1100 = FC.literal 71 42
edge-index N.E-c1100 = FC.literal 71 43
edge-index N.E-b1101 = FC.literal 71 44
edge-index N.E-c1101 = FC.literal 71 45
edge-index N.E-b1102 = FC.literal 71 46
edge-index N.E-c1102 = FC.literal 71 47
edge-index N.E-b0010 = FC.literal 71 48
edge-index N.E-c0010 = FC.literal 71 49
edge-index N.E-b0011 = FC.literal 71 50
edge-index N.E-c0011 = FC.literal 71 51
edge-index N.E-b0012 = FC.literal 71 52
edge-index N.E-c0012 = FC.literal 71 53
edge-index N.E-b1010 = FC.literal 71 54
edge-index N.E-c1010 = FC.literal 71 55
edge-index N.E-b1011 = FC.literal 71 56
edge-index N.E-c1011 = FC.literal 71 57
edge-index N.E-b1012 = FC.literal 71 58
edge-index N.E-c1012 = FC.literal 71 59
edge-index N.E-b0110 = FC.literal 71 60
edge-index N.E-c0110 = FC.literal 71 61
edge-index N.E-b0111 = FC.literal 71 62
edge-index N.E-c0111 = FC.literal 71 63
edge-index N.E-b0112 = FC.literal 71 64
edge-index N.E-c0112 = FC.literal 71 65
edge-index N.E-b1110 = FC.literal 71 66
edge-index N.E-c1110 = FC.literal 71 67
edge-index N.E-b1111 = FC.literal 71 68
edge-index N.E-c1111 = FC.literal 71 69
edge-index N.E-b1112 = FC.literal 71 70
edge-index N.E-c1112 = FC.literal 71 71

edge-at : FC.Fin 72 → Edge
edge-at = table-at (
  N.E-a0001 V.∷ N.E-a0002 V.∷ N.E-a0011 V.∷ N.E-a0012 V.∷
  N.E-a0101 V.∷ N.E-a0102 V.∷ N.E-a0111 V.∷ N.E-a0112 V.∷
  N.E-a1000 V.∷ N.E-a1002 V.∷ N.E-a1010 V.∷ N.E-a1012 V.∷
  N.E-a1100 V.∷ N.E-a1102 V.∷ N.E-a1110 V.∷ N.E-a1112 V.∷
  N.E-a2000 V.∷ N.E-a2001 V.∷ N.E-a2010 V.∷ N.E-a2011 V.∷
  N.E-a2100 V.∷ N.E-a2101 V.∷ N.E-a2110 V.∷ N.E-a2111 V.∷
  N.E-b0000 V.∷ N.E-c0000 V.∷ N.E-b0001 V.∷ N.E-c0001 V.∷
  N.E-b0002 V.∷ N.E-c0002 V.∷ N.E-b1000 V.∷ N.E-c1000 V.∷
  N.E-b1001 V.∷ N.E-c1001 V.∷ N.E-b1002 V.∷ N.E-c1002 V.∷
  N.E-b0100 V.∷ N.E-c0100 V.∷ N.E-b0101 V.∷ N.E-c0101 V.∷
  N.E-b0102 V.∷ N.E-c0102 V.∷ N.E-b1100 V.∷ N.E-c1100 V.∷
  N.E-b1101 V.∷ N.E-c1101 V.∷ N.E-b1102 V.∷ N.E-c1102 V.∷
  N.E-b0010 V.∷ N.E-c0010 V.∷ N.E-b0011 V.∷ N.E-c0011 V.∷
  N.E-b0012 V.∷ N.E-c0012 V.∷ N.E-b1010 V.∷ N.E-c1010 V.∷
  N.E-b1011 V.∷ N.E-c1011 V.∷ N.E-b1012 V.∷ N.E-c1012 V.∷
  N.E-b0110 V.∷ N.E-c0110 V.∷ N.E-b0111 V.∷ N.E-c0111 V.∷
  N.E-b0112 V.∷ N.E-c0112 V.∷ N.E-b1110 V.∷ N.E-c1110 V.∷
  N.E-b1111 V.∷ N.E-c1111 V.∷ N.E-b1112 V.∷ N.E-c1112 V.∷
  V.[])

edge-back : (e : Edge) → edge-at (edge-index e) ≡ e
edge-back N.E-a0001 = refl
edge-back N.E-a0002 = refl
edge-back N.E-a0011 = refl
edge-back N.E-a0012 = refl
edge-back N.E-a0101 = refl
edge-back N.E-a0102 = refl
edge-back N.E-a0111 = refl
edge-back N.E-a0112 = refl
edge-back N.E-a1000 = refl
edge-back N.E-a1002 = refl
edge-back N.E-a1010 = refl
edge-back N.E-a1012 = refl
edge-back N.E-a1100 = refl
edge-back N.E-a1102 = refl
edge-back N.E-a1110 = refl
edge-back N.E-a1112 = refl
edge-back N.E-a2000 = refl
edge-back N.E-a2001 = refl
edge-back N.E-a2010 = refl
edge-back N.E-a2011 = refl
edge-back N.E-a2100 = refl
edge-back N.E-a2101 = refl
edge-back N.E-a2110 = refl
edge-back N.E-a2111 = refl
edge-back N.E-b0000 = refl
edge-back N.E-c0000 = refl
edge-back N.E-b0001 = refl
edge-back N.E-c0001 = refl
edge-back N.E-b0002 = refl
edge-back N.E-c0002 = refl
edge-back N.E-b1000 = refl
edge-back N.E-c1000 = refl
edge-back N.E-b1001 = refl
edge-back N.E-c1001 = refl
edge-back N.E-b1002 = refl
edge-back N.E-c1002 = refl
edge-back N.E-b0100 = refl
edge-back N.E-c0100 = refl
edge-back N.E-b0101 = refl
edge-back N.E-c0101 = refl
edge-back N.E-b0102 = refl
edge-back N.E-c0102 = refl
edge-back N.E-b1100 = refl
edge-back N.E-c1100 = refl
edge-back N.E-b1101 = refl
edge-back N.E-c1101 = refl
edge-back N.E-b1102 = refl
edge-back N.E-c1102 = refl
edge-back N.E-b0010 = refl
edge-back N.E-c0010 = refl
edge-back N.E-b0011 = refl
edge-back N.E-c0011 = refl
edge-back N.E-b0012 = refl
edge-back N.E-c0012 = refl
edge-back N.E-b1010 = refl
edge-back N.E-c1010 = refl
edge-back N.E-b1011 = refl
edge-back N.E-c1011 = refl
edge-back N.E-b1012 = refl
edge-back N.E-c1012 = refl
edge-back N.E-b0110 = refl
edge-back N.E-c0110 = refl
edge-back N.E-b0111 = refl
edge-back N.E-c0111 = refl
edge-back N.E-b0112 = refl
edge-back N.E-c0112 = refl
edge-back N.E-b1110 = refl
edge-back N.E-c1110 = refl
edge-back N.E-b1111 = refl
edge-back N.E-c1111 = refl
edge-back N.E-b1112 = refl
edge-back N.E-c1112 = refl

edge-forward : (i : FC.Fin 72) → edge-index (edge-at i) ≡ i
edge-forward = BR.check-equality (BR.fin-exhaustion 72)
  (FC.eq-fin 72) (FC.eq-fin-sound 72)
  (λ i → edge-index (edge-at i)) (λ i → i) refl

edge-equiv : Edge ≃ FC.Fin 72
edge-equiv = isoToEquiv (iso edge-index edge-at edge-forward edge-back)
edge-discrete : Discrete Edge
edge-discrete = EquivPresDiscrete (invEquiv edge-equiv) RecursiveFin.discreteFin


positive : Triangle → Bool
positive N.T-t00001 = true
positive N.T-t00002 = false
positive N.T-t00010 = false
positive N.T-t00012 = true
positive N.T-t00020 = true
positive N.T-t00021 = false
positive N.T-t10001 = false
positive N.T-t10002 = true
positive N.T-t10010 = true
positive N.T-t10012 = false
positive N.T-t10020 = false
positive N.T-t10021 = true
positive N.T-t01001 = false
positive N.T-t01002 = true
positive N.T-t01010 = true
positive N.T-t01012 = false
positive N.T-t01020 = false
positive N.T-t01021 = true
positive N.T-t11001 = true
positive N.T-t11002 = false
positive N.T-t11010 = false
positive N.T-t11012 = true
positive N.T-t11020 = true
positive N.T-t11021 = false
positive N.T-t00101 = false
positive N.T-t00102 = true
positive N.T-t00110 = true
positive N.T-t00112 = false
positive N.T-t00120 = false
positive N.T-t00121 = true
positive N.T-t10101 = true
positive N.T-t10102 = false
positive N.T-t10110 = false
positive N.T-t10112 = true
positive N.T-t10120 = true
positive N.T-t10121 = false
positive N.T-t01101 = true
positive N.T-t01102 = false
positive N.T-t01110 = false
positive N.T-t01112 = true
positive N.T-t01120 = true
positive N.T-t01121 = false
positive N.T-t11101 = false
positive N.T-t11102 = true
positive N.T-t11110 = true
positive N.T-t11112 = false
positive N.T-t11120 = false
positive N.T-t11121 = true

parent : D.DiskTriangle → Triangle
parent D.D-t00002 = N.T-t00001
parent D.D-t00010 = N.T-t00012
parent D.D-t00012 = N.T-t00002
parent D.D-t00020 = N.T-t00021
parent D.D-t00021 = N.T-t00001
parent D.D-t10001 = N.T-t00001
parent D.D-t10002 = N.T-t10001
parent D.D-t10010 = N.T-t10012
parent D.D-t10012 = N.T-t10002
parent D.D-t10020 = N.T-t10021
parent D.D-t10021 = N.T-t10001
parent D.D-t01001 = N.T-t01002
parent D.D-t01002 = N.T-t01012
parent D.D-t01010 = N.T-t01012
parent D.D-t01012 = N.T-t00012
parent D.D-t01020 = N.T-t01010
parent D.D-t01021 = N.T-t01020
parent D.D-t11001 = N.T-t11002
parent D.D-t11002 = N.T-t11012
parent D.D-t11010 = N.T-t11012
parent D.D-t11012 = N.T-t10012
parent D.D-t11020 = N.T-t11010
parent D.D-t11021 = N.T-t11020
parent D.D-t00101 = N.T-t00121
parent D.D-t00102 = N.T-t00101
parent D.D-t00110 = N.T-t00120
parent D.D-t00112 = N.T-t00110
parent D.D-t00120 = N.T-t00121
parent D.D-t00121 = N.T-t00021
parent D.D-t10101 = N.T-t10121
parent D.D-t10102 = N.T-t10101
parent D.D-t10110 = N.T-t10120
parent D.D-t10112 = N.T-t10110
parent D.D-t10120 = N.T-t10121
parent D.D-t10121 = N.T-t10021
parent D.D-t01101 = N.T-t01121
parent D.D-t01102 = N.T-t01112
parent D.D-t01110 = N.T-t00110
parent D.D-t01112 = N.T-t01110
parent D.D-t01120 = N.T-t01020
parent D.D-t01121 = N.T-t01120
parent D.D-t11101 = N.T-t11121
parent D.D-t11102 = N.T-t11112
parent D.D-t11110 = N.T-t10110
parent D.D-t11112 = N.T-t11110
parent D.D-t11120 = N.T-t11020
parent D.D-t11121 = N.T-t11120

common-edge : D.DiskTriangle → Edge
common-edge D.D-t00002 = N.E-b0000
common-edge D.D-t00010 = N.E-b0001
common-edge D.D-t00012 = N.E-c0002
common-edge D.D-t00020 = N.E-b0002
common-edge D.D-t00021 = N.E-c0001
common-edge D.D-t10001 = N.E-a0001
common-edge D.D-t10002 = N.E-b1000
common-edge D.D-t10010 = N.E-b1001
common-edge D.D-t10012 = N.E-c1002
common-edge D.D-t10020 = N.E-b1002
common-edge D.D-t10021 = N.E-c1001
common-edge D.D-t01001 = N.E-b0100
common-edge D.D-t01002 = N.E-c0102
common-edge D.D-t01010 = N.E-b0101
common-edge D.D-t01012 = N.E-a1002
common-edge D.D-t01020 = N.E-c0100
common-edge D.D-t01021 = N.E-b0102
common-edge D.D-t11001 = N.E-b1100
common-edge D.D-t11002 = N.E-c1102
common-edge D.D-t11010 = N.E-b1101
common-edge D.D-t11012 = N.E-a1102
common-edge D.D-t11020 = N.E-c1100
common-edge D.D-t11021 = N.E-b1102
common-edge D.D-t00101 = N.E-c0011
common-edge D.D-t00102 = N.E-b0010
common-edge D.D-t00110 = N.E-c0010
common-edge D.D-t00112 = N.E-b0011
common-edge D.D-t00120 = N.E-b0012
common-edge D.D-t00121 = N.E-a2001
common-edge D.D-t10101 = N.E-c1011
common-edge D.D-t10102 = N.E-b1010
common-edge D.D-t10110 = N.E-c1010
common-edge D.D-t10112 = N.E-b1011
common-edge D.D-t10120 = N.E-b1012
common-edge D.D-t10121 = N.E-a2101
common-edge D.D-t01101 = N.E-c0111
common-edge D.D-t01102 = N.E-c0112
common-edge D.D-t01110 = N.E-a1010
common-edge D.D-t01112 = N.E-b0111
common-edge D.D-t01120 = N.E-a2010
common-edge D.D-t01121 = N.E-b0112
common-edge D.D-t11101 = N.E-c1111
common-edge D.D-t11102 = N.E-c1112
common-edge D.D-t11110 = N.E-a1110
common-edge D.D-t11112 = N.E-b1111
common-edge D.D-t11120 = N.E-a2110
common-edge D.D-t11121 = N.E-b1112

position : D.DiskTriangle → S.Slot
position D.D-t00002 = S.last
position D.D-t00010 = S.last
position D.D-t00012 = S.long
position D.D-t00020 = S.last
position D.D-t00021 = S.long
position D.D-t10001 = S.first
position D.D-t10002 = S.last
position D.D-t10010 = S.last
position D.D-t10012 = S.long
position D.D-t10020 = S.last
position D.D-t10021 = S.long
position D.D-t01001 = S.last
position D.D-t01002 = S.long
position D.D-t01010 = S.last
position D.D-t01012 = S.first
position D.D-t01020 = S.long
position D.D-t01021 = S.last
position D.D-t11001 = S.last
position D.D-t11002 = S.long
position D.D-t11010 = S.last
position D.D-t11012 = S.first
position D.D-t11020 = S.long
position D.D-t11021 = S.last
position D.D-t00101 = S.long
position D.D-t00102 = S.last
position D.D-t00110 = S.long
position D.D-t00112 = S.last
position D.D-t00120 = S.last
position D.D-t00121 = S.first
position D.D-t10101 = S.long
position D.D-t10102 = S.last
position D.D-t10110 = S.long
position D.D-t10112 = S.last
position D.D-t10120 = S.last
position D.D-t10121 = S.first
position D.D-t01101 = S.long
position D.D-t01102 = S.long
position D.D-t01110 = S.first
position D.D-t01112 = S.last
position D.D-t01120 = S.first
position D.D-t01121 = S.last
position D.D-t11101 = S.long
position D.D-t11102 = S.long
position D.D-t11110 = S.first
position D.D-t11112 = S.last
position D.D-t11120 = S.first
position D.D-t11121 = S.last

side : Triangle → S.Slot → Edge
side t S.first = N.first t
side t S.last = N.last t
side t S.long = N.long t

module Shape = S.Shape side positive

slot-exhaustion : BR.Exhaustion S.Slot
BR.Exhaustion.all slot-exhaustion p = p S.first and (p S.last and p S.long)
BR.Exhaustion.sound slot-exhaustion p h S.first = fst (S.and-sound (p S.first) (p S.last and p S.long) h)
BR.Exhaustion.sound slot-exhaustion p h S.last = fst (S.and-sound (p S.last) (p S.long) (snd (S.and-sound (p S.first) (p S.last and p S.long) h)))
BR.Exhaustion.sound slot-exhaustion p h S.long = snd (S.and-sound (p S.last) (p S.long) (snd (S.and-sound (p S.first) (p S.last and p S.long) h)))

touches : D.DiskTriangle → Triangle → Bool
touches d f = same-face (D.disk-label d) f or same-face (parent d) f
test : D.DiskTriangle → Triangle × S.Slot → Bool
test d (f , k) = Bool≡ (same-edge (common-edge d) (side f k))
  (touches d f and S.slot-equal k (position d))
all-inputs = BR.product-exhaustion triangle-exhaustion slot-exhaustion

incidence-check : (d : D.DiskTriangle) → BR.Exhaustion.all all-inputs (test d) ≡ true
incidence-check D.D-t00002 = refl
incidence-check D.D-t00010 = refl
incidence-check D.D-t00012 = refl
incidence-check D.D-t00020 = refl
incidence-check D.D-t00021 = refl
incidence-check D.D-t10001 = refl
incidence-check D.D-t10002 = refl
incidence-check D.D-t10010 = refl
incidence-check D.D-t10012 = refl
incidence-check D.D-t10020 = refl
incidence-check D.D-t10021 = refl
incidence-check D.D-t01001 = refl
incidence-check D.D-t01002 = refl
incidence-check D.D-t01010 = refl
incidence-check D.D-t01012 = refl
incidence-check D.D-t01020 = refl
incidence-check D.D-t01021 = refl
incidence-check D.D-t11001 = refl
incidence-check D.D-t11002 = refl
incidence-check D.D-t11010 = refl
incidence-check D.D-t11012 = refl
incidence-check D.D-t11020 = refl
incidence-check D.D-t11021 = refl
incidence-check D.D-t00101 = refl
incidence-check D.D-t00102 = refl
incidence-check D.D-t00110 = refl
incidence-check D.D-t00112 = refl
incidence-check D.D-t00120 = refl
incidence-check D.D-t00121 = refl
incidence-check D.D-t10101 = refl
incidence-check D.D-t10102 = refl
incidence-check D.D-t10110 = refl
incidence-check D.D-t10112 = refl
incidence-check D.D-t10120 = refl
incidence-check D.D-t10121 = refl
incidence-check D.D-t01101 = refl
incidence-check D.D-t01102 = refl
incidence-check D.D-t01110 = refl
incidence-check D.D-t01112 = refl
incidence-check D.D-t01120 = refl
incidence-check D.D-t01121 = refl
incidence-check D.D-t11101 = refl
incidence-check D.D-t11102 = refl
incidence-check D.D-t11110 = refl
incidence-check D.D-t11112 = refl
incidence-check D.D-t11120 = refl
incidence-check D.D-t11121 = refl

lookup : (d : D.DiskTriangle) (f : Triangle) (k : S.Slot)
  → same-edge (common-edge d) (side f k) ≡ touches d f and S.slot-equal k (position d)
lookup d f k = BR.bool-eqb-sound _ _
  (BR.Exhaustion.sound all-inputs (test d) (incidence-check d) (f , k))

opposite : (d : D.DiskTriangle) → positive (D.disk-label d) ≡ not (positive (parent d))
opposite D.D-t00002 = refl
opposite D.D-t00010 = refl
opposite D.D-t00012 = refl
opposite D.D-t00020 = refl
opposite D.D-t00021 = refl
opposite D.D-t10001 = refl
opposite D.D-t10002 = refl
opposite D.D-t10010 = refl
opposite D.D-t10012 = refl
opposite D.D-t10020 = refl
opposite D.D-t10021 = refl
opposite D.D-t01001 = refl
opposite D.D-t01002 = refl
opposite D.D-t01010 = refl
opposite D.D-t01012 = refl
opposite D.D-t01020 = refl
opposite D.D-t01021 = refl
opposite D.D-t11001 = refl
opposite D.D-t11002 = refl
opposite D.D-t11010 = refl
opposite D.D-t11012 = refl
opposite D.D-t11020 = refl
opposite D.D-t11021 = refl
opposite D.D-t00101 = refl
opposite D.D-t00102 = refl
opposite D.D-t00110 = refl
opposite D.D-t00112 = refl
opposite D.D-t00120 = refl
opposite D.D-t00121 = refl
opposite D.D-t10101 = refl
opposite D.D-t10102 = refl
opposite D.D-t10110 = refl
opposite D.D-t10112 = refl
opposite D.D-t10120 = refl
opposite D.D-t10121 = refl
opposite D.D-t01101 = refl
opposite D.D-t01102 = refl
opposite D.D-t01110 = refl
opposite D.D-t01112 = refl
opposite D.D-t01120 = refl
opposite D.D-t01121 = refl
opposite D.D-t11101 = refl
opposite D.D-t11102 = refl
opposite D.D-t11110 = refl
opposite D.D-t11112 = refl
opposite D.D-t11120 = refl
opposite D.D-t11121 = refl

left-hit : (d : D.DiskTriangle) → side (D.disk-label d) (position d) ≡ common-edge d
left-hit D.D-t00002 = refl
left-hit D.D-t00010 = refl
left-hit D.D-t00012 = refl
left-hit D.D-t00020 = refl
left-hit D.D-t00021 = refl
left-hit D.D-t10001 = refl
left-hit D.D-t10002 = refl
left-hit D.D-t10010 = refl
left-hit D.D-t10012 = refl
left-hit D.D-t10020 = refl
left-hit D.D-t10021 = refl
left-hit D.D-t01001 = refl
left-hit D.D-t01002 = refl
left-hit D.D-t01010 = refl
left-hit D.D-t01012 = refl
left-hit D.D-t01020 = refl
left-hit D.D-t01021 = refl
left-hit D.D-t11001 = refl
left-hit D.D-t11002 = refl
left-hit D.D-t11010 = refl
left-hit D.D-t11012 = refl
left-hit D.D-t11020 = refl
left-hit D.D-t11021 = refl
left-hit D.D-t00101 = refl
left-hit D.D-t00102 = refl
left-hit D.D-t00110 = refl
left-hit D.D-t00112 = refl
left-hit D.D-t00120 = refl
left-hit D.D-t00121 = refl
left-hit D.D-t10101 = refl
left-hit D.D-t10102 = refl
left-hit D.D-t10110 = refl
left-hit D.D-t10112 = refl
left-hit D.D-t10120 = refl
left-hit D.D-t10121 = refl
left-hit D.D-t01101 = refl
left-hit D.D-t01102 = refl
left-hit D.D-t01110 = refl
left-hit D.D-t01112 = refl
left-hit D.D-t01120 = refl
left-hit D.D-t01121 = refl
left-hit D.D-t11101 = refl
left-hit D.D-t11102 = refl
left-hit D.D-t11110 = refl
left-hit D.D-t11112 = refl
left-hit D.D-t11120 = refl
left-hit D.D-t11121 = refl

right-hit : (d : D.DiskTriangle) → side (parent d) (position d) ≡ common-edge d
right-hit D.D-t00002 = refl
right-hit D.D-t00010 = refl
right-hit D.D-t00012 = refl
right-hit D.D-t00020 = refl
right-hit D.D-t00021 = refl
right-hit D.D-t10001 = refl
right-hit D.D-t10002 = refl
right-hit D.D-t10010 = refl
right-hit D.D-t10012 = refl
right-hit D.D-t10020 = refl
right-hit D.D-t10021 = refl
right-hit D.D-t01001 = refl
right-hit D.D-t01002 = refl
right-hit D.D-t01010 = refl
right-hit D.D-t01012 = refl
right-hit D.D-t01020 = refl
right-hit D.D-t01021 = refl
right-hit D.D-t11001 = refl
right-hit D.D-t11002 = refl
right-hit D.D-t11010 = refl
right-hit D.D-t11012 = refl
right-hit D.D-t11020 = refl
right-hit D.D-t11021 = refl
right-hit D.D-t00101 = refl
right-hit D.D-t00102 = refl
right-hit D.D-t00110 = refl
right-hit D.D-t00112 = refl
right-hit D.D-t00120 = refl
right-hit D.D-t00121 = refl
right-hit D.D-t10101 = refl
right-hit D.D-t10102 = refl
right-hit D.D-t10110 = refl
right-hit D.D-t10112 = refl
right-hit D.D-t10120 = refl
right-hit D.D-t10121 = refl
right-hit D.D-t01101 = refl
right-hit D.D-t01102 = refl
right-hit D.D-t01110 = refl
right-hit D.D-t01112 = refl
right-hit D.D-t01120 = refl
right-hit D.D-t01121 = refl
right-hit D.D-t11101 = refl
right-hit D.D-t11102 = refl
right-hit D.D-t11110 = refl
right-hit D.D-t11112 = refl
right-hit D.D-t11120 = refl
right-hit D.D-t11121 = refl

all-hits : (d : D.DiskTriangle) (f : Triangle) (k : S.Slot) → side f k ≡ common-edge d
  → ((D.disk-label d ≡ f) Cubical.Data.Sum.⊎ (parent d ≡ f)) × (k ≡ position d)
all-hits d f k p = which (S.or-sound _ _ (fst parts)) , S.slot-sound k (position d) (snd parts)
  where
  parts = S.and-sound _ _ (sym (lookup d f k)
    ∙ cong (same-edge (common-edge d)) p ∙ edge-self (common-edge d))
  which : (same-face (D.disk-label d) f ≡ true) Cubical.Data.Sum.⊎ (same-face (parent d) f ≡ true)
    → (D.disk-label d ≡ f) Cubical.Data.Sum.⊎ (parent d ≡ f)
  which (inl p) = inl (same-face-sound (D.disk-label d) f p)
  which (inr p) = inr (same-face-sound (parent d) f p)

tree-side : (d : D.DiskTriangle) → Shape.Pair (D.disk-label d) (parent d)
Shape.shared (tree-side d) = common-edge d
Shape.position (tree-side d) = position d
Shape.opposite (tree-side d) = opposite d
Shape.left-hit (tree-side d) = left-hit d
Shape.right-hit (tree-side d) = right-hit d
Shape.all-hits (tree-side d) = all-hits d

tree : (t : Triangle) → Shape.Walk N.T-t00001 t
tree N.T-t00001 = Shape.stay
tree N.T-t00002 = Shape.next (tree-side D.D-t00002) (Shape.stay)
tree N.T-t00010 = Shape.next (tree-side D.D-t00010) (Shape.next (tree-side D.D-t00012) (Shape.next (tree-side D.D-t00002) (Shape.stay)))
tree N.T-t00012 = Shape.next (tree-side D.D-t00012) (Shape.next (tree-side D.D-t00002) (Shape.stay))
tree N.T-t00020 = Shape.next (tree-side D.D-t00020) (Shape.next (tree-side D.D-t00021) (Shape.stay))
tree N.T-t00021 = Shape.next (tree-side D.D-t00021) (Shape.stay)
tree N.T-t10001 = Shape.next (tree-side D.D-t10001) (Shape.stay)
tree N.T-t10002 = Shape.next (tree-side D.D-t10002) (Shape.next (tree-side D.D-t10001) (Shape.stay))
tree N.T-t10010 = Shape.next (tree-side D.D-t10010) (Shape.next (tree-side D.D-t10012) (Shape.next (tree-side D.D-t10002) (Shape.next (tree-side D.D-t10001) (Shape.stay))))
tree N.T-t10012 = Shape.next (tree-side D.D-t10012) (Shape.next (tree-side D.D-t10002) (Shape.next (tree-side D.D-t10001) (Shape.stay)))
tree N.T-t10020 = Shape.next (tree-side D.D-t10020) (Shape.next (tree-side D.D-t10021) (Shape.next (tree-side D.D-t10001) (Shape.stay)))
tree N.T-t10021 = Shape.next (tree-side D.D-t10021) (Shape.next (tree-side D.D-t10001) (Shape.stay))
tree N.T-t01001 = Shape.next (tree-side D.D-t01001) (Shape.next (tree-side D.D-t01002) (Shape.next (tree-side D.D-t01012) (Shape.next (tree-side D.D-t00012) (Shape.next (tree-side D.D-t00002) (Shape.stay)))))
tree N.T-t01002 = Shape.next (tree-side D.D-t01002) (Shape.next (tree-side D.D-t01012) (Shape.next (tree-side D.D-t00012) (Shape.next (tree-side D.D-t00002) (Shape.stay))))
tree N.T-t01010 = Shape.next (tree-side D.D-t01010) (Shape.next (tree-side D.D-t01012) (Shape.next (tree-side D.D-t00012) (Shape.next (tree-side D.D-t00002) (Shape.stay))))
tree N.T-t01012 = Shape.next (tree-side D.D-t01012) (Shape.next (tree-side D.D-t00012) (Shape.next (tree-side D.D-t00002) (Shape.stay)))
tree N.T-t01020 = Shape.next (tree-side D.D-t01020) (Shape.next (tree-side D.D-t01010) (Shape.next (tree-side D.D-t01012) (Shape.next (tree-side D.D-t00012) (Shape.next (tree-side D.D-t00002) (Shape.stay)))))
tree N.T-t01021 = Shape.next (tree-side D.D-t01021) (Shape.next (tree-side D.D-t01020) (Shape.next (tree-side D.D-t01010) (Shape.next (tree-side D.D-t01012) (Shape.next (tree-side D.D-t00012) (Shape.next (tree-side D.D-t00002) (Shape.stay))))))
tree N.T-t11001 = Shape.next (tree-side D.D-t11001) (Shape.next (tree-side D.D-t11002) (Shape.next (tree-side D.D-t11012) (Shape.next (tree-side D.D-t10012) (Shape.next (tree-side D.D-t10002) (Shape.next (tree-side D.D-t10001) (Shape.stay))))))
tree N.T-t11002 = Shape.next (tree-side D.D-t11002) (Shape.next (tree-side D.D-t11012) (Shape.next (tree-side D.D-t10012) (Shape.next (tree-side D.D-t10002) (Shape.next (tree-side D.D-t10001) (Shape.stay)))))
tree N.T-t11010 = Shape.next (tree-side D.D-t11010) (Shape.next (tree-side D.D-t11012) (Shape.next (tree-side D.D-t10012) (Shape.next (tree-side D.D-t10002) (Shape.next (tree-side D.D-t10001) (Shape.stay)))))
tree N.T-t11012 = Shape.next (tree-side D.D-t11012) (Shape.next (tree-side D.D-t10012) (Shape.next (tree-side D.D-t10002) (Shape.next (tree-side D.D-t10001) (Shape.stay))))
tree N.T-t11020 = Shape.next (tree-side D.D-t11020) (Shape.next (tree-side D.D-t11010) (Shape.next (tree-side D.D-t11012) (Shape.next (tree-side D.D-t10012) (Shape.next (tree-side D.D-t10002) (Shape.next (tree-side D.D-t10001) (Shape.stay))))))
tree N.T-t11021 = Shape.next (tree-side D.D-t11021) (Shape.next (tree-side D.D-t11020) (Shape.next (tree-side D.D-t11010) (Shape.next (tree-side D.D-t11012) (Shape.next (tree-side D.D-t10012) (Shape.next (tree-side D.D-t10002) (Shape.next (tree-side D.D-t10001) (Shape.stay)))))))
tree N.T-t00101 = Shape.next (tree-side D.D-t00101) (Shape.next (tree-side D.D-t00121) (Shape.next (tree-side D.D-t00021) (Shape.stay)))
tree N.T-t00102 = Shape.next (tree-side D.D-t00102) (Shape.next (tree-side D.D-t00101) (Shape.next (tree-side D.D-t00121) (Shape.next (tree-side D.D-t00021) (Shape.stay))))
tree N.T-t00110 = Shape.next (tree-side D.D-t00110) (Shape.next (tree-side D.D-t00120) (Shape.next (tree-side D.D-t00121) (Shape.next (tree-side D.D-t00021) (Shape.stay))))
tree N.T-t00112 = Shape.next (tree-side D.D-t00112) (Shape.next (tree-side D.D-t00110) (Shape.next (tree-side D.D-t00120) (Shape.next (tree-side D.D-t00121) (Shape.next (tree-side D.D-t00021) (Shape.stay)))))
tree N.T-t00120 = Shape.next (tree-side D.D-t00120) (Shape.next (tree-side D.D-t00121) (Shape.next (tree-side D.D-t00021) (Shape.stay)))
tree N.T-t00121 = Shape.next (tree-side D.D-t00121) (Shape.next (tree-side D.D-t00021) (Shape.stay))
tree N.T-t10101 = Shape.next (tree-side D.D-t10101) (Shape.next (tree-side D.D-t10121) (Shape.next (tree-side D.D-t10021) (Shape.next (tree-side D.D-t10001) (Shape.stay))))
tree N.T-t10102 = Shape.next (tree-side D.D-t10102) (Shape.next (tree-side D.D-t10101) (Shape.next (tree-side D.D-t10121) (Shape.next (tree-side D.D-t10021) (Shape.next (tree-side D.D-t10001) (Shape.stay)))))
tree N.T-t10110 = Shape.next (tree-side D.D-t10110) (Shape.next (tree-side D.D-t10120) (Shape.next (tree-side D.D-t10121) (Shape.next (tree-side D.D-t10021) (Shape.next (tree-side D.D-t10001) (Shape.stay)))))
tree N.T-t10112 = Shape.next (tree-side D.D-t10112) (Shape.next (tree-side D.D-t10110) (Shape.next (tree-side D.D-t10120) (Shape.next (tree-side D.D-t10121) (Shape.next (tree-side D.D-t10021) (Shape.next (tree-side D.D-t10001) (Shape.stay))))))
tree N.T-t10120 = Shape.next (tree-side D.D-t10120) (Shape.next (tree-side D.D-t10121) (Shape.next (tree-side D.D-t10021) (Shape.next (tree-side D.D-t10001) (Shape.stay))))
tree N.T-t10121 = Shape.next (tree-side D.D-t10121) (Shape.next (tree-side D.D-t10021) (Shape.next (tree-side D.D-t10001) (Shape.stay)))
tree N.T-t01101 = Shape.next (tree-side D.D-t01101) (Shape.next (tree-side D.D-t01121) (Shape.next (tree-side D.D-t01120) (Shape.next (tree-side D.D-t01020) (Shape.next (tree-side D.D-t01010) (Shape.next (tree-side D.D-t01012) (Shape.next (tree-side D.D-t00012) (Shape.next (tree-side D.D-t00002) (Shape.stay))))))))
tree N.T-t01102 = Shape.next (tree-side D.D-t01102) (Shape.next (tree-side D.D-t01112) (Shape.next (tree-side D.D-t01110) (Shape.next (tree-side D.D-t00110) (Shape.next (tree-side D.D-t00120) (Shape.next (tree-side D.D-t00121) (Shape.next (tree-side D.D-t00021) (Shape.stay)))))))
tree N.T-t01110 = Shape.next (tree-side D.D-t01110) (Shape.next (tree-side D.D-t00110) (Shape.next (tree-side D.D-t00120) (Shape.next (tree-side D.D-t00121) (Shape.next (tree-side D.D-t00021) (Shape.stay)))))
tree N.T-t01112 = Shape.next (tree-side D.D-t01112) (Shape.next (tree-side D.D-t01110) (Shape.next (tree-side D.D-t00110) (Shape.next (tree-side D.D-t00120) (Shape.next (tree-side D.D-t00121) (Shape.next (tree-side D.D-t00021) (Shape.stay))))))
tree N.T-t01120 = Shape.next (tree-side D.D-t01120) (Shape.next (tree-side D.D-t01020) (Shape.next (tree-side D.D-t01010) (Shape.next (tree-side D.D-t01012) (Shape.next (tree-side D.D-t00012) (Shape.next (tree-side D.D-t00002) (Shape.stay))))))
tree N.T-t01121 = Shape.next (tree-side D.D-t01121) (Shape.next (tree-side D.D-t01120) (Shape.next (tree-side D.D-t01020) (Shape.next (tree-side D.D-t01010) (Shape.next (tree-side D.D-t01012) (Shape.next (tree-side D.D-t00012) (Shape.next (tree-side D.D-t00002) (Shape.stay)))))))
tree N.T-t11101 = Shape.next (tree-side D.D-t11101) (Shape.next (tree-side D.D-t11121) (Shape.next (tree-side D.D-t11120) (Shape.next (tree-side D.D-t11020) (Shape.next (tree-side D.D-t11010) (Shape.next (tree-side D.D-t11012) (Shape.next (tree-side D.D-t10012) (Shape.next (tree-side D.D-t10002) (Shape.next (tree-side D.D-t10001) (Shape.stay)))))))))
tree N.T-t11102 = Shape.next (tree-side D.D-t11102) (Shape.next (tree-side D.D-t11112) (Shape.next (tree-side D.D-t11110) (Shape.next (tree-side D.D-t10110) (Shape.next (tree-side D.D-t10120) (Shape.next (tree-side D.D-t10121) (Shape.next (tree-side D.D-t10021) (Shape.next (tree-side D.D-t10001) (Shape.stay))))))))
tree N.T-t11110 = Shape.next (tree-side D.D-t11110) (Shape.next (tree-side D.D-t10110) (Shape.next (tree-side D.D-t10120) (Shape.next (tree-side D.D-t10121) (Shape.next (tree-side D.D-t10021) (Shape.next (tree-side D.D-t10001) (Shape.stay))))))
tree N.T-t11112 = Shape.next (tree-side D.D-t11112) (Shape.next (tree-side D.D-t11110) (Shape.next (tree-side D.D-t10110) (Shape.next (tree-side D.D-t10120) (Shape.next (tree-side D.D-t10121) (Shape.next (tree-side D.D-t10021) (Shape.next (tree-side D.D-t10001) (Shape.stay)))))))
tree N.T-t11120 = Shape.next (tree-side D.D-t11120) (Shape.next (tree-side D.D-t11020) (Shape.next (tree-side D.D-t11010) (Shape.next (tree-side D.D-t11012) (Shape.next (tree-side D.D-t10012) (Shape.next (tree-side D.D-t10002) (Shape.next (tree-side D.D-t10001) (Shape.stay)))))))
tree N.T-t11121 = Shape.next (tree-side D.D-t11121) (Shape.next (tree-side D.D-t11120) (Shape.next (tree-side D.D-t11020) (Shape.next (tree-side D.D-t11010) (Shape.next (tree-side D.D-t11012) (Shape.next (tree-side D.D-t10012) (Shape.next (tree-side D.D-t10002) (Shape.next (tree-side D.D-t10001) (Shape.stay))))))))

connected : (f g : Triangle) → PT.∥ Shape.Walk f g ∥₁
connected f g = PT.∣ Shape.chain (tree g) (Shape.reverse (tree f)) ∣₁

