{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Algebra.MayPrimitiveRemainder where

-- Every binary Milnor generator has a primitive coproduct modulo
-- strictly smaller May filtration. The remainder is an explicit
-- polynomial and an actual element of the lower filtration subgroup.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; zero; suc; _+_)
import Cubical.Data.Nat.Properties as Nat
open import Cubical.Data.Nat.Order using (≤-reflexive)
open import Cubical.Data.FinData.Base using (Fin)
import Cubical.Data.FinData.Base as Fin
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Tactics.NatSolver using (solveℕ!)
import HopfInvariantOne.Algebra.MilnorProjection as Projection
import Cubical.HITs.FreeComMonoids.Base as FCM
import HopfInvariantOne.Algebra.CubicFrobenius as CF
import HopfInvariantOne.Algebra.MilnorFullCofaces as Full
import HopfInvariantOne.Algebra.MayFiltration as Filtration
import HopfInvariantOne.Algebra.MayFilteredMap as BinaryMap
import HopfInvariantOne.Algebra.MayCoproductFiltration as Coproduct

lowerCost : ℕ → ℕ
lowerCost zero = zero
lowerCost (suc n) = n + n

positive-cost : (n i : ℕ)
  → Coproduct.xiCost (suc n) + Coproduct.xiCost (suc i) ≡ lowerCost (suc n + suc i)
positive-cost n i = solveℕ!

module At (arity : ℕ) where
  module C = Coproduct.At arity
  module F = C.F
  module R = F.R
  module S = C.Slots
  module E = C.E
  module Powers = C.Frobenius.Powers

  reducedTail : Fin arity → Fin arity → ℕ → ℕ → F.Ring .fst
  reducedTail l r zero i = R.0r
  reducedTail l r (suc n) i =
    ((S.ξ l (suc n) E.^ Projection.twoPower i) R.· S.ξ r i) R.+ reducedTail l r n (suc i)

  tail-decomposition : (l r : Fin arity) (n i : ℕ)
    → S.deltaTail l r n i ≡ reducedTail l r n i R.+ S.ξ r (n + i)
  tail-decomposition l r zero i =
    cong (R._· S.ξ r i) (E.1ⁿ≡1 (Projection.twoPower i))
    ∙ R.·IdL (S.ξ r i) ∙ sym (R.+IdL (S.ξ r i))
  tail-decomposition l r (suc n) i =
    cong (R._+_ ((S.ξ l (suc n) E.^ Projection.twoPower i) R.· S.ξ r i))
      (tail-decomposition l r n (suc i)
        ∙ cong (R._+_ (reducedTail l r n (suc i))) (cong (S.ξ r) (Nat.+-suc n i)))
    ∙ R.+Assoc ((S.ξ l (suc n) E.^ Projection.twoPower i) R.· S.ξ r i)
        (reducedTail l r n (suc i)) (S.ξ r (suc n + i))

  interior-term-bound : (l r : Fin arity) (n i : ℕ)
    → F.Level.discard (lowerCost (suc n + suc i)) .fst
        ((S.ξ l (suc n) E.^ Projection.twoPower (suc i)) R.· S.ξ r (suc i)) ≡ R.0r
  interior-term-bound l r n i = cong (F.Level.discard (lowerCost (suc n + suc i)) .fst)
      (sym (C.term-underlying l r (suc n) (suc i)))
    ∙ F.enlarge (Coproduct.xiCost (suc n) + Coproduct.xiCost (suc i))
        (lowerCost (suc n + suc i)) (≤-reflexive (positive-cost n i)) .fst
        (C.term l r (suc n) (suc i)) .snd

  reducedTail-bound : (l r : Fin arity) (n i : ℕ)
    → F.Level.discard (lowerCost (n + suc i)) .fst (reducedTail l r n (suc i)) ≡ R.0r
  reducedTail-bound l r zero i = IsGroupHom.pres1 (F.Level.discard (lowerCost (suc i)) .snd)
  reducedTail-bound l r (suc n) i =
    IsGroupHom.pres· (F.Level.discard (lowerCost (suc n + suc i)) .snd)
      ((S.ξ l (suc n) E.^ Projection.twoPower (suc i)) R.· S.ξ r (suc i))
      (reducedTail l r n (suc (suc i)))
    ∙ cong₂ R._+_ (interior-term-bound l r n i)
        (subst (λ bound → F.Level.discard bound .fst (reducedTail l r n (suc (suc i))) ≡ R.0r)
          (cong lowerCost (Nat.+-suc n (suc i))) (reducedTail-bound l r n (suc i)))
    ∙ R.+IdR R.0r

  remainder : (l r : Fin arity) (n : ℕ) → F.Filtered (n + n) .fst
  remainder l r n = reducedTail l r n 1 ,
    subst (λ bound → F.Level.discard bound .fst (reducedTail l r n 1) ≡ R.0r)
      (cong lowerCost (Nat.+-comm n 1)) (reducedTail-bound l r n 0)

  generator-decomposition : (l r : Fin arity) (n : ℕ)
    → S.deltaGenerator l r (suc n)
      ≡ (S.ξ l (suc n) R.+ S.ξ r (suc n)) R.+ remainder l r n .fst
  generator-decomposition l r n =
    cong₂ R._+_
      (R.·IdR (S.ξ l (suc n) R.· R.1r) ∙ R.·IdR (S.ξ l (suc n)))
      (tail-decomposition l r n 1
        ∙ cong (R._+_ (reducedTail l r n 1)) (cong (S.ξ r) (Nat.+-comm n 1)))
    ∙ cong (R._+_ (S.ξ l (suc n))) (R.+Comm (reducedTail l r n 1) (S.ξ r (suc n)))
    ∙ R.+Assoc (S.ξ l (suc n)) (S.ξ r (suc n)) (reducedTail l r n 1)

  binaryRemainder : (l r : Fin arity) (n k : ℕ) → F.Filtered (n + n) .fst
  binaryRemainder l r n k = C.Frobenius.frobenius k (n + n) .fst (remainder l r n)

  binary-decomposition : (l r : Fin arity) (n k : ℕ)
    → Powers.frobenius k (S.deltaGenerator l r (suc n))
      ≡ (Powers.frobenius k (S.ξ l (suc n)) R.+ Powers.frobenius k (S.ξ r (suc n)))
          R.+ binaryRemainder l r n k .fst
  binary-decomposition l r n k = cong (Powers.frobenius k) (generator-decomposition l r n)
    ∙ Powers.frobenius-additive k (S.ξ l (suc n) R.+ S.ξ r (suc n)) (remainder l r n .fst)
    ∙ cong (R._+ Powers.frobenius k (remainder l r n .fst))
        (Powers.frobenius-additive k (S.ξ l (suc n)) (S.ξ r (suc n)))

module ActualCoproduct where
  module Source = Filtration.Construction 1
  module Target = At 2
  module Evaluation = BinaryMap.Evaluation 1

  binaryGenerator : (n k : ℕ) → Full.C 1 .fst
  binaryGenerator n k = Source.P.monomial-value
    (Source.W.M.power FCM.⟦ Fin.zero , n ⟧ (CF.twoPower k))

  coproduct-binary-leading : (n k : ℕ)
    → Full.face 1 Fin.one .fst (binaryGenerator n k)
      ≡ (Target.Powers.frobenius k (Target.S.ξ Fin.zero (suc n))
          Target.R.+ Target.Powers.frobenius k (Target.S.ξ Fin.one (suc n)))
          Target.R.+ Target.binaryRemainder Fin.zero Fin.one n k .fst
  coproduct-binary-leading n k =
    cong (Full.face 1 Fin.one .fst) (Evaluation.monomial-frobenius FCM.⟦ Fin.zero , n ⟧ k)
    ∙ CF.HomPowers.preserves-frobenius (Full.face 1 Fin.one) k
        (Source.P.monomial-value FCM.⟦ Fin.zero , n ⟧)
    ∙ Target.binary-decomposition Fin.zero Fin.one n k
