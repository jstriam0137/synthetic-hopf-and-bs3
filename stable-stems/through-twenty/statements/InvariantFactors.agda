{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module InvariantFactors where

-- The two complete diagonals in invariant-factor order, largest first.
-- The primary charts in Summary are still available for arithmetic.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; idGroupEquiv; invGroupEquiv)
  renaming (compGroupEquiv to _then_; GroupEquivDirProd to _pair_)
open import Summary using (StemFourteen; StemFifteen; C; _⊕_; K; Stable)
open import BinaryQuotientTest using (exchange)
open import CyclicFactors

private
  -- Combine 504 with 5, and the first order-two factor with 3.
  four : GroupEquiv (C 2520 ⊕ C 6 ⊕ C 2)
    ((C 2 ⊕ C 504) ⊕ C 2 ⊕ C 3 ⊕ C 5)
  four = (Split2520.chart pair (Split6.chart pair idGroupEquiv)) then
    (isoToEquiv (iso (λ { ((a , b) , (c , d) , e) → (c , a) , e , d , b })
                     (λ { ((c , a) , e , d , b) → (a , b) , (c , d) , e })
                     (λ _ → refl) (λ _ → refl)) , makeIsGroupHom (λ _ _ → refl))

  -- Move the order-three part of the Whitehead factor from 12 to 16.
  twelve : GroupEquiv (C 48 ⊕ C 4 ⊕ C 2) (C 12 ⊕ C 16 ⊕ C 2)
  twelve = ((Split48.chart pair idGroupEquiv) then
    (isoToEquiv (iso (λ { ((a , c) , b , d) → (b , c) , a , d })
                     (λ { ((b , c) , a , d) → (a , c) , b , d })
                     (λ _ → refl) (λ _ → refl)) , makeIsGroupHom (λ _ _ → refl)))
    then (invGroupEquiv Split12.chart pair idGroupEquiv)

  six : GroupEquiv (C 60 ⊕ C 6) ((C 4 ⊕ C 2) ⊕ C 3 ⊕ C 3 ⊕ C 5)
  six = (Split60.split pair Split6.chart) then
    (isoToEquiv (iso (λ { ((a , b , c) , d , e) → (a , d) , e , b , c })
                     (λ { ((a , d) , e , b , c) → (a , b , c) , d , e })
                     (λ _ → refl) (λ _ → refl)) , makeIsGroupHom (λ _ _ → refl))

  seven : GroupEquiv (C 24 ⊕ C 4) ((C 8 ⊕ C 4) ⊕ C 3)
  seven = (Split24.chart pair idGroupEquiv) then across

module Fourteen (h : StemFourteen) where
  private module H = StemFourteen h

  sixteen-two : GroupEquiv (C 6) (π'Gr 15 (S₊∙ 2))
  sixteen-two = Split6.chart then H.sixteen-two

  seventeen-three : GroupEquiv (C 30) (π'Gr 16 (S₊∙ 3))
  seventeen-three = Split30.split then H.seventeen-three

  eighteen-four : GroupEquiv (C 2520 ⊕ C 6 ⊕ C 2) (π'Gr 17 (S₊∙ 4))
  eighteen-four = four then H.eighteen-four

  nineteen-five : GroupEquiv (C 6 ⊕ C 2) (π'Gr 18 (S₊∙ 5))
  nineteen-five = ((Split6.chart pair idGroupEquiv) then across) then H.nineteen-five

  twenty-six : GroupEquiv (C 12 ⊕ C 2) (π'Gr 19 (S₊∙ 6))
  twenty-six = (((Split12.chart pair idGroupEquiv) then across)
    then (exchange pair idGroupEquiv)) then H.twenty-six

  twenty-one-seven : GroupEquiv (C 24 ⊕ C 4) (π'Gr 20 (S₊∙ 7))
  twenty-one-seven = seven then H.twenty-one-seven

  twenty-two-eight : GroupEquiv (C 240 ⊕ C 24 ⊕ C 4) (π'Gr 21 (S₊∙ 8))
  twenty-two-eight = (idGroupEquiv pair seven) then H.twenty-two-eight

  twenty-six-twelve : GroupEquiv (C 48 ⊕ C 4 ⊕ C 2) (π'Gr 25 (S₊∙ 12))
  twenty-six-twelve = twelve then H.twenty-six-twelve

  open StemFourteen h public using (twenty-three-nine; twenty-four-ten;
    twenty-five-eleven; twenty-seven-thirteen; twenty-eight-fourteen;
    twenty-nine-fifteen; stable)

module Fifteen (h : StemFifteen) where
  private module H = StemFifteen h

  seventeen-two : GroupEquiv (C 30) (π'Gr 16 (S₊∙ 2))
  seventeen-two = Split30.split then H.seventeen-two

  eighteen-three : GroupEquiv (C 30) (π'Gr 17 (S₊∙ 3))
  eighteen-three = Split30.split then H.eighteen-three

  nineteen-four : GroupEquiv (C 30) (π'Gr 18 (S₊∙ 4))
  nineteen-four = Split30.split then H.nineteen-four

  twenty-five : GroupEquiv (C 30 ⊕ C 2) (π'Gr 19 (S₊∙ 5))
  twenty-five = Split30.chart then H.twenty-five

  twenty-one-six : GroupEquiv (C 60 ⊕ C 6) (π'Gr 20 (S₊∙ 6))
  twenty-one-six = six then H.twenty-one-six

  twenty-two-seven : GroupEquiv (C 120 ⊕ K ⊕ C 2) (π'Gr 21 (S₊∙ 7))
  twenty-two-seven = insert Split120.chart then H.twenty-two-seven

  twenty-three-eight : GroupEquiv (C 120 ⊕ K ⊕ K ⊕ C 2) (π'Gr 22 (S₊∙ 8))
  twenty-three-eight = insert (insert Split120.chart) then H.twenty-three-eight

  twenty-four-nine : GroupEquiv (C 240 ⊕ K ⊕ C 2) (π'Gr 23 (S₊∙ 9))
  twenty-four-nine = insert Split240.chart then H.twenty-four-nine

  twenty-five-ten : GroupEquiv (C 240 ⊕ K) (π'Gr 24 (S₊∙ 10))
  twenty-five-ten = insert Split240.chart then H.twenty-five-ten

  twenty-six-eleven : GroupEquiv (C 240 ⊕ C 2) (π'Gr 25 (S₊∙ 11))
  twenty-six-eleven = Split240.chart then H.twenty-six-eleven

  twenty-seven-twelve : GroupEquiv (C 240 ⊕ C 2) (π'Gr 26 (S₊∙ 12))
  twenty-seven-twelve = Split240.chart then H.twenty-seven-twelve

  twenty-eight-thirteen : GroupEquiv (C 480 ⊕ C 2) (π'Gr 27 (S₊∙ 13))
  twenty-eight-thirteen = Split480.chart then H.twenty-eight-thirteen

  twenty-nine-fourteen : GroupEquiv (C 480 ⊕ C 2) (π'Gr 28 (S₊∙ 14))
  twenty-nine-fourteen = Split480.chart then H.twenty-nine-fourteen

  thirty-fifteen : GroupEquiv (C 480 ⊕ C 2) (π'Gr 29 (S₊∙ 15))
  thirty-fifteen = Split480.chart then H.thirty-fifteen

  thirty-one-sixteen : GroupEquiv (ℤGroup ⊕ C 480 ⊕ C 2) (π'Gr 30 (S₊∙ 16))
  thirty-one-sixteen = (idGroupEquiv pair Split480.chart) then H.thirty-one-sixteen

  stable : (k : ℕ) → GroupEquiv (C 480 ⊕ C 2) (Stable 15 k)
  stable k = Split480.chart then H.stable k
