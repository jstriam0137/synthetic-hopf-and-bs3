{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FifthMooreColumns where

-- Double suspension puts the incidence-five pair in the cone range.
-- The adjacent sphere terms have exponents (2,240), (2,2) and (6,2).
-- The incidence is immaterial for these bounds.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; compEquiv)
open import Cubical.Foundations.Univalence using (ua)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (Susp; Susp∙; suspFun; suspFun∙; north)
import Cubical.HITs.Pushout as P
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'Gr)
import Cubical.Algebra.Group.Base
open import RelativeMultiple using (Killed; Divisible)
open import PrimeTransfer using (Reduced)
open import PrimaryHeight using (cancel)
open import StemSeven.TorsionTransfer using (inverse)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ChosenCharts using (C; K; module All)
open import RimProjection using (complete)
open import PeriodCharts using (along; both; period; times)
open import EighthClassification using (eighth-stem)
open import MarkedSeventh using (seventh-stem)
import CofibrePowers as B
import ConeSuspensionBottom as Cone

module At (f : S₊∙ 9 →∙ S₊∙ 9) where
  Y = Susp∙ (Susp (P.cofib (fst f)))
  A = π'Gr 18 Y
  D = π'Gr 19 Y
  R = π'Gr 20 Y
  private
    module U = All complete using (nine)
    g = suspFun∙ (fst f)
    h = suspFun∙ (fst g)
    Z = P.cofib (fst h)
    module V = Cone.Under f using (module Comparison; along)
    module W = Cone.Under g using (module Comparison; along)

    abstract
      compare : T.∥ typ Y ≃ Z ∥₁
      compare = T.map2 (λ a b → compEquiv
        (Cubical.Foundations.Univalence.pathToEquiv (cong Susp (ua (fst (V.Comparison.e a)))))
        (fst (W.Comparison.e b))) (V.along g refl) (W.along h refl)

      low : isConnected 2 Z
      low = isConnectedSubtr 2 10 (isConnectedCofib 10 {f = fst h}
        (isConnectedFunCancel' (fst h) (λ _ → tt) 11
          (isConnected→isConnectedFun 12 (sphereConnected 11))
          (isConnected→isConnectedFun 11 (isConnectedSubtr 11 1 (sphereConnected 11)))))

      klein : Killed 2 K
      klein = both {C 2} {C 2} 2 (period 1 1) (period 1 1)

    module E = B.Cone 18 10 10 refl h
      (isConnectedSubtr 11 1 (sphereConnected 11)) (isConnectedSubtr 11 1 (sphereConnected 11)) low
      using (quotient)
    module F = B.Cone 19 11 10 refl h (isConnectedSubtr 11 1 (sphereConnected 11)) (sphereConnected 11) low
      using (quotient)

    module H = B.Cone 20 11 11 refl h (sphereConnected 11) (sphereConnected 11) low using (quotient)

    abstract
      previous : Killed 480 A
      previous x = T.rec (S.squash₂ _ _) (λ e → B.along 18 480 e (E.quotient 2 240
        (B.based 18 2 {X = S₊∙ 11} (isConnectedSubtr 2 10 (sphereConnected 11))
          (along 2 (eighth-stem 1) klein))
        (B.based 18 240 {X = S₊∙ 12} (isConnectedSubtr 2 11 (sphereConnected 12))
          (along 240 (seventh-stem 3) (period 239 1)))) north x) compare

  abstract
    four : Killed 4 D
    four x = T.rec (S.squash₂ _ _) (λ e → B.along 19 4 e (F.quotient 2 2
        (B.based 19 2 {X = S₊∙ 11} (isConnectedSubtr 2 10 (sphereConnected 11))
          (along 2 (U.nine 0) (both {C 2} {K} 2 (period 1 1) klein)))
        (B.based 19 2 {X = S₊∙ 12} (isConnectedSubtr 2 11 (sphereConnected 12))
          (along 2 (eighth-stem 2) klein))) north x) compare

    twelve : Killed 6 (π'Gr 20 (S₊∙ 11)) → Killed 12 R
    twelve six x = T.rec (S.squash₂ _ _) (λ e → B.along 20 12 e (H.quotient 6 2
      (B.based 20 6 {X = S₊∙ 11} (isConnectedSubtr 2 10 (sphereConnected 11)) six)
      (B.based 20 2 {X = S₊∙ 12} (isConnectedSubtr 2 11 (sphereConnected 12))
        (along 2 (U.nine 1) (both {C 2} {K} 2 (period 1 1) klein)))) north x) compare

    reduced : Reduced 5 A
    reduced x t = cancel {A} 5 96 (inverse 5 96 1 19 refl) _ t
      (sym (multiply A x 96 5) ∙ previous x)

    bound : Killed 20 D
    bound = times {A = D} 5 4 four

    divide : Divisible 5 D
    divide x = T.∣ x , cong (Cubical.Algebra.Group.Base.GroupStr._·_ (snd D) x) (four x)
      ∙ Cubical.Algebra.Group.Base.GroupStr.·IdR (snd D) x ∣₁
