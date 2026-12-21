{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FillingCharts where

-- Normalize the bit in the η-reading to zero. The resulting family
-- of charts has six distinct members. Every member can be realized
-- by translating any given pair of geometric fillings.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; invEquiv; equivToIso)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Fin.Base using (Fin; fzero)
open import Cubical.Data.Fin.Properties using (Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sigma using (_×_; ≡-×; prodIso)
import Cubical.HITs.PropositionalTruncation as T
open import JamesFillingAction using (Loop; module Quadratic; module Cubic)
open import QuadraticFillingChoices using (quadratic)
open import CubicFillingChoices using (cubic)
open import ChosenCharts using (All)
open import LiftChartSection using (Data; assemble; recover; section)
import NineDetector
import CubicGenerator
import ElevenQuadratic as Q
import ElevenAttaching as R

six : T.∥ Fin 6 ≃ Data ∥₁
six = T.map2 (λ e f → compEquiv (invEquiv (isoToEquiv (Iso-Fin×Fin-Fin· {2} {3})))
  (isoToEquiv (prodIso (equivToIso e) (equivToIso f)))) NineDetector.two CubicGenerator.Fibre.three

read : Q.Null → R.Null → Data
read p q = snd (quadratic p) , cubic q

charts : Q.Null → R.Null → All
charts p q = assemble (read p q)

opaque
  separates : (u v : Data) → assemble u ≡ assemble v → u ≡ v
  separates u v t = sym (section u) ∙ cong recover t ∙ section v

  varies : (p : Q.Null) (q : R.Null) (u : Data) →
    T.∥ Σ[ l ∈ Loop × Loop ] charts (Quadratic.move p (fst l)) (Cubic.move q (snd l))
      ≡ assemble u ∥₁
  varies p q (c , w) = T.map2
    (λ { (l , _ , s) (k , t) → (l , k) , cong assemble (≡-× (cong snd s) t) })
    (QuadraticFillingChoices.varies p (fzero , c)) (CubicFillingChoices.varies q w)

  realizes : (u : Data) → T.∥ Σ[ p ∈ Q.Null ] Σ[ q ∈ R.Null ] charts p q ≡ assemble u ∥₁
  realizes (c , w) = T.map2
    (λ { (p , s) (q , t) → p , q , cong assemble (≡-× (cong snd s) t) })
    (QuadraticFillingChoices.onto (fzero , c)) (CubicFillingChoices.onto w)
