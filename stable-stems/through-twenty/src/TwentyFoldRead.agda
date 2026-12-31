{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TwentyFoldRead where

-- Read just the chosen nullhomotopy of Sq⁴ from the relative stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Bool.Base using (Bool)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt)
open import HopfInvariantOne.Geometry.FiniteEMTower using (Observations)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (Sq⁺∙)
open import StableProfiles using (P3)
open import TwentyRelativeDomain using (coordinates)
import TwentyRelativeDomain

module On (λ₆ : Bool) (X : Pointed₀) (o : Observations X (coordinates P3)) where
  module C = TwentyRelativeDomain.On λ₆ X o
  private
    s = Sq⁺∙ 60 4
    a = snd C.m
    b = cong (fst s) a

  read : C.next →∙ fiber∙ s
  read .fst z = fst C.m (fst (fst z)) , λ i → snd z i (9 , tt)
  read .snd = cong (λ p → fst C.m (pt X) , p) (sym (lUnit (b ∙ snd s)))
    ∙ ΣPathP (a , λ i → compPath-filler' b (snd s) (~ i))
