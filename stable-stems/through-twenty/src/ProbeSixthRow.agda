{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbeSixthRow where

-- Column six cancels the obstruction detected by Sq².
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import AdamsTerms using (H; module At)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺)
import ProbeAdem

open import TowerProbe using (G; v)
open import TowerProbeEquations using (module C)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺Hom)
import ProbeRows
open IsGroupHom
private
  module A = ProbeAdem.Sixth G
  module L = AbGroupStr (snd (H G 61))
  module B = AbGroupStr (snd (H G 62))
  b = SqRed⁺ 59 1 (SqRed⁺ 51 8 ∣ v ∣₂)
  q = ProbeRows.q

abstract
  first : SqRed⁺ 60 1 C.augmented ≡ SqRed⁺ 60 1 C.m
  first = pres· (snd (SqRed⁺Hom {A = G} 60 1)) b C.m
    ∙ cong (L._+ SqRed⁺ 60 1 C.m) (A.first ∣ v ∣₂) ∙ L.+IdL _

  second : SqRed⁺ 60 2 C.augmented ≡ SqRed⁺ 55 7 C.h
  second = pres· (snd (SqRed⁺Hom {A = G} 60 2)) b C.m
    ∙ cong₂ B._+_ (A.second ∣ v ∣₂) ProbeRows.second
    ∙ cong (q B.+_) (B.+Comm _ q) ∙ B.+Assoc _ _ _
    ∙ cong (B._+ SqRed⁺ 55 7 C.h) (At.red-two G 62 q) ∙ B.+IdL _
