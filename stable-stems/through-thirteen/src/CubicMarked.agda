{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module CubicMarked where

-- A component, rather than a particular path, suffices here:
-- the coextension takes values in a homotopy group and Spans is a proposition.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import ElevenCubic using (A)
open import ElevenThreePrimary using (Root)
open import ElevenAttaching using (Null; Spans; module With; module FromCubic)
import CubicAttachingNull
import ElevenCanonicalTwo

abstract
  component : ST.∥ Null ∥₂
  component = ST.map (λ h x i → fst (h i) x) CubicAttachingNull.pointed

value : fst A
value = ST.rec ST.squash₂ With.x component

abstract
  spans : Spans value
  spans = ST.elim {B = λ s → Spans (ST.rec ST.squash₂ With.x s)}
    (λ _ → isProp→isSet T.squash₁) With.spans component

root : Root
root = FromCubic.root value spans

module Integral = ElevenCanonicalTwo.Integral root
