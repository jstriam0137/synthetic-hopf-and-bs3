{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStems.OctonionicTest where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; propBiimpl→Equiv)
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (¬_; isProp¬)
open import StemSeven.SeventhStem using (K; AtOne)
import StemSeven.Client as Mark
import BS3Seventh as BS³
open import BS3OctonionicLaw public using (LawAt; MultiplicationLaw; module Bottom; module Faces)
import BS3OctonionicLaw as L

-- Each obstruction concerns one coherent homotopy on the whole product S⁷ × S⁷.
-- The coordinate charts are the ones obtained from the BS³-induced multiplication.
generator-test : AtOne K BS³.σ ≃ ((¬ MultiplicationLaw 80) × (¬ MultiplicationLaw 48))
generator-test = propBiimpl→Equiv (Mark.unique K BS³.σ) (isProp× (isProp¬ _) (isProp¬ _))
  (λ a → let p , q = fst BS³.generator-criterion a in
    (λ h → p (L.extend 80 h)) , (λ h → q (L.extend 48 h)))
  (λ { (p , q) → invEq BS³.generator-criterion
    ((λ e → p (L.read 80 e)) , (λ e → q (L.read 48 e))) })
