{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module OctonionicTestClient where

open import Cubical.Foundations.Equiv using (_≃_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import StemSeven.SeventhStem using (K; AtOne)
open import BS3Seventh using (σ)
open import StableStems.OctonionicTest using (MultiplicationLaw; generator-test)

octonionic-generator : AtOne K σ ≃ ((¬ MultiplicationLaw 80) × (¬ MultiplicationLaw 48))
octonionic-generator = generator-test
