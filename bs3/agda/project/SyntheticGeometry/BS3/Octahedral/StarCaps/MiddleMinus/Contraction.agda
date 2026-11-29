{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}

module SyntheticGeometry.BS3.Octahedral.StarCaps.MiddleMinus.Contraction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
import Cubical.HITs.Pushout.Base as Pushout
import SyntheticGeometry.Cellular.FlagPresentation as P
open import SyntheticGeometry.Cellular.FreeCells
open import SyntheticGeometry.BS3.Cellular.ConeCells
import SyntheticGeometry.BS3.Octahedral.StarCaps.MiddleMinus.Presentation as Q
open import SyntheticGeometry.BS3.Octahedral.StarCaps.MiddleMinus.Cells
open import SyntheticGeometry.BS3.Octahedral.StarCaps.MiddleMinus.Normalization

module Evaluation {ℓ : Level} (Y : Type ℓ) where
  module C = Maps Y
  abstract
    equivalence : (Q.Cap → Y) ≃ Y
    equivalence = compEquiv C.maps-code-equiv
      (compEquiv (isoToEquiv (normalization-Iso Y)) (Σ-contractSnd λ _ → isContrUnit))
    beta : (h : Q.Cap → Y) → fst equivalence h ≡ h Q.root
    beta h = normalization-vertex (fst C.maps-code-equiv h) ∙ C.maps-code-vertex h

abstract
  cap-contractible : isContr Q.Cap
  cap-contractible .fst = Q.root
  cap-contractible .snd x = cong (λ h → h x)
    (sym (retEq E (λ _ → Q.root))
      ∙ cong (invEq E) (Evaluation.beta Q.Cap (λ _ → Q.root)
        ∙ sym (Evaluation.beta Q.Cap (idfun Q.Cap)))
      ∙ retEq E (idfun Q.Cap))
    where
    E : (Q.Cap → Q.Cap) ≃ Q.Cap
    E = Evaluation.equivalence Q.Cap
