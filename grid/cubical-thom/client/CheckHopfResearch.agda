{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module CheckHopfResearch where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Foundations.Pointed using (idfun∙)
open import Cubical.Data.Int.Base using (ℤ ; pos)
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap
open import Cubical.Homotopy.Whitehead
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_)
import CheckThom as T
import CheckBrunerie as B

quaternionic :
  (invEq (fst T.H⁴.upper) (T.H⁴.lower .fst .fst (pos 1) ⌣ T.H⁴.lower .fst .fst (pos 1)) ≡ pos 1)
  × ((x : π' 7 (S₊∙ 4)) → isInKer (suspMapπ'Hom 6) x →
      PT.∥ Σ[ m ∈ ℤ ] (m ℤ[ π'Gr 6 (S₊∙ 4) ]·
          ST.∣ [ idfun∙ (S₊∙ 4) ∣ idfun∙ (S₊∙ 4) ] ∣₂) ≡ x ∥₁)
quaternionic = T.quaternionic-coefficient , B.quaternionic

octonionic :
  (invEq (fst T.O⁸.upper) (T.O⁸.lower .fst .fst (pos 1) ⌣ T.O⁸.lower .fst .fst (pos 1)) ≡ pos 1)
  × ((x : π' 15 (S₊∙ 8)) → isInKer (suspMapπ'Hom 14) x →
      PT.∥ Σ[ m ∈ ℤ ] (m ℤ[ π'Gr 14 (S₊∙ 8) ]·
          ST.∣ [ idfun∙ (S₊∙ 8) ∣ idfun∙ (S₊∙ 8) ] ∣₂) ≡ x ∥₁)
octonionic = T.octonionic-coefficient , B.octonionic

