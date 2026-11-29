{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module CheckBrunerie where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ ; suc ; _+_)
open import Cubical.Data.Int.Base using (ℤ)
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap
open import Cubical.Homotopy.Whitehead
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
import HopfKernel.Brunerie as B

module _ (r : ℕ) where
  private
    k = suc r + suc r
    S = S₊∙ (suc (suc r))
    G = π'Gr k S
    E = suspMapπ'Hom {A = S} k
    w = ST.∣ [ idfun∙ S ∣ idfun∙ S ] ∣₂

  exact : (x : fst G) →
    let multiples = PT.∥ Σ[ m ∈ ℤ ] (m ℤ[ G ]· w) ≡ x ∥₁
    in (isInKer E x → multiples) × (multiples → isInKer E x)
  exact x = B.Critical.kernel→multiple r x , B.Critical.multiple→kernel r x

  onto : isSurjective E
  onto = B.Critical.suspension-onto r

quaternionic : (x : π' 7 (S₊∙ 4)) →
  isInKer (suspMapπ'Hom 6) x →
    PT.∥ Σ[ m ∈ ℤ ] (m ℤ[ π'Gr 6 (S₊∙ 4) ]·
      ST.∣ [ idfun∙ (S₊∙ 4) ∣ idfun∙ (S₊∙ 4) ] ∣₂) ≡ x ∥₁
quaternionic = B.Quaternionic.kernel→multiple

octonionic : (x : π' 15 (S₊∙ 8)) →
  isInKer (suspMapπ'Hom 14) x →
    PT.∥ Σ[ m ∈ ℤ ] (m ℤ[ π'Gr 14 (S₊∙ 8) ]·
      ST.∣ [ idfun∙ (S₊∙ 8) ∣ idfun∙ (S₊∙ 8) ] ∣₂) ≡ x ∥₁
octonionic = B.Octonionic.kernel→multiple

