{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module SixthRimReadout where

-- Reading the suspended right axis of the relative James fibre.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; Susp∙; suspFun; suspFunComp)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import SixthRimBase using (module M)
open import SixthRimSection using (module R; j; fold)
open import SuspendedClasses using (normalize; pointed)
open ST using (∣_∣₂)
open IsGroupHom

F = π'Gr 22 M.Q.fib
K = π'Gr 22 (S₊∙ 16)
D = π'Gr 23 (S₊∙ 17)
q = π'∘∙Hom 22 j
E = suspMapπ'Hom {A = S₊∙ 16} 22

module On (p : fold north ≡ north) where
  private
    h : Susp∙ (typ R.Q) →∙ S₊∙ 17
    h = fold , p
    post = π'∘∙Hom 23 h
    l = compGroupHom (suspMapπ'Hom {A = R.Q} 22) post
  read : GroupHom F D
  read = compGroupHom q l

  abstract
    section : (v : S₊∙ 16 →∙ M.Q.fib) →
      fold ∘ suspFun (fst (j ∘∙ v)) ≡ idfun _ → (z : fst K) →
      fst read (fst (π'∘∙Hom 22 v) z) ≡ fst E z
    section v e = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong (fst post) (cong ∣_∣₂ (sym (normalize 22 (j ∘∙ (v ∘∙ g)))))
      ∙ pointed (isConnectedSubtr 3 15 (sphereConnected 17))
        (h ∘∙ (suspFun (fst (j ∘∙ (v ∘∙ g))) , refl)) (suspFun (fst g) , refl)
        (cong (fold ∘_) (suspFunComp (fst (j ∘∙ v)) (fst g)) ∙ cong (_∘ suspFun (fst g)) e)
      ∙ cong ∣_∣₂ (normalize 22 g)
