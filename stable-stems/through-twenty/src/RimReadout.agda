{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimReadout where

-- The marked axis reads as suspension. The seven-dimensional rim
-- maps to zero on every precomposite, before any primary splitting.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north; Susp∙; suspFun; suspFunComp)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemSeven.JamesReading using (module M)
open import SuspendedClasses using (normalize; pointed)
import RimSphere as R
import RimRetraction as Axis
import StemSeven.EtaPre as Pre
open ST using (∣_∣₂)
open IsGroupHom

H = π'Gr 9 M.Q.fib
j : M.Q.fib →∙ R.Q
fst j = P.inr
snd j = sym (cong (fst j) (snd M.rim)) ∙ sym (P.push (pt (S₊∙ 7)))
r = π'∘∙Hom 9 M.rim

module Degree (n : ℕ) where
  F = π'Gr (suc n) M.Q.fib
  K = π'Gr (suc n) (S₊∙ 10)
  D = π'Gr (suc (suc n)) (S₊∙ 11)
  q = π'∘∙Hom (suc n) j
  E = suspMapπ'Hom {A = S₊∙ 10} (suc n)

  private
    abstract
      zero : (u : π' (suc (suc n)) (S₊∙ 7)) → isInKer q (fst (π'∘∙Hom (suc n) M.rim) u)
      zero = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        pointed (isConnectedSubtr 3 8 R.connected) (j ∘∙ (M.rim ∘∙ g)) (const∙ _ _)
          (funExt λ x → sym (P.push (fst g x)))

  module On (p : Axis.fold north ≡ north) where
    private
      h : Susp∙ (typ R.Q) →∙ S₊∙ 11
      h = Axis.fold , p
      post = π'∘∙Hom (suc (suc n)) h
      l = compGroupHom (suspMapπ'Hom {A = R.Q} (suc n)) post
    read : GroupHom F D
    read = compGroupHom q l

    abstract
      kill : (u : π' (suc (suc n)) (S₊∙ 7)) → isInKer read (fst (π'∘∙Hom (suc n) M.rim) u)
      kill u = cong (fst l) (zero u) ∙ pres1 (snd l)

      rim : (z : S₊∙ (suc n) →∙ S₊∙ 9) (x : π' 10 (S₊∙ 7)) →
        isInKer read (fst (Pre.With.At.by z M.Q.fib) (fst r x))
      rim z x = cong (fst read) (sym (Pre.With.commute z M.rim x))
        ∙ cong (fst l) (zero (fst (Pre.With.At.by z (S₊∙ 7)) x)) ∙ pres1 (snd l)

      section : (v : S₊∙ 10 →∙ M.Q.fib) →
        Axis.fold ∘ suspFun (fst (j ∘∙ v)) ≡ idfun _ → (z : fst K) →
        fst read (fst (π'∘∙Hom (suc n) v) z) ≡ fst E z
      section v e = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
        cong (fst post) (cong ∣_∣₂ (sym (normalize (suc n) (j ∘∙ (v ∘∙ g)))))
        ∙ pointed (isConnectedSubtr 3 9 (sphereConnected 11))
          (h ∘∙ (suspFun (fst (j ∘∙ (v ∘∙ g))) , refl)) (suspFun (fst g) , refl)
          (cong (Axis.fold ∘_) (suspFunComp (fst (j ∘∙ v)) (fst g)) ∙ cong (_∘ suspFun (fst g)) e)
        ∙ cong ∣_∣₂ (normalize (suc n) g)

open Degree 15 public
