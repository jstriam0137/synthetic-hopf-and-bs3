{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LoopTrackSum where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomFun∙)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙; left-inclusion; right-inclusion)
open import AdamsTerms using (H)
open IsGroupHom

-- Add the adjoint of a suspended class to the supplied nullhomotopy.
-- This retains the underlying map and adds exactly the loop reading.
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.HITs.Susp.Base using (Susp∙)
open import MarkedAdjointBoundary using (adj)
open import ReflectedCoextension using (point)
import RelativeTrackAction
import DiagonalRestriction
import LoopIncidence

module Along {A L : Pointed₀} (q : A →∙ L) (X : Pointed₀) (n : ℕ)
  (c : isConnected (2 + n) (typ X)) (v : Susp∙ (typ X) →∙ L) (u : X →∙ fiber∙ q) where
  open LoopIncidence.Along {U = X} q v public using (j)
  private
    z : typ X → fst q (pt A) ≡ pt L
    z x = sym (fst (adj v) x ∙ sym (snd q))
    zero : z (pt X) ≡ snd q
    zero = cong (λ l → sym (l ∙ sym (snd q))) (snd (adj v)) ∙ cong sym (sym (lUnit (sym (snd q))))
    module R = RelativeTrackAction.Over q X z zero using (act; left; raw; right)
    P = Product∙ X X
    pair : P →∙ Product∙ (fiber∙ q) X
    pair = (λ { (x , y) → fst u x , y }) , λ i → snd u i , pt X
    w = R.act ∘∙ pair
    diag : X →∙ P
    diag = (λ x → x , x) , refl
    i = left-inclusion X X
    k = right-inclusion X X

  p : fiber∙ q →∙ A
  p = fst , refl
  shift = w ∘∙ diag

  abstract
    projects : isConnected 3 (typ A) → T.∥ p ∘∙ shift ≡ p ∘∙ u ∥₁
    projects h = Iso.fun ST.PathIdTrunc₀Iso (point h (p ∘∙ shift) (p ∘∙ u) refl)

    formula : (r : ℕ) (h : 2 + r ≤ suc n + suc n) (a : fst (H (fiber∙ q) r)) →
      coHomFun∙ r shift a ≡ AbGroupStr._+_ (snd (H X r)) (coHomFun∙ r u a) (coHomFun∙ r j a)
    formula r h a = sym (Functor.compose ℤ/2 r diag w a) ∙ DiagonalRestriction.At.With.formula X n c r h b
      ∙ cong₂ (AbGroupStr._+_ (snd (H X r)))
        (Functor.compose ℤ/2 r i w a ∙ Functor.homotopy ℤ/2 r (w ∘∙ i) u (λ x → R.left (fst u x)) a)
        (Functor.compose ℤ/2 r k w a ∙ Functor.homotopy ℤ/2 r (w ∘∙ k) j
          (λ x → cong (λ y → R.raw y x) (snd u) ∙ R.right x) a)
      where
      b : fst (H P r)
      b = coHomFun∙ r w a
