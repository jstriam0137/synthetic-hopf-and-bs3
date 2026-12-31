{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenHighFive where

-- The stable image of S⁵ is closed under precomposition with any self-map.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
open import Cubical.Data.Nat using (ℕ; suc; zero; _+_; _∸_; +∸)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Cubical.Algebra.Group.MorphismProperties using (compSurjective; GroupEquiv→GroupHom)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (suspFun∙)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isSurjective; GroupEquiv)
open import StableStems.Range using (module Stem; suspension-step)
open import SuspensionComposition using (iterate; raise; module Post)
import IndexedSuspensions as I
open import ReadSuspensions using (on-map)
open IsGroupHom

X = Stem.G 19 25
high = iterate 23 4 41
Image = isInIm high

private
  module A = GroupStr (snd (π'Gr 23 (S₊∙ 5)))
  module B = GroupStr (snd X)
  e = Stem.stabilize 0 22
  g = Stem.stabilize 0 63
  abstract
    onto : isSurjective (iterate 23 23 41)
    onto x = T.∣ fst (fst e) (invEq (fst g) x) ,
      sym (I.Classes.unpack 64 64 _ _ (I.through 0 22 41 (invEq (fst g) x))) ∙ secEq (fst g) x ∣₁

    represent : (h : S₊∙ 65 →∙ S₊∙ 65) (y : π' 24 (S₊∙ 5)) →
      Image (ST.map (_∘∙ h) (fst high y))
    represent h = ST.elim (λ _ → isProp→isSet T.squash₁) λ f →
      T.map (λ { (v , t) → fst (π'∘∙Hom 23 f) v ,
        Post.natural 23 23 4 f 41 v ∙ cong (fst (π'∘∙Hom 64 (raise 23 4 41 f))) t
          ∙ cong (ST.map (_∘∙ h)) (sym (on-map 23 4 41 f)) })
        (onto  ∣ h ∣₂)

abstract
  along : (h : S₊∙ 65 →∙ S₊∙ 65) (x : fst X) →
    Image x → Image (ST.map (_∘∙ h) x)
  along h x = T.rec T.squash₁ λ { (v , t) →
    subst (λ y → Image (ST.map (_∘∙ h) y)) t (represent h v) }

  pre : (h : S₊∙ 64 →∙ S₊∙ 64) (x : fst X) →
    Image x → Image (ST.map (_∘∙ suspFun∙ (fst h)) x)
  pre h = along (suspFun∙ (fst h))

  inverse : (x : fst X) → Image x → Image (B.inv x)
  inverse x = T.map λ { (v , t) → A.inv v , presinv (snd high) v ∙ cong B.inv t }
