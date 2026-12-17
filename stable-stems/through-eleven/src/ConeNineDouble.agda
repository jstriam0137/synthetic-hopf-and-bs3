{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ConeNineDouble where

-- Double the bottom cell of Cη₉. The extension is not chosen globally,
-- and its composite with a map from S¹¹ has only two possible values.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow)
open import LowProducts using (η; η·η)
open import SecondStem using (second-stem; second-stem-at-one)
import EnhancedDegrees
import PostDouble

open PostDouble.Range 1 6 public using (fold; action; degree)
private module Cone = PointedArrow (η 6)
C = Cone.Cofiber
i = Cone.quotient

Di : (D : C →∙ S₊∙ 9) → Type₀
Di D = D ∘∙ i ≡ fold

abstract
  exists : PT.∥ Σ[ D ∈ (C →∙ S₊∙ 9) ] Di D ∥₁
  exists = PT.map (λ h → Cone.specified-extension fold h , Cone.specified-extension-codomain fold h)
    (Iso.fun (ST.PathIdTrunc₀Iso {a = fold ∘∙ η 6} {b = const∙ _ _})
      (action ∣ η 6 ∣₂ ∙ EnhancedDegrees.first 6 _))

  cases : (w : S₊∙ 11 →∙ S₊∙ 9) → (∣ w ∣₂ ≡ 1π' 11) ⊎ (∣ w ∣₂ ≡ ∣ η 6 ∘∙ η 7 ∣₂)
  cases w = let e = fst (second-stem 5) in subst Choices (secEq e ∣ w ∣₂)
    (ℤ/2-elim {A = λ b → Choices (fst e b)}
      (inl (IsGroupHom.pres1 (snd (second-stem 5))))
      (inr (second-stem-at-one 5 ∙ sym (η·η 5))) (invEq e ∣ w ∣₂))
    where
    Choices : π' 11 (S₊∙ 9) → Type₀
    Choices x = (x ≡ 1π' 11) ⊎ (x ≡ ∣ η 6 ∘∙ η 7 ∣₂)
