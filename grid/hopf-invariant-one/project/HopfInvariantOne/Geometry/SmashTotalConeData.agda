{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashTotalConeData where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Path using (compPathlEquiv)
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base using (cofib∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_; _⋀∙_)
import HopfInvariantOne.Geometry.PointedPushout as Push
import HopfInvariantOne.Geometry.PointedPushoutNull as Null
import HopfInvariantOne.Geometry.PointedPushoutNaturality as Post
import HopfInvariantOne.Geometry.CofiberCounitNaturality as Cof
import HopfInvariantOne.Geometry.SmashStaircase as Grid

module SquareData {ℓ : Level} {A B C D : Pointed ℓ}
  (f : A →∙ B) (g : A →∙ C) (u : B →∙ D) (v : C →∙ D)
  (s : u ∘∙ f ≡ v ∘∙ g) where
  private module P = Push.Universal f g using (P; rec)
  arms : Push.Cocone f g D
  arms = u , v , s
  attachment = P.rec D arms
  Q = cofib∙ (attachment .fst)
  module At (Z : Pointed ℓ) where
    private module N = Null.Construction f g Z using (normal-glue; null-data-iso)
    private module R = Post.Construction f g using (post; rec-post)
    seam : (m : D →∙ Z) → (m ∘∙ u) ∘∙ f ≡ (m ∘∙ v) ∘∙ g
    seam m = (∘∙-assoc m u f ∙ cong (m ∘∙_) s) ∙ sym (∘∙-assoc m v g)
    Left : (m : D →∙ Z) → Type ℓ
    Left m = m ∘∙ u ≡ const∙ B Z
    Right : (m : D →∙ Z) → Type ℓ
    Right m = m ∘∙ v ≡ const∙ C Z
    Mixed : (m : D →∙ Z) → Left m → Right m → Type ℓ
    Mixed m l r = seam m ≡ N.normal-glue (m ∘∙ u) (m ∘∙ v) l r
    Data : Type ℓ
    Data = Σ[ m ∈ (D →∙ Z) ] Σ[ l ∈ Left m ] Σ[ r ∈ Right m ] Mixed m l r
    private
      fiber : (m : D →∙ Z) → Iso (Σ[ l ∈ Left m ] Σ[ r ∈ Right m ] Mixed m l r)
        (m ∘∙ attachment ≡ const∙ P.P Z)
      fiber m = compIso (N.null-data-iso (R.post m arms))
        (equivToIso (compPathlEquiv (sym (R.rec-post m arms))))
    mapping : Iso Data (Q →∙ Z)
    mapping = compIso (Σ-cong-iso-snd fiber) (Cof.pointedConeMappingIso attachment Z)
    extend = Iso.fun mapping
    read = Iso.inv mapping
    read-extend : (c : Data) → read (extend c) ≡ c
    read-extend = Iso.ret mapping
    extend-read : (h : Q →∙ Z) → extend (read h) ≡ h
    extend-read = Iso.sec mapping
    agrees : (h k : Q →∙ Z) → read h ≡ read k → h ≡ k
    agrees h k path = sym (extend-read h) ∙ cong extend path ∙ extend-read k

module Smash {ℓ : Level} {A B C D : Pointed ℓ} (f : A →∙ B) (g : C →∙ D) =
  SquareData (idfun∙ A ⋀→∙ g) (f ⋀→∙ idfun∙ C) (f ⋀→∙ idfun∙ D) (idfun∙ B ⋀→∙ g) (Grid.smash-square f g)
