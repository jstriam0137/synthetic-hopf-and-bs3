{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module MooreHalfNullity where

-- Extend Moore halves along any precomposition while retaining
-- a specified vanishing after the Hopf map and one suspension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq)

open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_; Σ-syntax)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST

open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import HopfLiftDesuspension using (suspend-composite-at)

import StemSeven.EtaPre as Pre
open import Cubical.Foundations.HLevels using (isProp×; isSetΣSndProp)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import MooreJamesHalf using (module L; η²)
open import MooreHalfComposition using (module At; module Along)
open import ThirdFirstSuspensions using () renaming (post to eta)
open ST using (∣_∣₂)
open IsGroupHom
module AtDegree (h : L.James) (n : ℕ) where
  module A = At h n
  HalfNull : fst A.G → Type₀
  HalfNull x = Σ[ z ∈ A.Half x ] isInKer (eta (suc (suc n))) (fst z)

module Extend (h : L.James) (n m : ℕ) where
  private module A = At h n
  private module B = At h m
  open Along h n m using (D; product)
  open AtDegree h m using (HalfNull)
  private
    module On (g : S₊∙ (suc m) →∙ S₊∙ (suc n)) where
      Eg = suspMap m g
      EEg = suspMap (suc m) Eg
      pre = Pre.With.At.by Eg (S₊∙ 3)
      upper = Pre.With.At.by Eg (S₊∙ 5)

      outer = Pre.With.At.by EEg (S₊∙ 3)

      abstract
        compare : (y : fst A.Y) →
          fst (eta (suc (suc m))) (fst pre y) ≡ fst outer (fst (eta (suc (suc n))) y)
        compare = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
          (cong (suspMap (suc (suc m))) (sym (∘∙-assoc HopfMap f EEg))
            ∙ suspend-composite-at (suc (suc n)) (suc (suc m)) (HopfMap ∘∙ f) EEg)

        square : (x : fst A.G) → fst upper (fst A.E² x) ≡ fst B.E² (product x ∣ g ∣₂)
        square = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂
          (sym (cong (suspMap (suc m)) (suspend-composite-at n m f g)
            ∙ suspend-composite-at (suc n) (suc m) (suspMap n f) Eg))

        post : (v : fst A.Z) → fst pre (fst A.q v) ≡ fst B.q (fst upper v)
        post = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ∣_∣₂ (∘∙-assoc η² f EEg)

        send : (x : fst A.G) → AtDegree.HalfNull h n x → HalfNull (product x ∣ g ∣₂)
        send x ((y , p , r) , e) = (fst pre y ,
          L.Right.natural (suc m) (suc n) Eg h y ∙ cong (fst upper) p ∙ square x ,
          sym (homPresℤ· pre y (pos 2)) ∙ cong (fst pre) r
            ∙ post (fst A.E² x) ∙ cong (fst B.q) (square x)) ,
          compare y ∙ cong (fst outer) e ∙ pres1 (snd outer)

  abstract
    extend : (x : fst A.G) → AtDegree.HalfNull h n x → (g : fst D) → HalfNull (product x g)
    extend x z = ST.elim (λ _ → isSetΣSndProp
      (isSetΣSndProp ST.squash₂ (λ _ → isProp× (ST.squash₂ _ _) (ST.squash₂ _ _)))
      (λ _ → ST.squash₂ _ _)) (λ g → On.send g x z)
