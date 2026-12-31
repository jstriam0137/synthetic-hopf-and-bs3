{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ExactSectionImage where

-- A section of H killed by g puts the whole g-image in the
-- preceding image. The chart keeps the section as its first axis.
open import Cubical.Foundations.Prelude
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import StemSeven.TorsionTransfer using (Comm)
import ProductLift
open IsGroupHom

module At {A G Y D : Group₀} (c : Comm G)
  (u : GroupHom A G) (f : GroupHom G Y)
  (cover : (x : fst G) → isInKer f x → isInIm u x)
  (kill : (a : fst A) → isInKer f (fst u a))
  (g : GroupHom G D) (s : GroupHom Y G)
  (read : (y : fst Y) → fst f (fst s y) ≡ y)
  (dead : (y : fst Y) → isInKer g (fst s y)) where

  private
    module B = GroupStr (snd G)
    module V = GroupStr (snd Y)
    module P = GroupStr (snd D)

  abstract
    descend : (x : fst G) → isInIm (compGroupHom u g) (fst g x)
    descend x = T.map (λ { (w , p) → w ,
      cong (fst g) p ∙ pres· (snd g) (B.inv v) x
      ∙ cong (P._· fst g x) (presinv (snd g) v ∙ cong P.inv (dead (fst f x))
        ∙ sym (P.·IdR _) ∙ P.·InvL _) ∙ P.·IdL _ }) (cover z zero)
      where
      z v : fst G
      v = fst s (fst f x)
      z = B.inv v B.· x
      zero : isInKer f z
      zero = pres· (snd f) (B.inv v) x ∙ cong (V._· fst f x)
        (presinv (snd f) v ∙ cong V.inv (read (fst f x))) ∙ V.·InvL _

  module Mono (mono : isInjective u) where
    private module L = ProductLift.Split c f s u (λ y p → sym (read y) ∙ p) mono kill cover (λ x → T.∣ fst f x , read (fst f x) ∣₁)

    chart : GroupEquiv (DirProd Y A) G
    chart = L.chart
    abstract
      first : (y : fst Y) → fst (fst chart) (y , GroupStr.1g (snd A)) ≡ fst s y
      first y = cong (fst s y B.·_) (pres1 (snd u)) ∙ B.·IdR _

      second : (a : fst A) → fst (fst chart) (V.1g , a) ≡ fst u a
      second a = cong (B._· fst u a) (pres1 (snd s)) ∙ B.·IdL _
