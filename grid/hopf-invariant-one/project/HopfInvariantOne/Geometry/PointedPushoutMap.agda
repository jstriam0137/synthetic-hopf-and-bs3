{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Geometry.PointedPushoutMap where

-- The map of actual pointed pushouts induced by a specified map of
-- spans. Both complete pointed squares are used in its glue.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
import HopfInvariantOne.Geometry.PointedPushout as P
import HopfInvariantOne.Geometry.PointedPushoutNaturality as Natural

private variable ℓ : Level

module Construction {A B C A' B' C' : Pointed ℓ}
  (f : A →∙ B) (g : A →∙ C) (f' : A' →∙ B') (g' : A' →∙ C')
  (a : A →∙ A') (b : B →∙ B') (c : C →∙ C')
  (left-square : b ∘∙ f ≡ f' ∘∙ a) (right-square : c ∘∙ g ≡ g' ∘∙ a) where
  module S = P.Universal f g
  module T = P.Universal f' g'
  module N = Natural.Construction f g

  cocone : P.Cocone f g T.P
  cocone = (T.left ∘∙ b) , (T.right ∘∙ c) ,
    (∘∙-assoc T.left b f
     ∙ cong (T.left ∘∙_) left-square
     ∙ sym (∘∙-assoc T.left f' a)
     ∙ cong (_∘∙ a) T.glue
     ∙ ∘∙-assoc T.right g' a
     ∙ cong (T.right ∘∙_) (sym right-square)
     ∙ sym (∘∙-assoc T.right c g))

  map : S.P →∙ T.P
  map = S.rec T.P cocone

  map-left : map ∘∙ S.left ≡ T.left ∘∙ b
  map-left = N.rec-left T.P cocone

  map-right : map ∘∙ S.right ≡ T.right ∘∙ c
  map-right = N.rec-right T.P cocone

  map-glue : N.restrict T.P map ≡ cocone
  map-glue = N.restrict-rec T.P cocone
