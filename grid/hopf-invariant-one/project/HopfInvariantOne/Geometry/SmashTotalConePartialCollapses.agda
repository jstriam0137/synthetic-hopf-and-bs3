{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Geometry.SmashTotalConePartialCollapses where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Pushout.Base using (cofib∙; inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.NaturalSmashCofiber as Smash
import HopfInvariantOne.Geometry.SmashPushoutProduct as Product
import HopfInvariantOne.Geometry.PointedPushout as P

module At {ℓ : Level} {A B C D : Pointed ℓ} (f : A →∙ B) (g : C →∙ D) where
  private
    a = idfun∙ A ⋀→∙ g
    b = f ⋀→∙ idfun∙ C
    module O = Product.Construction.Orders f g using (module First; second-collapse)
    module L = Smash.Right A g using (forward; forward-quotient)
    module R = Smash.Left f C using (forward; forward-quotient)
  Latching = P.PointedPushout a b
  Cf = cofib∙ (f .fst)
  Cg = cofib∙ (g .fst)
  private
    second : Latching →∙ cofib∙ (a .fst)
    second = O.second-collapse , Cof.PointedArrow.quotient a .snd
    first : Latching →∙ cofib∙ (b .fst)
    first = O.First.collapse , refl
  left : Latching →∙ A ⋀∙ Cg
  left = L.forward ∘∙ second
  right : Latching →∙ Cf ⋀∙ C
  right = R.forward ∘∙ first
  left-on-AD : (x : typ (A ⋀∙ D)) → left .fst (inl x) ≡ (idfun∙ A ⋀→∙ Cof.PointedArrow.quotient g) .fst x
  left-on-AD x i = L.forward-quotient i .fst x
  left-on-BC : (x : typ (B ⋀∙ C)) → left .fst (inr x) ≡ pt (A ⋀∙ Cg)
  left-on-BC x = L.forward .snd
  left-seam : (x : typ (A ⋀∙ C)) → cong (left .fst) (push x) ≡ cong (L.forward .fst) (sym (push x))
  left-seam x = refl
  right-on-AD : (x : typ (A ⋀∙ D)) → right .fst (inl x) ≡ pt (Cf ⋀∙ C)
  right-on-AD x = R.forward .snd
  right-on-BC : (x : typ (B ⋀∙ C)) → right .fst (inr x) ≡ (Cof.PointedArrow.quotient f ⋀→∙ idfun∙ C) .fst x
  right-on-BC x i = R.forward-quotient i .fst x
  right-seam : (x : typ (A ⋀∙ C)) → cong (right .fst) (push x) ≡ cong (R.forward .fst) (push x)
  right-seam x = refl
