{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.CartesianLoopIncidenceChart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
import HopfInvariantOne.Continuation.CartesianCofiberEquivalence as Cart
import HopfInvariantOne.Continuation.CartesianLoopIncidence as Geom

module At {ℓ : Level} {Z W : Pointed ℓ} (E : typ Z → pt W ≡ pt W) (zero : E (pt Z) ≡ refl)
  {A B C D : Type ℓ} (f : A → B) (g : C → D) where
  private module Lo = Geom.At E zero
  module X = Cart.At f g
  module I = Lo.AtCell f g
  private module Q = X.X.Into W

  read-output : (d : Q.Fields) → Iso.fun Q.total-mapping d ≡ Iso.fun Q.tensor-mapping d ∘∙ X.forward
  read-output d = cong (Iso.fun Q.total-mapping) (sym (Iso.ret Q.tensor-mapping d))
    ∙ X.represents (Iso.fun Q.tensor-mapping d)

  module Right {C′ : Type ℓ} (h : C′ → C) (u : Cart.At.X.tensor f h →∙ Z) where
    private
      module Y = Cart.At f h
      module P = Y.X.Into Z
      x = Iso.inv P.tensor-mapping u
      module N = I.Right.On h x
    differential = Iso.fun Q.tensor-mapping (I.fields N.normal)
    square : Lo.Raise.up (u ∘∙ Y.forward) ∘∙ I.Right.boundary h ≡ differential ∘∙ X.forward
    square = cong (λ k → Lo.Raise.up k ∘∙ I.Right.boundary h) (sym (Y.represents u))
      ∙ N.computed ∙ read-output (I.fields N.normal)

  module Left {A′ : Type ℓ} (h : A′ → A) (u : Cart.At.X.tensor h g →∙ Z) where
    private
      module Y = Cart.At h g
      module P = Y.X.Into Z
      x = Iso.inv P.tensor-mapping u
      module N = I.Left.On h x
    differential = Iso.fun Q.tensor-mapping (I.fields N.normal)
    square : Lo.Raise.up (u ∘∙ Y.forward) ∘∙ I.Left.boundary h ≡ differential ∘∙ X.forward
    square = cong (λ k → Lo.Raise.up k ∘∙ I.Left.boundary h) (sym (Y.represents u))
      ∙ N.computed ∙ read-output (I.fields N.normal)
