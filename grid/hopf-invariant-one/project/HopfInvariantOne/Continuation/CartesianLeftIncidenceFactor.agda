{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.CartesianLeftIncidenceFactor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (cofib∙; cofib; inl; inr; push)
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid; suspFun∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω; ΩfunExtIso)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Continuation.CartesianCofiberEquivalence as Cart
import HopfInvariantOne.Continuation.CartesianLoopIncidenceChart as Loop
import HopfInvariantOne.Continuation.CartesianLoopIncidence as Raw
import HopfInvariantOne.Continuation.CartesianLeftConeLoop as Axis

module Raise {ℓ : Level} {Z W : Pointed ℓ} (E : typ Z → pt W ≡ pt W) (zero : E (pt Z) ≡ refl) where
  module On {X Y : Pointed ℓ} (u : X →∙ (Y →∙ Z ∙)) where
    up : Susp∙ (typ X) →∙ (Y →∙ W ∙)
    up .fst north = const∙ Y W
    up .fst south = const∙ Y W
    up .fst (merid x i) = Iso.inv (ΩfunExtIso Y W) ((E , zero) ∘∙ u .fst x) i
    up .snd = refl

module At {ℓ : Level} {Z W : Pointed ℓ} (E : typ Z → pt W ≡ pt W) (zero : E (pt Z) ≡ refl)
  {A′ A B C D : Type ℓ} (h : A′ → A) (f : A → B) (g : C → D)
  (u : Cart.At.X.tensor h g →∙ Z) where
  private
    module X = Cart.At f g
    module Y = Cart.At h g
    module I = Loop.At.Left E zero f g h u
    module R = Raw.At.AtCell E zero f g
    module L = Axis.At E zero g
    module P = Y.X.Into Z
    module Q = X.X.Into W
    x = Iso.inv P.tensor-mapping u
    module N = R.Left.On h x
    open P.Fields x
    ordinary : (a : A) → Cof.ConeData g Z
    ordinary a = ambient a , right a
    module M (a : A) = L.On (ordinary a)
    normalized : Q.Fields
    normalized = Q.faces (λ _ _ → pt W) (λ a d → E (ambient a d)) (λ _ _ → refl)
      (λ a c i j → (sym zero ∙ cong E (right a c)) j i)
    adjust : R.fields N.normal ≡ normalized
    adjust k = Q.faces (λ _ _ → pt W) (λ a d → E (ambient a d)) (λ _ _ → refl)
      (λ a c → Axis.normal-rotation zero (cong E (right a c)) k)

    canonical : cofib∙ f →∙ (cofib∙ g →∙ W ∙)
    canonical .fst (inl tt) = const∙ (cofib∙ g) W
    canonical .fst (inr _) = const∙ (cofib∙ g) W
    canonical .fst (push a i) = M.curve a i
    canonical .snd = refl
    moves : (z : cofib f) → Q.curry-fields normalized .fst z ≡ canonical .fst z
    moves (inl tt) = L.axis
    moves (inr _) = L.axis
    moves (push a i) = M.moves a i
    axis-point : (y : cofib g) → Path (Q.curry-fields normalized .fst (inl tt) .fst y ≡ pt W) (λ j → Q.curry-fields normalized .snd j .fst y) (λ j → L.axis j .fst y)
    axis-point (inl tt) = refl
    axis-point (inr _) = refl
    axis-point (push _ _) = refl
    axes : Q.curry-fields normalized .snd ≡ L.axis
    axes i j .fst y = axis-point y i j
    axes i j .snd = refl
    represents : Q.curry-fields normalized ≡ canonical
    represents = ΣPathP (funExt moves , (axes ◁ (λ i j → L.axis (i ∨ j))))

  curried = P.curry-fields x
  curried-reads : Smash.uncurry curried ≡ u
  curried-reads = sym (P.tensor-computes x) ∙ Iso.sec P.tensor-mapping u
  raised = Raise.On.up E zero curried
  differential : cofib∙ f →∙ Susp∙ (cofib h)
  differential = suspFun∙ (inr {f = λ (_ : A′) → tt} {g = h}) ∘∙ Cof.connecting∙ f
  private
    to-susp : (z : cofib f) → canonical .fst z ≡ (raised ∘∙ differential) .fst z
    to-susp (inl tt) = refl
    to-susp (inr _) = refl
    to-susp (push a i) k .fst y = E (Cof.cone-to-map g Z (ordinary a) .fst y) i
    to-susp (push a i) k .snd j = lUnit zero k j i
    suspends : canonical ≡ raised ∘∙ differential
    suspends = ΣPathP (funExt to-susp , (cong (cong (raised .fst)) (rUnit (refl {x = north})) ∙ rUnit (cong (raised .fst) (differential .snd))))
  abstract
    factors : I.differential ≡ Smash.uncurry raised ∘∙ (differential ⋀→∙ idfun∙ (cofib∙ g))
    factors = cong (Iso.fun Q.tensor-mapping) adjust ∙ Q.tensor-computes normalized
      ∙ cong (Smash.uncurry {A = cofib∙ f} {B = cofib∙ g} {C = W}) (represents ∙ suspends)
      ∙ sym (Smash.uncurry-precompose differential raised)
