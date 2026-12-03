{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.CartesianRightIncidenceFactor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Data.Unit using (tt; tt*; Unit*)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
import HopfInvariantOne.Continuation.CartesianCofiberEquivalence as Cart
import HopfInvariantOne.Continuation.CartesianCofiberChange as Post
import HopfInvariantOne.Continuation.CartesianCofiberDomainChange as Pre
import HopfInvariantOne.Continuation.CartesianLoopIncidence as Geom

module At {ℓ : Level} {Z W : Pointed ℓ} (E : typ Z → pt W ≡ pt W) (zero : E (pt Z) ≡ refl)
  {A B C′ C D : Type ℓ} (f : A → B) (h : C′ → C) (g : C → D) where
  private
    ! : {K : Type ℓ} → K → Unit* {ℓ}
    ! _ = tt*
    module Lo = Geom.At E zero
    module X = Cart.At f g
    module Y = Cart.At f h
    module T = Cart.At f (! {cofib h})
    module P = Y.X.Into Z
    module I = Lo.AtCell f g
    module U = Lo.AtCell f (! {cofib h})
    module A₁ = Cart.Natural f g (λ b → b) !
    module A₂ = Pre.Change f (! {cofib h}) (λ a → a) inr
  tensor-map = A₂.tensor-map ∘∙ A₁.M.tensor-map
  total-map = A₂.total-map ∘∙ A₁.M.total-map
  commutes : tensor-map ∘∙ X.forward ≡ T.forward ∘∙ total-map
  commutes = ∘∙-assoc A₂.tensor-map A₁.M.tensor-map X.forward
    ∙ cong (A₂.tensor-map ∘∙_) A₁.commutes
    ∙ sym (∘∙-assoc A₂.tensor-map A₁.Y.forward A₁.M.total-map)
    ∙ cong (_∘∙ A₁.M.total-map) A₂.commutes
    ∙ ∘∙-assoc T.forward A₂.total-map A₁.M.total-map

  module On (u : Y.X.tensor →∙ Z) where
    private
      x = Iso.inv P.tensor-mapping u
      module R = I.Right.On h x
      v = P.curry-fields x
      base : (y : cofib h) → v .fst (inl tt) .fst y ≡ pt Z
      base y i = v .snd i .fst y
      edge : (a : A) (y : cofib h) → v .fst (inl tt) .fst y ≡ v .fst (inr (f a)) .fst y
      edge a y i = v .fst (push a i) .fst y
      raw : U.raw
      raw = (λ _ _ → pt W) , (λ _ _ → E (pt Z)) , (λ b y → E (v .fst (inr b) .fst y))
        , λ a y → cong E (sym (base y) ∙ edge a y)
      entry : (v : typ X.X.total) → I.direct R.initial .fst v ≡ (U.direct raw ∘∙ total-map) .fst v
      entry (inl tt) = refl
      entry (inr _) = refl
      entry (push (inl _) _) = refl
      entry (push (inr _) _) = refl
      entry (push (push (a , c) j) i) k = E (lUnit (P.Fields.left x a c) k j) i

    universal : T.X.tensor →∙ W
    universal = U.direct raw ∘∙ T.backward
    abstract
      factor : Lo.Raise.up (u ∘∙ Y.forward) ∘∙ I.Right.boundary h ≡ (universal ∘∙ tensor-map) ∘∙ X.forward
      factor = cong (λ z → Lo.Raise.up z ∘∙ I.Right.boundary h) (sym (Y.represents u))
        ∙ R.computed ∙ I.represents R.normal ∙ cong I.direct (sym R.adjust)
        ∙ ΣPathP (funExt entry , (cong (cong (U.direct raw .fst)) (rUnit (refl {x = pt T.X.total})) ∙ rUnit (cong (U.direct raw .fst) (total-map .snd))))
        ∙ cong (_∘∙ total-map) (sym (∘∙-idʳ (U.direct raw)) ∙ cong (U.direct raw ∘∙_) (sym (sym (T.represents T.backward) ∙ Iso.sec (T.mapping T.X.total) (idfun∙ T.X.total)))
          ∙ sym (∘∙-assoc (U.direct raw) T.backward T.forward))
        ∙ ∘∙-assoc universal T.forward total-map ∙ cong (universal ∘∙_) (sym commutes)
        ∙ sym (∘∙-assoc universal tensor-map X.forward)
