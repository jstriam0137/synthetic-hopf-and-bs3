{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.CartesianCofiberDomainChange where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Path using (flipSquare)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (tt; Unit*; tt*)
open import Cubical.HITs.Pushout.Base using (inl; inr; push; cofib; cofib∙)
open import Cubical.HITs.Susp.Base using (Susp; Susp∙; north; south; merid)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙→refl_; _⋀→∙_; ⋀-fun≡)
import HopfInvariantOne.Geometry.CofiberCounit as Cof
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Continuation.CartesianCofiberFields as Box
import HopfInvariantOne.Continuation.CartesianCofiberEquivalence as Cart

module Factor {ℓ : Level} {A A′ B : Type ℓ} (f : A → B) (s : A′ → A) where
  change : cofib (λ a → f (s a)) → cofib f
  change (inl tt) = inl tt
  change (inr b) = inr b
  change (push a i) = push (s a) i
  change∙ : cofib∙ (λ a → f (s a)) →∙ cofib∙ f
  change∙ = change , refl

module Change {ℓ : Level} {A B C D A′ C′ : Type ℓ}
  (f : A → B) (g : C → D) (s : A′ → A) (t : C′ → C) where
  module X = Box.At (λ a → f (s a)) (λ c → g (t c))
  module Y = Box.At f g
  private
    module F = Factor f s
    module G = Factor g t

  total-map : X.total →∙ Y.total
  total-map .fst (inl tt) = inl tt
  total-map .fst (inr (b , d)) = inr (b , d)
  total-map .fst (push (inl (a , d)) i) = push (inl (s a , d)) i
  total-map .fst (push (inr (b , c)) i) = push (inr (b , t c)) i
  total-map .fst (push (push (a , c) j) i) = push (push (s a , t c) j) i
  total-map .snd = refl

  tensor-map : X.tensor →∙ Y.tensor
  tensor-map = F.change∙ ⋀→∙ G.change∙

  private
    fast : X.tensor →∙ Y.tensor
    fast = _⋀∙→refl_ {A = cofib∙ (λ a → f (s a))} {B = cofib∙ (λ c → g (t c))} F.change G.change

    strict-map : tensor-map ≡ fast
    strict-map = ΣPathP ((funExt (⋀-fun≡ _ _ refl (λ _ → refl)
      (λ a → flipSquare (sym (rUnit (push (inl (F.change a))))))
      (λ b → flipSquare (sym (rUnit (push (inr (G.change b)))))))) , refl)

  module Into (Z : Pointed ℓ) where
    module P = X.Into Z
    module Q = Y.Into Z

    pull : Q.Fields → P.Fields
    pull (Q.faces m l r k) = P.faces m (λ a d → l (s a) d) (λ b c → r b (t c)) (λ a c → k (s a) (t c))

    total-square : (h : Q.Fields) →
      Iso.fun Q.total-mapping h ∘∙ total-map ≡ Iso.fun P.total-mapping (pull h)
    total-square h = ΣPathP ((funExt λ
      { (inl tt) → refl
      ; (inr (b , d)) → refl
      ; (push (inl (a , d)) i) → refl
      ; (push (inr (b , c)) i) → refl
      ; (push (push (a , c) j) i) → refl }) , sym (rUnit refl))

    module On (h : Q.Fields) where
      private
        hi = Q.curry-fields h
        lo = P.curry-fields (pull h)
        p = Smash.uncurry hi ∘∙ fast
        q = Smash.uncurry lo

        entry : (x : cofib (λ a → f (s a))) (y : cofib (λ c → g (t c))) →
          hi .fst (F.change x) .fst (G.change y) ≡ lo .fst x .fst y
        entry x (inl tt) = refl
        entry (inl tt) (inr d) = refl
        entry (inr b) (inr d) = refl
        entry (push a i) (inr d) = refl
        entry (inl tt) (push c j) = refl
        entry (inr b) (push c j) = refl
        entry (push a i) (push c j) = refl

        axis : (y : cofib (λ c → g (t c))) → PathP (λ i →
          p .fst (push (inr y) i) ≡ q .fst (push (inr y) i))
          refl (entry (inl tt) y)
        axis (inl tt) = refl
        axis (inr d) = refl
        axis (push c j) = refl

        strict-square : p ≡ q
        strict-square = ΣPathP ((funExt (⋀-fun≡ _ _ refl
          (λ xy → entry (xy .fst) (xy .snd)) (λ x → refl) axis)) , sym (rUnit refl))

      tensor-square : Iso.fun Q.tensor-mapping h ∘∙ tensor-map
        ≡ Iso.fun P.tensor-mapping (pull h)
      tensor-square = cong₂ _∘∙_ (Q.tensor-computes h) strict-map
        ∙ strict-square ∙ sym (P.tensor-computes (pull h))

  private
    module CX = Cart.At (λ a → f (s a)) (λ c → g (t c))
    module CY = Cart.At f g
  private
    square : (Z : Pointed ℓ) (u : Y.tensor →∙ Z) →
      Iso.fun (CX.mapping Z) (u ∘∙ tensor-map) ≡ Iso.fun (CY.mapping Z) u ∘∙ total-map
    square Z u = cong (Iso.fun R.P.total-mapping)
      (cong (Iso.inv R.P.tensor-mapping) (cong (_∘∙ tensor-map) (sym (Iso.sec R.Q.tensor-mapping u))
        ∙ R.On.tensor-square h) ∙ Iso.ret R.P.tensor-mapping _) ∙ sym (R.total-square h)
      where
      module R = Into Z
      h = Iso.inv R.Q.tensor-mapping u

  commutes : tensor-map ∘∙ CX.forward ≡ CY.forward ∘∙ total-map
  commutes = CX.compare CY.mapping total-map tensor-map square
