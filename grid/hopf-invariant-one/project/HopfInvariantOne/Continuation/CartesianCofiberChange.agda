{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.CartesianCofiberChange where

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

module Factor {ℓ : Level} {A B B′ : Type ℓ} (f : A → B) (s : B → B′) where
  change : cofib f → cofib (λ a → s (f a))
  change (inl tt) = inl tt
  change (inr b) = inr (s b)
  change (push a i) = push a i

  change∙ : cofib∙ f →∙ cofib∙ (λ a → s (f a))
  change∙ = change , refl

module Terminal {ℓ : Level} {A B : Type ℓ} (f : A → B) where
  ! : B → Unit* {ℓ}
  ! _ = tt*
  private
    c : A → Unit* {ℓ}
    c _ = tt*
  susp : Iso (cofib c) (Susp A)
  Iso.fun susp (inl tt) = north
  Iso.fun susp (inr tt*) = south
  Iso.fun susp (push a i) = merid a i
  Iso.inv susp north = inl tt
  Iso.inv susp south = inr tt*
  Iso.inv susp (merid a i) = push a i
  Iso.ret susp (inl tt) = refl
  Iso.ret susp (inr tt*) = refl
  Iso.ret susp (push a i) = refl
  Iso.sec susp north = refl
  Iso.sec susp south = refl
  Iso.sec susp (merid a i) = refl

  suspension : cofib∙ c ≃∙ Susp∙ A
  suspension = isoToEquiv susp , refl

  connecting : ≃∙map suspension ∘∙ Factor.change∙ f ! ≡ Cof.connecting∙ f
  connecting = ΣPathP ((funExt λ
    { (inl tt) → refl ; (inr b) → refl ; (push a i) → refl }) , sym (rUnit refl))

module Change {ℓ : Level} {A B C D B′ D′ : Type ℓ}
  (f : A → B) (g : C → D) (s : B → B′) (t : D → D′) where
  module X = Box.At f g
  module Y = Box.At (λ a → s (f a)) (λ c → t (g c))
  private
    module F = Factor f s
    module G = Factor g t

  total-map : X.total →∙ Y.total
  total-map .fst (inl tt) = inl tt
  total-map .fst (inr (b , d)) = inr (s b , t d)
  total-map .fst (push (inl (a , d)) i) = push (inl (a , t d)) i
  total-map .fst (push (inr (b , c)) i) = push (inr (s b , c)) i
  total-map .fst (push (push (a , c) j) i) = push (push (a , c) j) i
  total-map .snd = refl

  tensor-map : X.tensor →∙ Y.tensor
  tensor-map = F.change∙ ⋀→∙ G.change∙

  private
    fast : X.tensor →∙ Y.tensor
    fast = _⋀∙→refl_ {A = cofib∙ f} {B = cofib∙ g} F.change G.change

    strict-map : tensor-map ≡ fast
    strict-map = ΣPathP ((funExt (⋀-fun≡ _ _ refl (λ _ → refl)
      (λ a → flipSquare (sym (rUnit (push (inl (F.change a))))))
      (λ b → flipSquare (sym (rUnit (push (inr (G.change b)))))))) , refl)

  module Into (Z : Pointed ℓ) where
    module P = X.Into Z
    module Q = Y.Into Z

    pull : Q.Fields → P.Fields
    pull (Q.faces m l r k) = P.faces (λ b d → m (s b) (t d))
      (λ a d → l a (t d)) (λ b c → r (s b) c) k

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

        entry : (x : cofib f) (y : cofib g) →
          hi .fst (F.change x) .fst (G.change y) ≡ lo .fst x .fst y
        entry x (inl tt) = refl
        entry (inl tt) (inr d) = refl
        entry (inr b) (inr d) = refl
        entry (push a i) (inr d) = refl
        entry (inl tt) (push c j) = refl
        entry (inr b) (push c j) = refl
        entry (push a i) (push c j) = refl

        axis : (y : cofib g) → PathP (λ i →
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
