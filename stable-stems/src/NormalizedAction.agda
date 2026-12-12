{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NormalizedAction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; lCancel)
open import Cubical.Foundations.Pointed using (Pointed; typ; pt; _≃∙_)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.Susp as S
import LoopFrame

module Normalize {ℓ : Level} (U : Type ℓ) (o : U) (m : U → U → U)
  (l : (x : U) → m o x ≡ x) (r : (x : U) → m x o ≡ x) where

  Assoc : Type ℓ
  Assoc = (z x y : U) → m z (m x y) ≡ m (m z x) y

  -- A map commuting with left multiplication, marked at the unit.
  module At (f : U → U) (q : (z x : U) → m z (f x) ≡ f (m z x)) where
    poles : (x : U) → f x ≡ f x
    poles x = sym (l (f x)) ∙ q o x ∙ cong f (l x)

    unit : (x : U) → m x (f o) ≡ f x
    unit x = q x o ∙ cong f (r x)

    on-frame : (z x : U) → m z (m x (f o)) ≡ m (m z x) (f o)
    on-frame z x =
      cong (m z) (unit x ∙ sym (poles x)) ∙ q z x ∙ sym (unit (m z x))

    value : (z x y : U) → f o ≡ y → m z (m x y) ≡ m (m z x) y
    value z x y p =
      cong (λ t → m z (m x t)) (sym p) ∙ on-frame z x ∙ cong (m (m z x)) p

  normalize : Assoc → Assoc
  normalize a z x y = At.value (λ t → m t y) (λ w t → a w t y) z x y (l y)

  Left Middle : Assoc → Type ℓ
  Left a = (x y : U) → a o x y ∙ cong (λ t → m t y) (l x) ≡ l (m x y)
  Middle a = (x y : U) → a x o y ∙ cong (λ t → m t y) (r x) ≡ cong (m x) (l y)

  private
    slide : (f g : U → U) (a : (t : U) → f t ≡ g t) {s t : U} (p : s ≡ t) →
      cong f (sym p) ∙ (cong f p ∙ a t ∙ sym (cong g p)) ∙ cong g p ≡ a t
    slide f g a {s} = J (λ t p →
      cong f (sym p) ∙ (cong f p ∙ a t ∙ sym (cong g p)) ∙ cong g p ≡ a t)
      (sym (lUnit _) ∙ sym (rUnit _) ∙ sym (lUnit _) ∙ sym (rUnit _))

  abstract
    fixed : (a : Assoc) → Left a → Middle a → normalize a ≡ a
    fixed a left middle = funExt λ z → funExt λ x → funExt λ y →
      cong (λ p → cong (λ t → m z (m x t)) (sym (l y)) ∙ p ∙ cong (m (m z x)) (l y))
        (cong₂ (λ (p : m x (m o y) ≡ m x y) (q : m (m z x) (m o y) ≡ m (m z x) y) →
          cong (m z) p ∙ a z x y ∙ sym q)
          (cong₂ _∙_ (middle x y)
            (cong sym (cong (sym (l (m x y)) ∙_) (left x y) ∙ lCancel (l (m x y))))
            ∙ sym (rUnit _))
          (middle (m z x) y))
      ∙ slide (λ t → m z (m x t)) (m (m z x)) (a z x) (l y)

module On {ℓ ℓB : Level} (X : Pointed ℓ) (B : Pointed ℓB)
  (e : X ≃∙ Ω B)
  (m : typ X → typ X → typ X)
  (l : (x : typ X) → m (pt X) x ≡ x)
  (r : (x : typ X) → m x (pt X) ≡ x)
  (c : isConnected 2 (typ X))
  (law : (x y : typ X) → fst (fst e) (m x y) ≡ fst (fst e) x ∙ fst (fst e) y) where
  module F = LoopFrame.On X B e m l r c law
  module N = Normalize (typ X) (pt X) m l r
  open F using (U; o; E; frame; module Derived)
  module M = F.G.CellData.M

  reciprocal : U → U
  reciprocal y = invEq E (sym (fst E y))

  twist : (x y : U) → fst (frame S.north x) (reciprocal y) ≡ m x y
  twist x y = F.pole x (reciprocal y)
    ∙ cong (invEq E) (cong (fst E x ∙_) (cong sym (secEq E (sym (fst E y))))
      ∙ sym (law x y))
    ∙ retEq E (m x y)

  -- The only occurrence of the meridian of the original Hopf family.
  action : N.Assoc
  action z x y = sym (cong (m z) (twist x y))
    ∙∙ Derived.meridian z x (reciprocal y) ∙∙ twist (m z x) y

  private
    compare : Derived.associator ≡ N.normalize action
    compare = funExt λ z → funExt λ x → funExt λ y → reindex z x y ∙ move z x y
      where
      f : U → U → U
      f u x = fst (frame S.north x) u
      g : (u z x : U) → m z (f u x) ≡ f u (m z x)
      g u z x = Derived.meridian z x u
      reindex : (z x y : U) → Derived.associator z x y ≡
        N.At.value (f (reciprocal y)) (g (reciprocal y)) z x y (twist o y ∙ l y)
      reindex z x y =
        cong (λ w → N.At.value (f (fst w)) (g (fst w)) z x y (snd w))
          (equivCtrPath (frame S.north o) y (reciprocal y , twist o y ∙ l y))
      move : (z x y : U) →
        N.At.value (f (reciprocal y)) (g (reciprocal y)) z x y (twist o y ∙ l y)
        ≡ N.normalize action z x y
      move z x y i = N.At.value (λ t → twist t y i)
        (λ w t → doubleCompPath-filler (sym (cong (m w) (twist t y)))
          (Derived.meridian w t (reciprocal y)) (twist (m w t) y) i)
        z x y (compPath-filler' (twist o y) (l y) (~ i))

  abstract
    normalized : M.plane-associator ≡ N.normalize action
    normalized = F.associator-path ∙ compare

    identify : (a : N.Assoc) → N.Left a → N.Middle a → action ≡ a →
      M.plane-associator ≡ a
    identify a left middle path =
      normalized ∙ cong N.normalize path ∙ N.fixed a left middle
