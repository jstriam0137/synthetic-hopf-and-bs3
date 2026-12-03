{-# OPTIONS --safe --cubical #-}
module HopfInvariantOne.Continuation.CartesianCofiberEquivalence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (cofib; inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (⋀-fun≡)
import HopfInvariantOne.Geometry.PointedYoneda as Yoneda
import HopfInvariantOne.Geometry.SmashMapping as Smash
import HopfInvariantOne.Continuation.CartesianCofiberFields as Box
import HopfInvariantOne.Continuation.CartesianCofiberChange as Change

private
  corner-unit : ∀ {ℓ} {X : Type ℓ} {x : X} (r : x ≡ x) → Box.corner refl r ≡ idIso
  corner-unit {x = x} r = cong (λ t → t r)
    (JRefl (λ y l → (r : x ≡ y) → Iso (l ≡ r) (PathP (λ i → x ≡ l i) refl r)) (λ _ → idIso))

  corner-post : ∀ {ℓ} {X Y : Type ℓ} (h : X → Y) {x y : X} (l r : x ≡ y)
    (k : PathP (λ i → x ≡ l i) refl r) →
    (λ i j → h (Iso.inv (Box.corner l r) k i j))
      ≡ Iso.inv (Box.corner (cong h l) (cong h r)) (λ i j → h (k i j))
  corner-post h {x} l = J (λ y l → (r : x ≡ y) (k : PathP (λ i → x ≡ l i) refl r) →
    (λ i j → h (Iso.inv (Box.corner l r) k i j))
      ≡ Iso.inv (Box.corner (cong h l) (cong h r)) (λ i j → h (k i j)))
    (λ r k → (λ t i j → h (Iso.inv (corner-unit r t) k i j))
      ∙ (λ t → Iso.inv (corner-unit (cong h r) (~ t)) (λ i j → h (k i j)))) l

module At {ℓ : Level} {A B C D : Type ℓ} (f : A → B) (g : C → D) where
  module X = Box.At f g
  open X using (total; tensor)
  mapping : (Z : Pointed ℓ) → Iso (tensor →∙ Z) (total →∙ Z)
  mapping Z = compIso (invIso (X.Into.tensor-mapping Z)) (X.Into.total-mapping Z)

  module Strict (Z : Pointed ℓ) (W : Type ℓ) (h : typ Z → W) where
    private
      W∙ : Pointed ℓ
      W∙ = W , h (pt Z)
    module P = X.Into Z
    module Q = X.Into W∙
    private v : Z →∙ W∙
            v = h , refl

    post : P.Fields → Q.Fields
    post (P.faces m l r k) = Q.faces (λ b d → h (m b d)) (λ a d i → h (l a d i))
      (λ b c j → h (r b c j)) (λ a c i j → h (k a c i j))

    module On (d : P.Fields) where
      private
        open P.Fields d
        src = P.curry-fields d
        tgt = Q.curry-fields (post d)
        p = v ∘∙ Smash.uncurry src
        q = Smash.uncurry tgt

        element : (x : cofib f) (y : cofib g) → h (src .fst x .fst y) ≡ tgt .fst x .fst y
        element x (inl tt) = refl
        element (inl tt) (inr _) = refl
        element (inr _) (inr _) = refl
        element (push _ _) (inr _) = refl
        element (inl tt) (push _ _) = refl
        element (inr _) (push _ _) = refl
        element (push _ _) (push _ _) = refl

        axis : (y : cofib g) → PathP (λ i →
          p .fst (push (inr y) i) ≡ q .fst (push (inr y) i)) refl (element (inl tt) y)
        axis (inl tt) = refl
        axis (inr _) = refl
        axis (push _ _) = refl

        tensor-natural : v ∘∙ Iso.fun P.tensor-mapping d ≡ Iso.fun Q.tensor-mapping (post d)
        tensor-natural = cong (v ∘∙_) (P.tensor-computes d)
          ∙ ΣPathP ((funExt (⋀-fun≡ _ _ refl (λ xy → element (xy .fst) (xy .snd))
                       (λ x → refl) axis)) , sym (rUnit refl))
          ∙ sym (Q.tensor-computes (post d))

      total-natural : v ∘∙ Iso.fun P.total-mapping d ≡ Iso.fun Q.total-mapping (post d)
      total-natural = ΣPathP ((funExt λ
        { (inl tt) → refl
        ; (inr _) → refl
        ; (push (inl (a , d′)) i) → refl
        ; (push (inr (b , c)) i) → refl
        ; (push (push (a , c) j) i) → λ t → corner-post h (left a (g c)) (right (f a) c) (mixed a c) t j i
        }) , sym (rUnit refl))

      tensor-read : (u : tensor →∙ Z) → Iso.inv P.tensor-mapping u ≡ d →
        Iso.inv Q.tensor-mapping (v ∘∙ u) ≡ post d
      tensor-read u e = cong (Iso.inv Q.tensor-mapping)
        (cong (v ∘∙_) (sym (Iso.sec P.tensor-mapping u) ∙ cong (Iso.fun P.tensor-mapping) e)
         ∙ tensor-natural) ∙ Iso.ret Q.tensor-mapping _

    natural : (u : tensor →∙ Z) → Iso.fun (mapping W∙) (v ∘∙ u) ≡ v ∘∙ Iso.fun (mapping Z) u
    natural u = cong (Iso.fun Q.total-mapping) (M.tensor-read u refl) ∙ sym M.total-natural
      where module M = On (Iso.inv P.tensor-mapping u)

  natural : {Z W : Pointed ℓ} (v : Z →∙ W) (u : tensor →∙ Z) →
    Iso.fun (mapping W) (v ∘∙ u) ≡ v ∘∙ Iso.fun (mapping Z) u
  natural {Z} {W} = →∙J (λ w v → (u : tensor →∙ Z) →
    Iso.fun (mapping (typ W , w)) (v ∘∙ u) ≡ v ∘∙ Iso.fun (mapping Z) u) (Strict.natural Z (typ W))

  open Yoneda.Construction total tensor mapping natural public using (equivalence; forward; backward; represents; compare)

module Natural {ℓ : Level} {A B C D B′ D′ : Type ℓ}
  (f : A → B) (g : C → D) (s : B → B′) (t : D → D′) where
  module M = Change.Change f g s t
  module X = At f g
  module Y = At (λ a → s (f a)) (λ c → t (g c))
  private
    square : (Z : Pointed ℓ) (u : M.Y.tensor →∙ Z) →
      Iso.fun (X.mapping Z) (u ∘∙ M.tensor-map) ≡ Iso.fun (Y.mapping Z) u ∘∙ M.total-map
    square Z u = cong (Iso.fun R.P.total-mapping)
      (cong (Iso.inv R.P.tensor-mapping) (cong (_∘∙ M.tensor-map) (sym (Iso.sec R.Q.tensor-mapping u))
        ∙ R.On.tensor-square h) ∙ Iso.ret R.P.tensor-mapping _) ∙ sym (R.total-square h)
      where
      module R = M.Into Z
      h = Iso.inv R.Q.tensor-mapping u

  commutes : M.tensor-map ∘∙ X.forward ≡ Y.forward ∘∙ M.total-map
  commutes = X.compare Y.mapping M.total-map M.tensor-map square
