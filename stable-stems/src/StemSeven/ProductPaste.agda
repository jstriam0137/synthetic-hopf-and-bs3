{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.ProductPaste where

-- Cobase change of the first arrow in a pushout product.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; lUnit; rUnit)
open import Cubical.Data.Sigma using (_×_; map-×; ≃-×)
open import Cubical.HITs.Pushout
open import Cubical.HITs.Pushout.PushoutProduct using (PushProd; _×̂_)

SquareFor : {P Q A X : Type₀} (u : P → Q) (f : A → X) (l : P → A) (r : Q → X)
  → ((p : P) → f (l p) ≡ r (u p)) → commSquare {ℓ-zero} {ℓ-zero} {ℓ-zero} {ℓ-zero}
SquareFor u f l r c = record
  { sp = 3span l u ; inlP = f ; inrP = r ; comm = funExt c }

record Change {P Q A X : Type₀} (u : P → Q) (f : A → X) : Type₀ where
  constructor change
  field
    l : P → A
    r : Q → X
    c : (p : P) → f (l p) ≡ r (u p)
    ok : isPushoutSquare (SquareFor u f l r c)

private
  variable
    P Q A X B Y : Type₀
    u : P → Q
    f : A → X
    g : B → Y

paste : Change u f → Change f g → Change u g
paste {u = u} {f = f} {g = g} (change l r c e) (change s t d h) =
  change (s ∘ l) (t ∘ r) (λ p → d (l p) ∙ cong t (c p))
    (PushoutPasteDown.isPushoutBottomSquare→isPushoutTotSquare
      (SquareFor u f l r c , e) s g t (funExt d) h)

standard : (l : P → A) (u : P → Q) → Change u (inl {f = l} {g = u})
standard l u = change l inr push (snd (pushoutToSquare (3span l u)))

module Across {P Q A X : Type₀} {u : P → Q} {f : A → X} (s : Change u f) where
  open Change s
  private
    module Fixed (Y : Type₀) where
      d = map-× l (idfun Y)
      j = map-× u (idfun Y)
      distribute : Iso (Pushout d j) (Pushout l u × Y)
      Iso.fun distribute (inl (a , y)) = inl a , y
      Iso.fun distribute (inr (q , y)) = inr q , y
      Iso.fun distribute (push (p , y) i) = push p i , y
      Iso.inv distribute (inl a , y) = inl (a , y)
      Iso.inv distribute (inr q , y) = inr (q , y)
      Iso.inv distribute (push p i , y) = push (p , y) i
      Iso.sec distribute (inl a , y) = refl
      Iso.sec distribute (inr q , y) = refl
      Iso.sec distribute (push p i , y) = refl
      Iso.ret distribute (inl a) = refl
      Iso.ret distribute (inr q) = refl
      Iso.ret distribute (push p i) = refl

      path : (z : P × Y) → (f (l (fst z)) , snd z) ≡ (r (u (fst z)) , snd z)
      path (p , y) i = c p i , y

      square = SquareFor j (map-× f (idfun Y)) d (map-× r (idfun Y)) path
      total : Pushout d j ≃ (X × Y)
      total = compEquiv (isoToEquiv distribute) (≃-× (Pushout→commSquare (SquareFor u f l r c) , ok) (idEquiv Y))

      agree : (x : Pushout d j) → fst total x ≡ Pushout→commSquare square x
      agree (inl z) = refl
      agree (inr z) = refl
      agree (push z i) = refl

      valid : isPushoutSquare square
      valid = subst isEquiv (funExt agree) (snd total)

  module Along {B Y : Type₀} (g : B → Y) where
    lift-map : PushProd u g → PushProd f g
    lift-map (inl (p , y)) = inl (l p , y)
    lift-map (inr (q , b)) = inr (r q , b)
    lift-map (push (p , b) k) = (push (l p , b) ∙ λ j → inr (c p j , b)) k

    private
      upper₀ = pushoutToSquare (3span (map-× (idfun P) g) (map-× u (idfun B)))
      lower₀ = pushoutToSquare (3span (map-× (idfun A) g) (map-× f (idfun B)))
      module AcrossB = PushoutPasteDown (Fixed.square B , Fixed.valid B) {B = PushProd f g}
        (map-× (idfun A) g) (inl {C = X × B} {g = map-× f (idfun B)}) inr (funExt push)
      module AcrossY = PushoutPasteDown upper₀ {B = PushProd f g} (map-× l (idfun Y))
        (inl {f = map-× (idfun A) g} {g = map-× f (idfun B)}) lift-map refl

      upper : isPushoutSquare AcrossY.bottomSquare
      upper = AcrossY.isPushoutTotSquare→isPushoutBottomSquare total
        where
        total : isPushoutSquare AcrossY.totSquare
        total = subst (λ k → isPushoutSquare
          (SquareFor (map-× u (idfun B))
            (inl {f = map-× (idfun A) g} {g = map-× f (idfun B)})
            (λ z → l (fst z) , g (snd z)) (λ z → inr (r (fst z) , snd z)) k))
          (funExt (λ z → lUnit (cong lift-map (push z))))
          (AcrossB.isPushoutBottomSquare→isPushoutTotSquare (snd lower₀))

      side : (z : PushProd u g) →
        ((f ×̂ g) (lift-map z)) ≡ (map-× r (idfun Y) ((u ×̂ g) z))
      side (inl (p , y)) i = c p i , y
      side (inr (q , b)) = refl
      side (push (p , b) k) i =
        _◁_ {A = λ i → (c p i , g b) ≡ (c p i1 , g b)} (cong-∙ (f ×̂ g) (push (l p , b)) (λ j → inr (c p j , b))
           ∙ sym (lUnit (λ j → c p j , g b)))
          (λ i k → c p (k ∨ i) , g b) i k


      module Last = PushoutPasteLeft (AcrossY.bottomSquare , upper)
        (u ×̂ g) (map-× r (idfun Y)) (f ×̂ g) (funExt side)

      whole : isPushoutSquare Last.totSquare
      whole = subst
        (λ h → isPushoutSquare (SquareFor (map-× u (idfun Y)) (map-× f (idfun Y))
            (map-× l (idfun Y)) (map-× r (idfun Y)) h))
        (funExt λ z → cong sym (rUnit (sym (Fixed.path Y z)))) (Fixed.valid Y)

    result : Change (u ×̂ g) (f ×̂ g)
    result = change lift-map (map-× r (idfun Y)) side
      (Last.isPushoutTotSquare→isPushoutRightSquare whole)

product : Change u f → (g : B → Y) → Change (u ×̂ g) (f ×̂ g)
product s g = Across.Along.result s g

module _ {P Q A X : Type₀} (u : P → Q) (f : A → X)
  (e : P ≃ A) (d : Q ≃ X) (p : (v : P) → f (fst e v) ≡ fst d (u v)) where
  along : Change u f
  along = change (fst e) (fst d) p
    (subst isEquiv (funExt compare) (snd (compEquiv (isoToEquiv cancel) d)))
    where
    cancel = PushoutAlongEquiv e u
    to = Pushout→commSquare (SquareFor u f (fst e) (fst d) p)
    compare : (x : Pushout (fst e) u) → fst d (Iso.fun cancel x) ≡ to x
    compare x = cong to (Iso.ret cancel x)

