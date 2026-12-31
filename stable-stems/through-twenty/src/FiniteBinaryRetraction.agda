{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FiniteBinaryRetraction where

-- Explicit finite coordinates need only be a retraction. This allows
-- redundant bits and retains an ordering for choosing a preimage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (_≃_; retEq; invEq)
open import Cubical.Data.Bool using (Bool; false; true; _≟_)
open import Cubical.Data.Sigma using (Σ≡Prop; _×_)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (Dec; yes; no; Discrete; isPropDec)
import Cubical.HITs.PropositionalTruncation as T

data Shape : Type where
  stop bit : Shape
  pair : Shape → Shape → Shape

Bits : Shape → Type
Bits stop = Unit
Bits bit = Bool
Bits (pair s t) = Bits s × Bits t

Codes : Type → Type
Codes X = Σ[ s ∈ Shape ] Σ[ f ∈ (Bits s → X) ] ((x : X) → Σ[ i ∈ Bits s ] f i ≡ x)

binary : Codes Bool
binary = bit , (λ i → i) , λ i → i , refl

product : {X Y : Type} → Codes X → Codes Y → Codes (X × Y)
product (s , f , g) (t , h , k) = pair s t , (λ { (a , b) → f a , h b }) ,
  λ { (x , y) → (fst (g x) , fst (k y)) , λ i → snd (g x) i , snd (k y) i }

retract : {X Y : Type} → Codes X → (f : X → Y) → ((y : Y) → Σ[ x ∈ X ] f x ≡ y) → Codes Y
retract (s , d , g) f h = s , (λ i → f (d i)) ,
  λ y → fst (g (fst (h y))) , cong f (snd (g (fst (h y)))) ∙ snd (h y)

via : {X Y : Type} → X ≃ Y → Codes Y → Codes X
via e c = retract c (invEq e) (λ x → fst e x , retEq e x)

private
  disc : (s : Shape) → Discrete (Bits s)
  disc stop _ _ = yes refl
  disc bit = _≟_
  disc (pair s t) (u , v) (x , y) with disc s u x | disc t v y
  ... | yes p | yes q = yes (λ i → p i , q i)
  ... | no f | _ = no (λ e → f (cong fst e))
  ... | _ | no g = no (λ e → g (cong snd e))

  pick : (s : Shape) (P : Bits s → Type) → ((x : Bits s) → Dec (P x)) → Dec (Σ (Bits s) P)
  pick stop P d with d tt
  ... | yes p = yes (tt , p)
  ... | no f = no (λ { (tt , p) → f p })
  pick bit P d with d false | d true
  ... | yes p | _ = yes (false , p)
  ... | _ | yes q = yes (true , q)
  ... | no f | no g = no (λ { (false , p) → f p ; (true , q) → g q })
  pick (pair s t) P d with pick s (λ i → Σ[ j ∈ Bits t ] P (i , j))
      (λ i → pick t (λ j → P (i , j)) (λ j → d (i , j)))
  ... | yes (i , j , p) = yes ((i , j) , p)
  ... | no f = no (λ { ((i , j) , p) → f (i , j , p) })

discrete : {X : Type} → Codes X → Discrete X
discrete (s , f , g) x y with disc s (fst (g x)) (fst (g y))
... | yes p = yes (sym (snd (g x)) ∙ cong f p ∙ snd (g y))
... | no h = no (λ p → h (cong (λ z → fst (g z)) p))

module Section {X Y : Type} (c : Codes X) (f : X → Y)
    (dec : (u v : X) → Dec (f u ≡ f v)) where
  private
    s = fst c
    d = fst (snd c)
    g = snd (snd c)
    require : (P : X → Type) → ((z : X) → Dec (P z)) → T.∥ Σ X P ∥₁ → Σ X P
    require P test cover with pick s (λ i → P (d i)) (λ i → test (d i))
    ... | yes (i , e) = d i , e
    ... | no h = Empty.rec (T.rec Empty.isProp⊥
      (λ { (x , p) → h (fst (g x) , subst P (sym (snd (g x))) p) }) cover)

    choose : (a : Y) → ((z : X) → Dec (f z ≡ a)) → T.∥ Σ[ x ∈ X ] f x ≡ a ∥₁ → X
    choose a test cover = fst (require (λ x → f x ≡ a) test cover)
  normal : X → X
  normal x = choose (f x) (λ z → dec z x) T.∣ x , refl ∣₁

  abstract
    reads : (x : X) → f (normal x) ≡ f x
    reads x = snd (require (λ z → f z ≡ f x) (λ z → dec z x) T.∣ x , refl ∣₁)

  module IntoSet (set : isSet Y) where
    private
      Evidence : Y → Type
      Evidence a = ((z : X) → Dec (f z ≡ a)) × T.∥ Σ[ x ∈ X ] f x ≡ a ∥₁
      data-at : (x : X) → Σ Y Evidence
      data-at x = f x , (λ z → dec z x) , T.∣ x , refl ∣₁
    abstract
      same : (x y : X) → f x ≡ f y → normal x ≡ normal y
      same x y e = cong (λ z → choose (fst z) (fst (snd z)) (snd (snd z)))
        (Σ≡Prop {B = Evidence} (λ a → isProp× (isPropΠ λ u → isPropDec (set (f u) a)) T.squash₁)
          {u = data-at x} {v = data-at y} e)
      stable : (x : X) → normal (normal x) ≡ normal x
      stable x = same (normal x) x (reads x)
