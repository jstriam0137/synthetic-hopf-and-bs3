{-# OPTIONS --safe --cubical --guardedness #-}
module BinaryImageUniqueness where

-- A basepoint and a two-element image bound determine the other value.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (suc)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import StemThree.FiniteFamilyBound using (ImageBound)

private
  other : (a b c : Fin 2) → ¬ (a ≡ c) → ¬ (b ≡ c) → a ≡ b
  other (0 , _) (0 , _) _ _ _ = refl
  other (1 , _) (1 , _) _ _ _ = refl
  other (0 , _) (1 , _) (0 , _) p _ = Empty.rec (p refl)
  other (0 , _) (1 , _) (1 , _) _ q = Empty.rec (q refl)
  other (1 , _) (0 , _) (0 , _) _ q = Empty.rec (q refl)
  other (1 , _) (0 , _) (1 , _) p _ = Empty.rec (p refl)
  other (suc (suc _) , ()) _ _ _ _
  other _ (suc (suc _) , ()) _ _ _
  other _ _ (suc (suc _) , ()) _ _

unique : {X Y : Type₀} → isSet Y → (f : X → Y) → ImageBound 2 f →
  (z x y : X) → ¬ (f x ≡ f z) → ¬ (f y ≡ f z) → f x ≡ f y
unique set f small z x y p q = T.rec (set _ _) (λ { (c , e) →
  e i j (other (c i) (c j) (c k) (λ r → p (e i k r)) (λ r → q (e j k r))) })
  (small 3 family)
  where
  i j k : Fin 3
  i = 0 , tt
  j = 1 , tt
  k = 2 , tt
  family : Fin 3 → _
  family (0 , _) = x
  family (1 , _) = y
  family (2 , _) = z
  family (suc (suc (suc _)) , ())
