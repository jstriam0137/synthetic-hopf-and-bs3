{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BilinearCalculation where

-- Calculating a bilinear pairing only requires its two families
-- of homomorphisms and a comparison, even if they compute differently.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open IsGroupHom

module For {A B C : Group₀}
  (r : fst B → GroupHom A C) (l : fst A → GroupHom B C)
  (agree : (x : fst A) (y : fst B) → fst (r y) x ≡ fst (l x) y) where

  private
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)
    module Z = GroupStr (snd C)

  product : fst A → fst B → fst C
  product x y = fst (r y) x

  abstract
    left : {a x : fst A} (i : ℕ) → x ≡ pos i ℤ[ A ]· a → (y : fst B) →
      product x y ≡ pos i ℤ[ C ]· product a y
    left {a} i p y = cong (fst (r y)) p ∙ homPresℤ· (r y) a (pos i)

    right : {b y : fst B} (j : ℕ) → y ≡ pos j ℤ[ B ]· b → (x : fst A) →
      product x y ≡ pos j ℤ[ C ]· product x b
    right {b} {y} j q x = agree x y ∙ cong (fst (l x)) q ∙ homPresℤ· (l x) b (pos j)
      ∙ cong (pos j ℤ[ C ]·_) (sym (agree x b))

    expand : {a x : fst A} {b y : fst B} {z : fst C} (i j : ℕ) →
      x ≡ pos i ℤ[ A ]· a → y ≡ pos j ℤ[ B ]· b → product a b ≡ z →
      product x y ≡ pos i ℤ[ C ]· (pos j ℤ[ C ]· z)
    expand {a} {x} {b} {y} i j p q t = left {a} i p y
      ∙ cong (pos i ℤ[ C ]·_) (right {b} j q a ∙ cong (pos j ℤ[ C ]·_) t)

    zero-left : isContr (fst A) → (x : fst A) (y : fst B) → product x y ≡ Z.1g
    zero-left c x y = cong (fst (r y)) (isContr→isProp c x X.1g) ∙ pres1 (snd (r y))

    zero-right : isContr (fst B) → (x : fst A) (y : fst B) → product x y ≡ Z.1g
    zero-right c x y = agree x y ∙ cong (fst (l x)) (isContr→isProp c y Y.1g)
      ∙ pres1 (snd (l x))

    -- Consecutive annihilators in either order force a zero product.
    period-left : (n : ℕ) (x : fst A) (y : fst B) →
      pos n ℤ[ A ]· x ≡ X.1g → pos n ℤ[ C ]· product x y ≡ Z.1g
    period-left n x y p = sym (homPresℤ· (r y) x (pos n))
      ∙ cong (fst (r y)) p ∙ pres1 (snd (r y))

    period-right : (n : ℕ) (x : fst A) (y : fst B) →
      pos n ℤ[ B ]· y ≡ Y.1g → pos n ℤ[ C ]· product x y ≡ Z.1g
    period-right n x y p = cong (pos n ℤ[ C ]·_) (agree x y)
      ∙ sym (homPresℤ· (l x) y (pos n)) ∙ cong (fst (l x)) p ∙ pres1 (snd (l x))

    consecutive : (n : ℕ) (x : fst A) (y : fst B) →
      pos n ℤ[ A ]· x ≡ X.1g → pos (suc n) ℤ[ B ]· y ≡ Y.1g → product x y ≡ Z.1g
    consecutive n x y p q = sym (Z.·IdR (product x y))
      ∙ cong (product x y Z.·_) (sym (period-left n x y p)) ∙ period-right (suc n) x y q

    consecutive' : (n : ℕ) (x : fst A) (y : fst B) →
      pos (suc n) ℤ[ A ]· x ≡ X.1g → pos n ℤ[ B ]· y ≡ Y.1g → product x y ≡ Z.1g
    consecutive' n x y p q = sym (Z.·IdR (product x y))
      ∙ cong (product x y Z.·_) (sym (period-right n x y q)) ∙ period-left (suc n) x y p
