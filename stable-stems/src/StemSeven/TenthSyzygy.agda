{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.TenthSyzygy where

-- The second syzygy for the seventh stem. Each column uses the
-- checked Adem normalizer. The remaining reordering is abelian.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List using (List; []; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import HopfInvariantOne.Algebra.AdmissibleWords using (Word)
import HopfInvariantOne.Algebra.AdemWordCancellation as Check
open import HopfInvariantOne.Algebra.PrimaryAdem using (SquareAction)

c1 : List Word
c1 = (1 ∷ 8 ∷ []) ∷ (5 ∷ 4 ∷ []) ∷ (4 ∷ 2 ∷ 3 ∷ []) ∷ (8 ∷ 1 ∷ []) ∷ (6 ∷ 2 ∷ 1 ∷ []) ∷ []
cert1 : Check.normal-parity 6 c1 ≡ []
cert1 = refl

c2 : List Word
c2 = (1 ∷ 7 ∷ []) ∷ (5 ∷ 2 ∷ 1 ∷ []) ∷ (4 ∷ 2 ∷ 2 ∷ []) ∷ []
cert2 : Check.normal-parity 6 c2 ≡ []
cert2 = refl

c4 : List Word
c4 = (1 ∷ 4 ∷ 1 ∷ []) ∷ (5 ∷ 1 ∷ []) ∷ []
cert4 : Check.normal-parity 6 c4 ≡ []
cert4 = refl

c8 : List Word
c8 = (1 ∷ 1 ∷ []) ∷ []
cert8 : Check.normal-parity 6 c8 ≡ []
cert8 = refl

module At {ℓ} (G : AbGroup ℓ) (act : SquareAction G)
  (two : (v : fst G) → AbGroupStr._+_ (snd G) v v ≡ AbGroupStr.0g (snd G)) where
  open AbGroupStr (snd G) using (_+_; 0g; +IdR; +IdL; +Assoc; +Comm)
  open SquareAction act using (Sq)
  private
    module C (u : fst G) = Check.At.With G act two u
    op : ℕ → fst G → fst G
    op i = fst (Sq i)

    swap : (x y z : fst G) → x + (y + z) ≡ y + (x + z)
    swap x y z = +Assoc x y z ∙ cong (_+ z) (+Comm x y) ∙ sym (+Assoc y x z)
    drop : (x y : fst G) → x + 0g ≡ 0g → x + y ≡ y
    drop x y eq = cong (_+ y) (sym (+IdR x) ∙ eq) ∙ +IdL y
    remove : (x y z : fst G) → x + (y + 0g) ≡ 0g → x + (y + z) ≡ z
    remove x y z eq = +Assoc x y z
      ∙ cong (_+ z) (cong (x +_) (sym (+IdR y)) ∙ eq) ∙ +IdL z

    module Expand (f : AbGroupHom G G) where
      h = fst f
      step : (x y z : fst G) → h (x + y) + z ≡ h x + (h y + z)
      step x y z = cong (_+ z) (IsGroupHom.pres· (snd f) x y) ∙ sym (+Assoc (h x) (h y) z)
      fold0 : {z t : fst G} → z ≡ t → h 0g + z ≡ t
      fold0 p = cong (_+ _) (IsGroupHom.pres1 (snd f)) ∙ +IdL _ ∙ p
      fold1 : (a : fst G) → {z t : fst G} → z ≡ t
        → h (a + (0g)) + z ≡ h a + (t)
      fold1 a {z} p = step a (0g) z ∙ cong (h a +_) (fold0  p)
      fold2 : (a b : fst G) → {z t : fst G} → z ≡ t
        → h (a + (b + (0g))) + z ≡ h a + (h b + (t))
      fold2 a b {z} p = step a (b + (0g)) z ∙ cong (h a +_) (fold1 b p)
      fold3 : (a b c : fst G) → {z t : fst G} → z ≡ t
        → h (a + (b + (c + (0g)))) + z ≡ h a + (h b + (h c + (t)))
      fold3 a b c {z} p = step a (b + (c + (0g))) z ∙ cong (h a +_) (fold2 b c p)
      fold4 : (a b c d : fst G) → {z t : fst G} → z ≡ t
        → h (a + (b + (c + (d + (0g))))) + z ≡ h a + (h b + (h c + (h d + (t))))
      fold4 a b c d {z} p = step a (b + (c + (d + (0g)))) z ∙ cong (h a +_) (fold3 b c d p)

  module On (a b c d : fst G) where
    t2 = op 1 a + 0g
    t4 = op 2 b + (op 3 a + 0g)
    t5 = op 1 c + (op 2 (op 1 b) + (op 4 a + 0g))
    t9 = op 1 d + (op 4 (op 1 c) + (op 8 a + (op 7 b + 0g)))
    private
      x₁ = op 1 (op 1 d)
      x₂ = op 1 (op 4 (op 1 c))
      x₃ = op 1 (op 8 a)
      x₄ = op 1 (op 7 b)
      y₁ = op 5 (op 1 c)
      y₂ = op 5 (op 2 (op 1 b))
      y₃ = op 5 (op 4 a)
      z₁ = op 4 (op 2 (op 2 b))
      z₂ = op 4 (op 2 (op 3 a))
      w₁ = op 8 (op 1 a)
      w₂ = op 6 (op 2 (op 1 a))
      tail = z₂ + (w₁ + (w₂ + 0g))
      module A = Expand (Sq 1)
      module B = Expand (Sq 5)
      module D = Expand (compGroupHom (Sq 2) (Sq 4))
      module E = Expand (Sq 8)
      module F = Expand (compGroupHom (Sq 2) (Sq 6))
      abstract
        remove-b : y₂ + (y₃ + (z₁ + tail)) ≡ y₃ + tail
        remove-b = cong (y₂ +_) (swap y₃ z₁ tail)
          ∙ remove y₂ z₁ (y₃ + tail)
            (sym (drop x₄ (y₂ + (z₁ + 0g)) (C.cancels b 6 ((1 ∷ 7 ∷ []) ∷ []) refl))
             ∙ C.cancels b 6 c2 cert2)
        remove-c : x₂ + (x₃ + (y₁ + (y₃ + tail))) ≡ x₃ + (y₃ + tail)
        remove-c = cong (x₂ +_) (swap x₃ y₁ (y₃ + tail))
          ∙ remove x₂ y₁ (x₃ + (y₃ + tail)) (C.cancels c 6 c4 cert4)

    abstract
      closes : op 1 t9 + (op 5 t5 + (op 4 (op 2 t4) + (op 8 t2 + (op 6 (op 2 t2) + 0g)))) ≡ 0g
      closes =
        A.fold4 (op 1 d) (op 4 (op 1 c)) (op 8 a) (op 7 b)
          (B.fold3 (op 1 c) (op 2 (op 1 b)) (op 4 a)
            (D.fold2 (op 2 b) (op 3 a)
              (E.fold1 (op 1 a) (F.fold1 (op 1 a) (refl {x = 0g})))))
        ∙ drop x₁ _ (C.cancels d 6 c8 cert8)
        ∙ cong (x₂ +_) (cong (x₃ +_)
          (cong₂ _+_ (sym (+IdR x₄) ∙ C.cancels b 6 ((1 ∷ 7 ∷ []) ∷ []) refl)
            (cong (y₁ +_) remove-b) ∙ +IdL _))
        ∙ remove-c ∙ C.cancels a 6 c1 cert1
