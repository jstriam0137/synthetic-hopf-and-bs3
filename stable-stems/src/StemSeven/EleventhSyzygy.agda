{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.EleventhSyzygy where

-- The third syzygy for the seventh stem. Each column uses the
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

      fold5 : (a b c d e : fst G) → {z t : fst G} → z ≡ t
        → h (a + (b + (c + (d + (e + 0g))))) + z ≡ h a + (h b + (h c + (h d + (h e + t))))
      fold5 a b c d e {z} p = step a (b + (c + (d + (e + 0g)))) z ∙ cong (h a +_) (fold4 b c d e p)

  module On (a b c d : fst G) where
    t₃ = op 1 a + 0g
    t₆ = op 1 c + (op 2 b + (op 4 a + 0g))
    t₁₀ = op 1 d + (op 5 c + (op 4 (op 2 b) + (op 8 a + (op 6 (op 2 a) + 0g))))
    private
      x₁ = op 1 (op 1 d)
      x₂ = op 1 (op 5 c)
      x₃ = op 1 (op 4 (op 2 b))
      x₄ = op 1 (op 8 a)
      x₅ = op 1 (op 6 (op 2 a))
      y₁ = op 4 (op 1 (op 1 c))
      y₂ = op 4 (op 1 (op 2 b))
      y₃ = op 4 (op 1 (op 4 a))
      z₁ = op 8 (op 1 a)
      tail = y₃ + (z₁ + 0g)
      module A = Expand (Sq 1)
      module B = Expand (compGroupHom (Sq 1) (Sq 4))
      module D = Expand (Sq 8)
      abstract
        remove-lower : x₃ + (x₄ + (x₅ + (y₁ + (y₂ + tail)))) ≡ 0g
        remove-lower = cong (x₃ +_) (cong (x₄ +_) (cong (x₅ +_)
          (drop y₁ (y₂ + tail) (C.cancels c 6 ((4 ∷ 1 ∷ 1 ∷ []) ∷ []) refl))
          ∙ swap x₅ y₂ tail) ∙ swap x₄ y₂ (x₅ + tail))
          ∙ remove x₃ y₂ (x₄ + (x₅ + tail))
              (C.cancels b 6 ((1 ∷ 4 ∷ 2 ∷ []) ∷ (4 ∷ 1 ∷ 2 ∷ []) ∷ []) refl)
          ∙ C.cancels a 6 ((1 ∷ 8 ∷ []) ∷ (1 ∷ 6 ∷ 2 ∷ []) ∷ (4 ∷ 1 ∷ 4 ∷ []) ∷ (8 ∷ 1 ∷ []) ∷ []) refl
    abstract
      closes : op 1 t₁₀ + (op 4 (op 1 t₆) + (op 8 t₃ + 0g)) ≡ 0g
      closes =
        A.fold5 (op 1 d) (op 5 c) (op 4 (op 2 b)) (op 8 a) (op 6 (op 2 a))
          (B.fold3 (op 1 c) (op 2 b) (op 4 a) (D.fold1 (op 1 a) (refl {x = 0g})))
        ∙ drop x₁ _ (C.cancels d 6 ((1 ∷ 1 ∷ []) ∷ []) refl)
        ∙ drop x₂ _ (C.cancels c 6 ((1 ∷ 5 ∷ []) ∷ []) refl)
        ∙ remove-lower
