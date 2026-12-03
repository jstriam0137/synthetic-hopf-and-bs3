{-# OPTIONS --safe --cubical --lossy-unification #-}
module HopfInvariantOne.Algebra.SparseLabelKernel where

-- Abstract linear-algebra step for the uniform 11-by-13 minor: a
-- vector whose eleven actual probe reads vanish is supported on the
-- square label if the neighbour label is absent in this grading.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Data.FinSet using (isFinSet)
open import Cubical.Data.Empty as Empty using ()
open import Cubical.Data.Sum.Base using (inl; inr)
open import Cubical.Relation.Nullary using (Discrete; ¬_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
import HopfInvariantOne.Algebra.ScalarSingletonSupport as S
import HopfInvariantOne.Algebra.SparseLabelRecognition as B
import HopfInvariantOne.Algebra.SparseThirdFourthTable as T
import HopfInvariantOne.Algebra.SparseFiniteCutProbes as F
import HopfInvariantOne.Algebra.ScalarBasisRead as R

module Construction (I : Type₀) (disc : Discrete I) (finite : isFinSet I)
  (label : I → T.Label) (inj : (i j : I) → label i ≡ label j → i ≡ j)
  (no-neighbours : (i : I) → ¬ (label i ≡ T.neighbours)) where
  module A = S.Construction I disc finite
  module V = A.S
  private
    unique : (i j : I) → B.square? (label i) ≡ true → B.square? (label j) ≡ true → i ≡ j
    unique i j h g = inj i j (B.is-square (label i) h ∙ sym (B.is-square (label j) g))
    single : (q : F.Probe) (i j : I) → F.match q (label i) ≡ true → F.match q (label j) ≡ true → i ≡ j
    single q i j h g = inj i j (B.recognizes q (label i) h ∙ sym (B.recognizes q (label j) g))
  module Square = A.Selection (λ i → B.square? (label i)) unique
  module Row (q : F.Probe) = A.Selection (λ i → F.match q (label i)) (single q)
  Silent : V.Total .fst → Type₀
  Silent x = (q : F.Probe) → Row.F.read q .fst x ≡ false
  supported : (x : V.Total .fst) → Silent x → Square.Supported x
  supported x silent i out with B.alternative (label i) out
  ... | inl h = Empty.rec (no-neighbours i h)
  ... | inr (q , h) = Row.at-selected q i (cong (F.match q) h ∙ B.hit q) x ∙ silent q
  equal : (x y : V.Total .fst) → Silent x → Silent y → Square.F.read .fst x ≡ Square.F.read .fst y → x ≡ y
  equal x y sx sy = Square.reflects x y (supported x sx) (supported y sy)
  outside-square : ((i : I) → ¬ (label i ≡ T.square)) → (x : V.Total .fst) → Silent x → x ≡ AbGroupStr.0g (V.Total .snd)
  outside-square absent x silent = A.ext x (AbGroupStr.0g (V.Total .snd)) λ i → when i (B.square? (label i)) refl
    where
    when : (i : I) (b : Cubical.Data.Bool.Base.Bool) → B.square? (label i) ≡ b
      → A.point i .fst x ≡ A.point i .fst (AbGroupStr.0g (V.Total .snd))
    when i true h = Empty.rec (absent i (B.is-square (label i) h))
    when i false h = supported x silent i h ∙ sym (IsGroupHom.pres1 (A.point i .snd))
