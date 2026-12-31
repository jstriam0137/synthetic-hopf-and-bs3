{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module EighteenElevenShuffle where

-- For x ∈ ⟨σ₁₁,6ν₁₈,σ₂₁⟩ the class 2x is a suspension.
-- Postcomposing it by degree two and sliding the other two
-- into 6ν puts 4x and σ⟨2,η,η²σ⟩ in the same Toda coset.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import LowProducts using (η; η²; ν; η·η²)
open import SuspensionComposition using (iterate; module Post)
open import EighteenElevenFourth using (from-ten)
import TenthDetection
import SquareOrder
import NullHopf
import MarkedNullHopf
import TodaOuterDegrees
open ST using (∣_∣₂)
open IsGroupHom

f = σ 2
g = ν 13 ∘∙ degree 20 6
h = σ 12
module S = TodaOuterDegrees.At f g h (η 15) (η² 15) 2 2
open S public using (module A; module B; module Q; post)

private
  V = π'Gr 20 (S₊∙ 11)
  W = π'Gr 20 (S₊∙ 18)
  L = π'Gr 27 (S₊∙ 18)
  j = π'∘∙Hom 27 (ν 13)

  abstract
    first : ∣ f ∘∙ g ∣₂ ≡ 1π' 21
    first = cong ∣_∣₂ (sym (∘∙-assoc f (ν 13) (degree 20 6)))
      ∙ source-degree 20 6 (f ∘∙ ν 13)
      ∙ cong (pos 6 ℤ[ V ]·_) (sym NullHopf.at-eleven)
      ∙ multiply V NullHopf.s₁₁ 2 3
      ∙ cong (pos 2 ℤ[ V ]·_) TenthDetection.Whitehead.eleven
      ∙ SquareOrder.OddSquare.On.twice 8 50 refl

    last : ∣ g ∘∙ h ∣₂ ≡ 1π' 28
    last = cong ∣_∣₂ (∘∙-assoc (ν 13) (degree 20 6) h)
      ∙ cong (fst j) (target-degree (σ 11) 6)
      ∙ homPresℤ· j ∣ h ∣₂ (pos 6)
      ∙ cong (pos 6 ℤ[ L ]·_) (sym (Post.natural 21 14 11 (ν 7) 6 ∣ σ 6 ∣₂)
        ∙ cong (fst (iterate 21 11 6)) (NullHopf.other-order MarkedNullHopf.full)
        ∙ pres1 (snd (iterate 21 11 6)))
      ∙ rUnitℤ· L (pos 6)

    middle : ∣ g ∘∙ degree 20 2 ∣₂ ≡ ∣ η 15 ∘∙ η² 15 ∣₂
    middle = source-degree 20 2 g
      ∙ cong (pos 2 ℤ[ W ]·_) (source-degree 20 6 (ν 13))
      ∙ sym (multiply W ∣ ν 13 ∣₂ 2 6) ∙ sym (η·η² 13)

  module Test = S.With (target-degree (σ 1) 2 ∙ sym (source-degree 17 2 f))
    (source-degree 27 2 h ∙ sym (target-degree (σ 11) 2)) middle

abstract
  exists : T.∥ A.Candidate ∥₁
  exists = A.from-null-classes first last

  compare : (x : fst Q.G) → A.Member x → (t : fst Q.R) → B.Member t →
    Q.Coset (pos 4 ℤ[ Q.G ]· x) (fst post t)
  compare x p = Test.compare x p (from-ten x)
