{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventhMark where

-- A specified obstruction in π₁₄(S³), independent of every
-- extension choice. Only a mere extension through CP⁶ is needed.
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Nat.Mod using (_mod_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Empty using (isProp⊥)
open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (isInIm; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.ProjectiveExtension using (obs)
open import StemSeven.CircleExponents using (Exponent)
open import StemThree.TwoPrimaryReadout using (multiply)
open import SeventhProjective using (G; Result; scale-by)
import SeventhProjective

scale : ℕ → GroupHom G G
scale n = compGroupHom (scale-by n) (scale-by 2)

module For (n : ℕ) (nz : ¬ n mod 7 ≡ 0)
  (p₅ : Exponent 2 (π'Gr 4 (S₊∙ 3)))
  (p₇ : Exponent 2 (π'Gr 6 (S₊∙ 3)))
  (p₉ : Exponent 3 (π'Gr 8 (S₊∙ 3)))
  (p₁₁ : Exponent 2 (π'Gr 10 (S₊∙ 3)))
  (p₁₃ : Exponent n (π'Gr 12 (S₊∙ 3)))
  (build : T.∥ Result ∥₁) where

  open SeventhProjective.At n using (read; detects)
  private
    module Compare = SeventhProjective.At.Compare n p₅ p₇ p₉ p₁₁ p₁₃
    module H = GroupStr (snd G)
    value : Result → fst G
    value v = read (fst v)

    abstract
      same : (v w : Result) → value v ≡ value w
      same (f , p) (g , q) = Compare.agree f g λ z → p z ∙ sym (q z)

      factor : (x : fst G) → fst (scale n) (pos 12 ℤ[ G ]· x) ≡
        fst (scale-by n) (pos 24 ℤ[ G ]· x)
      factor x = sym (homPresℤ· (scale-by n) (pos 12 ℤ[ G ]· x) (pos 2))
        ∙ cong (fst (scale-by n)) (sym (multiply G x 2 12))

    select = T.rec→Set H.is-set value same

  element : fst G
  element = select build

  abstract
    agrees : (v : Result) → element ≡ read (fst v)
    agrees v = cong select (T.squash₁ build T.∣ v ∣₁)

    image : isInIm (scale n) element
    image = T.map (λ v → pos 12 ℤ[ G ]· obs 6 (fst v) ,
      factor (obs 6 (fst v)) ∙ sym (agrees v)) build

    nonzero : ¬ (element ≡ 1π' 14)
    nonzero p = T.rec isProp⊥ (λ v → detects nz v (sym (agrees v) ∙ p)) build
