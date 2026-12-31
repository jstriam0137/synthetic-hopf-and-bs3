{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenNineProductAxis where

-- The two possible values of E₅(ν₅μ₈) become 0 and
-- 8 W₆σ₁₁² after right composition with σ₁₈.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sum.Base as Sum using (inl; inr)
open import Cubical.Data.Int using (pos; pos+)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; distrℤ·; rUnitℤ·)
open import StableStems.TwoValues using (module Pair)
open import StableStems.SeventhRange using () renaming (projection to σ)
open import MarkedSeventh using (seventh-stem-at-one)
open import BS3OctonionicProjection using (projection)
open import StemSeven.SixRimInjection using (module W)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (send; Period)
open import SuspensionComposition using (iterate; module Post)
open import ReadSuspensions using (on-map)
open import LowProducts using (ν)
open import FourteenMiddleProducts using (σ²₁₁; period₁₁)
open import TwelfthFifthImage using (top; values)
import StemSeven.EtaPre as Pre
import RightSuspension
open ST using (∣_∣₂)
open IsGroupHom

B = π'Gr 24 (S₊∙ 6)
column = ∣ W.w ∘∙ (σ 2 ∘∙ σ 9) ∣₂
axis = pos 8 ℤ[ B ]· column
action = π'∘∙Hom 24 (ν 1)

private
  module A = GroupStr (snd B)
  module R = RightSuspension.Along 10 17 2 (σ 2)
  module K = Pre.With (σ 8)
  right = K.At.by (S₊∙ 6)
  abstract
    mark : σ²₁₁ ≡ ∣ σ 2 ∘∙ σ 9 ∣₂
    mark = cong (fst (iterate 21 7 3)) (cong (fst (π'∘∙Hom 21 projection)) (seventh-stem-at-one 6))
      ∙ Post.natural 21 14 7 projection 3 ∣ σ 6 ∣₂
      ∙ cong (fst (π'∘∙Hom 24 (σ 2))) (on-map 21 14 3 (σ 6))

    order : Period 16 B column
    order = send {n = 16} (π'∘∙Hom 24 W.w) ∣ σ 2 ∘∙ σ 9 ∣₂
      (subst (Period 16 (π'Gr 24 (S₊∙ 11))) mark period₁₁)

    shift : pos 120 ℤ[ B ]· column ≡ axis
    shift = cong (λ n → n ℤ[ B ]· column) (pos+ 8 112)
      ∙ distrℤ· B column (pos 8) (pos 112)
      ∙ cong (axis A.·_) (multiply B column 7 16 ∙ cong (pos 7 ℤ[ B ]·_) order ∙ rUnitℤ· B (pos 7))
      ∙ A.·IdR _

    attach : fst right top ≡ axis
    attach = homPresℤ· right ∣ W.w ∘∙ σ 2 ∣₂ (pos 120)
      ∙ cong (pos 120 ℤ[ B ]·_) (cong ∣_∣₂ (∘∙-assoc W.w (σ 2) (σ 9))) ∙ shift

abstract
  two : Period 2 B axis
  two = sym (multiply B column 2 8) ∙ order

module Line = Pair B axis two
open Line public using (Either; closed; scale)

abstract
  product : (m : π' 12 (S₊∙ 3)) → Either
    (fst action (fst (iterate 18 2 6) (fst R.by m)))
  product m =
    let v = fst (iterate 11 2 5) m
        x = fst (π'∘∙Hom 16 (ν 0)) v in
    subst Either (sym (cong (fst action) (R.natural 6 m)
      ∙ K.commute (ν 1) (fst (iterate 11 2 6) m)
      ∙ cong (fst right) (sym (Post.natural 16 7 4 (ν 0) 1 v))))
      (Sum.rec (λ p → inl (cong (fst right) p ∙ pres1 (snd right)))
        (λ q → inr (cong (fst right) q ∙ attach)) (values x))
