{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenAlphaFour where

-- A choice of the bottom α₁ and a representative of 3ζ₅ produce
-- a ternary generator of π₁₈(S³) in ⟨α₁(3),3,3Eζ₅⟩.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.Cyclic120 using (module Chart)
open import StemSeven.DoubleThree using (double)
open import StemThree.TwoPrimaryReadout using (multiply)
open import ThreeByThree using (Period)
open import ThirdSquare using (Good)
open import ElevenThreePrimary using (Root; roots)
open import UnstableClient using (six-three)
open import SuspensionComposition using (iterate)
open import ThirdProjectedBracket using (Y; Z; R; B; W; E²; d; Last; Primitive; module At)
open import AlphaFourBracket using (Mark; module Given)
open import ThirdCubicBridge using (Bridge)
open import ThirdCubicValue using (Element)
open import FourteenThirdComplete using (element)
import BetaOne as Alpha
import ElevenLower
import FifteenThirdExponent
import ThirdCubicInvariant as James
open IsGroupHom

module Bottom (c : Good) where
  open Good c
  open Given a

  private
    abstract
      nontrivial : ¬ (∣ a ∣₂ ≡ 1π' 6)
      nontrivial p = Alpha.nonzero 0 (sym raised ∙ cong (fst double) p ∙ pres1 (snd double))

      prim : Primitive ∣ g ∣₂
      prim = indivisible (Chart.period 11 _ six-three) three nontrivial

  module AtLast (r : Root) (w : Last)
    (same : ∣ w ∣₂ ≡ pos 3 ℤ[ W ]· Element.ζ (element r)) where
    open Element (element r)
    abstract
      per : Period 3 W ∣ w ∣₂
      per = cong (pos 3 ℤ[ W ]·_) same ∙ sym (multiply W ζ 3 3) ∙ nine

      live : ¬ isInKer E² ∣ w ∣₂
      live p = full (sym same ∙ ElevenLower.reflect _ per
        (cong (fst (iterate 17 6 6)) p ∙ pres1 (snd (iterate 17 6 6))))

    private module C = With w three per
    private
      module Over (h : James.James) (s : Bridge h) where
        open Bridge s
        module A = At h g
        abstract
          null : ∣ h ∘∙ g ∣₂ ≡ 1π' 5
          null = A.Q.Im-fib→A⊂Ker-A→B 4 _ (T.map (λ { (v , t) → fst (π'∘∙Hom 4 k) v , t })
            (onto ∣ g ∣₂))

        module D = A.From (A.exclude q k (to-sphere 1) (to-fibre 1 11 refl) prim) null w using (detects)
        abstract
          mark : T.∥ Mark a w ∥₁
          mark = C.construct reflect FifteenThirdExponent.exponent
            (λ x t p → D.detects per live x t (cong (fst A.post) p ∙ pres1 (snd A.post)))

    abstract
      mark : T.∥ Mark a w ∥₁
      mark = T.rec T.squash₁ (λ { (h , p) → T.rec T.squash₁ (Over.mark h)
        (ThirdCubicBridge.exists h p) }) James.exists

  Witness = Σ[ z ∈ fst W ] Σ[ w ∈ Last ] (∣ w ∣₂ ≡ pos 3 ℤ[ W ]· z) × Period 9 W z × Mark a w

  abstract
    witness : T.∥ Witness ∥₁
    witness = T.rec T.squash₁ (λ r → choose r _ refl) roots
      where
      choose : (r : Root) (v : fst W) → v ≡ pos 3 ℤ[ W ]· Element.ζ (element r) → T.∥ Witness ∥₁
      choose r = S.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ w t →
        T.map (λ m → _ , w , t , Element.nine (element r) , m) (AtLast.mark r w t)
        where
        open import Cubical.Foundations.HLevels using (isPropΠ)
