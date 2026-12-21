{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; GroupEquiv; isInIm; isInKer; isSurjective; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; compSurjective)
open import StableStems.Range using (module Stem)
open import SuspensionComposition using (iterate)
open import StemSeven.Cyclic120 using (module Chart)
open import StableStems.ClassicalLow using (first; first-at-one)
open import StableStems.Third using (third-stem; third-stem-at-one)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import StableSecond using (second-stem; second-stem-at-one)
open IsGroupHom
open import ThirteenJames
import TwelfthStable
import TwelfthTenChart
import CyclicCorrection as C
import NineKernel as K

private
  module A = Chart 1 Eleven.Z (second-stem 17)
  module B = C.Column 23 11 (third-stem 14) TwelfthTenChart.ten Ten.P
    (cong (fst Ten.P) (third-stem-at-one 14) ∙ sym TwelfthTenChart.at-one)

  abstract
    upper : (x : fst A₁₂) → Σ[ k ∈ ℕ ] pos k ℤ[ Eleven.Z ]· fst H₁₂ c₁₂ ≡ fst H₁₂ x
    upper x = k , cong (pos k ℤ[ Eleven.Z ]·_) high ∙ A.generates (fst H₁₂ x)
      where
      k : ℕ
      k = fst (invEq (fst (second-stem 17)) (fst H₁₂ x))

    middle : (x : fst A₁₁) → Σ[ k ∈ ℕ ] pos k ℤ[ Ten.Z ]· fst H₁₁ c₁₁ ≡ fst H₁₁ x
    middle x = let k , e = B.generates (fst H₁₁ x) (Ten.killed x)
              in k , cong (pos k ℤ[ Ten.Z ]·_) low ∙ e

  module Up = C.Along E₁₁ H₁₂ (iterate 24 11 2) Eleven.exact c₁₂ high-dies upper
  module Low = C.Along E₁₀ H₁₁ (iterate 23 10 2) Ten.exact c₁₁ low-dies middle
  module K₉ = K.James.Degree 7 20
  module K₁₀ = K.James.Degree 8 21

abstract
  eight : isSurjective E₈
  eight x = Eight.exact x (isContr→isProp (fifth-stem 8) _ _)

  nine : isSurjective E₉
  nine x = Nine.exact x (isContr→isProp (fourth-stem 11) _ _)

  nine-mono : isInjective E₉
  nine-mono x p = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
    ∙ cong (fst K₉.attaching) (isContr→isProp (fifth-stem 10) v (1π' 22))
    ∙ pres1 (snd K₉.attaching) }) (K₉.preimage (3 , refl) (2 , refl) x p)

  ten-mono : isInjective E₁₀
  ten-mono x p = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t
    ∙ cong (fst K₁₀.attaching) (isContr→isProp (fourth-stem 13) v (1π' 23))
    ∙ pres1 (snd K₁₀.attaching) }) (K₁₀.preimage (5 , refl) (4 , refl) x p)

  ten : (x : fst A₁₁) → isInIm (iterate 22 9 3) (fst (iterate 23 10 2) x)
  ten = Low.descend

  eleven : (x : fst A₁₂) → isInIm (iterate 23 10 3) (fst (iterate 24 11 2) x)
  eleven = Up.descend

  twelve : isSurjective E₁₂
  twelve = TwelfthStable.Next.onto

  -- Every suspended class from S¹³ can be represented from S⁸.
  through : (x : fst A₁₃) → isInIm (iterate 20 7 6) (fst E₁₃ x)
  through x = T.rec T.squash₁ (λ { (y , p) → T.rec T.squash₁ (λ { (z , q) →
    T.rec T.squash₁ (λ { (w , t) → T.map (λ { (u , r) → u ,
      cong (fst (iterate 22 9 4)) r ∙ cong (fst E₁₃) t ∙ q ∙ cong (fst E₁₃) p })
      (compSurjective E₈ E₉ eight nine w) }) (ten z) }) (eleven y) }) (twelve x)

  stabilize : isSurjective (iterate 25 12 2) → isSurjective (iterate 20 7 7)
  stabilize onto x = T.rec T.squash₁ (λ { (y , p) → T.map
    (λ { (z , q) → z , cong (fst E₁₄) q ∙ p }) (through y) }) (onto x)
