{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ThirteenJames where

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
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap)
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
open import LowProducts using (η)
open import MuProduct using (module Right)
open import HopfLiftDesuspension using (suspend-composite-at)
import TwelfthUpper as U
import TwelfthStable
import TwelfthUpperCharts
import TwelfthTenChart
import EtaSuspensionMarks
import JamesInvariant as J
import CyclicCorrection as C

-- Groups π_{n+13}(Sⁿ). The two James corrections are η multiples
-- of the marked twelfth-stem generators on S¹¹ and S¹².
module Eight = J.James 6 18 (1 , refl) (0 , refl)
module Nine = J.James 7 19 (3 , refl) (2 , refl)
module Ten = J.James 8 20 (5 , refl) (4 , refl)
module Eleven = J.James 9 21 (7 , refl) (6 , refl)
module Twelve = TwelfthStable.Next.H

A₈ = π'Gr 20 (S₊∙ 8)
A₉ = Eight.Y
A₁₀ = Nine.Y
A₁₁ = Ten.Y
A₁₂ = Eleven.Y
A₁₃ = Twelve.Y
A₁₄ = π'Gr 26 (S₊∙ 14)
Stable = Stem.G 13 0

E₈ = Eight.E
E₉ = Nine.E
E₁₀ = Ten.E
E₁₁ = Eleven.E
E₁₂ = Twelve.E
E₁₃ = suspMapπ'Hom {A = S₊∙ 13} 25
E₁₄ = suspMapπ'Hom {A = S₊∙ 14} 26
H₁₁ = Ten.H
H₁₂ = Eleven.H

private
  module Marks = TwelfthUpperCharts.At TwelfthStable.nonzero
  module Law₁₁ = J.With 8 19 (6 , refl) (5 , refl) {20} (η 17) (5 , refl) (4 , refl)
  module Law₁₂ = J.With 9 20 (8 , refl) (7 , refl) {21} (η 18) (7 , refl) (6 , refl)
  module Previous = U.Diagram
  module Whitehead = U.Obstructions

  abstract
    commute : (m n : ℕ) (u : S₊∙ (suc (suc n)) →∙ S₊∙ (suc n)) (x : π' (suc n) (S₊∙ (suc m))) →
      S.map (suspMap {A = S₊∙ (suc m)} (suc n)) (S.map (_∘∙ u) x) ≡
      S.map (_∘∙ suspMap (suc n) u) (S.map (suspMap {A = S₊∙ (suc m)} n) x)
    commute m n u = S.elim (λ _ → S.isSetPathImplicit) λ f →
      cong S.∣_∣₂ (suspend-composite-at n (suc n) f u)

c₁₁ : fst A₁₁
c₁₁ = fst (Right.by-η (S₊∙ 11) 20) Marks.generator
c₁₂ : fst A₁₂
c₁₂ = fst (Right.by-η (S₊∙ 12) 21) Marks.second-generator

abstract
  high : fst H₁₂ c₁₂ ≡ fst (fst (second-stem 17)) (1 , tt)
  high = Law₁₂.natural Marks.second-generator
    ∙ cong (fst (Right.by-η (S₊∙ 21) 19)) Marks.second-james ∙ EtaSuspensionMarks.high

  low : fst H₁₁ c₁₁ ≡ pos 12 ℤ[ Stem.G 3 14 ]· fst (fst (third-stem 14)) (1 , tt)
  low = Law₁₁.natural Marks.generator
    ∙ cong (fst (Right.by-η (S₊∙ 19) 18)) Marks.james ∙ EtaSuspensionMarks.low

  high-dies : isInKer (iterate 24 11 2) c₁₂
  high-dies = cong (fst E₁₃) (commute 11 23 (η 21) Marks.second-generator)
    ∙ commute 12 24 (η 22) (fst Previous.E₁₂ Marks.second-generator)
    ∙ cong (fst (Right.by-η (S₊∙ 14) 23)) (cong (fst Previous.E₁₃) Marks.second-suspension
      ∙ Previous.Thirteen.square-suspends-to-zero)
    ∙ pres1 (snd (Right.by-η (S₊∙ 14) 23))

  low-dies : isInKer (iterate 23 10 2) c₁₁
  low-dies = cong (fst E₁₂) (commute 10 22 (η 20) Marks.generator)
    ∙ commute 11 23 (η 21) (fst Previous.E₁₁ Marks.generator)
    ∙ cong (fst (Right.by-η (S₊∙ 13) 22)) (cong (fst Previous.E₁₂) Marks.suspension
      ∙ Previous.Twelve.Current.killed Whitehead.η₂₃)
    ∙ pres1 (snd (Right.by-η (S₊∙ 13) 22))
