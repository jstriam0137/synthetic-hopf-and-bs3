{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenBinaryBounds where

-- Work with arbitrary dyadic torsion subgroups. The two cyclic
-- Whitehead columns at S¹⁶ and S¹² cost at most 8 and 16,
-- respectively. Their matching Hopf maps save the same factors.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; _+_; suc)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; 1π')
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Morphisms
open import StableStems.ClassicalLow using (first)
open import StableSecond using (second-stem)
open import StableStems.Third using (third-stem)
open import MarkedSixth using (sixth-stem)
open import MarkedSeventh using (seventh-stem)
open import StableStems.Range using (module Stem)
open import StemSeven.TorsionTransfer using (two; Comm)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.FiniteFamilyBound using (source-bound)
open import StemThree.BoundTransfers using (fin-bound)
open import BoundedSuspension using (Bounded)
open import OddSphereFiniteness using (module Odd)
open import BinaryBounds using (Upper; Image)
open import BinaryDescent using (module Step; from-primary)
open import EighteenUpperColumns hiding (sixteen; seventeen; eighteen)
import EighteenUpperParity as Parity
import EighteenUpper
import EighteenMiddleColumns as Mid
import JamesInvariant
import JamesGap
import CyclicPrimaryLine as Line
import CyclicKernelMultiple as Period

A : ℕ → Group₀
A n = π'Gr (17 + n) (S₊∙ n)
c : (n : ℕ) → Comm (A n)
c n = π'-comm (16 + n) {A = S₊∙ n}
S = Stem.G 18 0
s = π'-comm 36 {A = S₊∙ 20}
module R₁₉ = Step (c 19) s E₁₉ using (extend; via)
module R₁₈ = Step (c 18) (c 19) E₁₈
module R₁₇ = Step (c 17) (c 18) E₁₇
module R₁₆ = Step (c 16) (c 17) E₁₆
module R₁₅ = Step (c 15) (c 16) Mid.E₁₅ using (detect; inject)
module R₁₄ = Step (c 14) (c 15) Mid.E₁₄ using (via-mono)
module R₁₃ = Step (c 13) (c 14) Mid.E₁₃ using (via-mono)

module Third = Line.With 6 2 23 (third-stem 26) refl
module LowerThird = Line.With 6 2 23 (third-stem 24) refl
module Seventh = Line.With 14 14 239 (seventh-stem 14) refl
module LowerSeventh = Line.With 14 14 239 (seventh-stem 12) refl
module Sixth = Line.With 0 0 1 (sixth-stem 15) refl
module Twelve = JamesGap.At 10 27
module Eleven = JamesInvariant.James 9 26 (2 , refl) (1 , refl)
E₁₂ = Twelve.E
H₁₂ = Eleven.H
module R₁₂ = Step (c 12) (c 13) E₁₂ using (detect; extend)
module R₁₁ = Step (c 11) (c 12) Eleven.E

private
  label : Fin 2 → fst A₁₉
  label i = fst (fst Parity.chart) (i , 1π' 38)

  abstract
    labels : (x : fst A₁₉) → isInKer E₁₉ x → T.∥ Σ[ i ∈ Fin 2 ] label i ≡ x ∥₁
    labels x t = T.∣ i , cong (λ z → fst (fst Parity.chart) (i , z))
      (sym (sym (Parity.suspends i y) ∙ cong (fst E₁₉) p ∙ t)) ∙ p ∣₁
      where
      i : Fin 2
      i = fst (invEq (fst Parity.chart) x)
      y : fst S
      y = snd (invEq (fst Parity.chart) x)
      p : fst (fst Parity.chart) (i , y) ≡ x
      p = secEq (fst Parity.chart) x

abstract
  nineteen : Upper {A₁₉} 32 (c 19)
  nineteen = R₁₉.extend 16 2 label
    (R₁₉.via 16 (from-primary S s 16 (EighteenUpper.sphere 0)))
    (λ _ x _ → labels x) (source-bound label (fin-bound 2))

  eighteen : Upper {A₁₈} 64 (c 18)
  eighteen = R₁₈.extend 32 2 (fst Eighteen.Current.attaching) (R₁₈.via 32 nineteen)
    (λ _ x _ → Eighteen.Current.preimage (16 , refl) (15 , refl) x)
    (source-bound (fst Eighteen.Current.attaching) (Chart.bound 1 (Stem.G 1 32) (first 32)))

  seventeen : Upper {A₁₇} 128 (c 17)
  seventeen = R₁₇.extend 64 2 (fst Seventeen.Current.attaching) (R₁₇.via 64 eighteen)
    (λ _ x _ → Seventeen.Current.preimage (14 , refl) (13 , refl) x)
    (source-bound (fst Seventeen.Current.attaching) (Chart.bound 1 (Stem.G 2 29) (second-stem 29)))

  sixteen : Upper {A₁₆} 1024 (c 16)
  sixteen = R₁₆.extend 128 8 (fst Sixteen.Current.attaching ∘ fst Third.line)
    (R₁₆.via 128 seventeen) (λ r x t q → Third.At.binary (two 1) (π'-comm 32 {A = S₊∙ 31})
      Sixteen.Current.attaching r x t (Sixteen.Current.preimage (12 , refl) (11 , refl) x q))
    (source-bound (fst Sixteen.Current.attaching ∘ fst Third.line) (fin-bound 8))

  bounded₁₆ : Bounded A₁₆
  bounded₁₆ = T.map (λ { (n , t) → _ ,
    Period.extension Mid.E₁₅ Mid.H₁₆ Mid.J.exact (suc n) 24 t
      (Chart.period 23 _ (third-stem 24)) }) (Odd.bounded 6 17)

  image₁₅ : Image 128 (c 15) Mid.E₁₅
  image₁₅ = R₁₅.detect Mid.H₁₆ Mid.J.suspends Mid.upper bounded₁₆ 7 128 3 sixteen
    LowerThird.family LowerThird.member

  fifteen : Upper {A 15} 128 (c 15)
  fifteen = R₁₅.inject Mid.fifteen 128 image₁₅

  fourteen : Upper {A 14} 128 (c 14)
  fourteen = R₁₄.via-mono Mid.fourteen 128 fifteen

  thirteen : Upper {A 13} 128 (c 13)
  thirteen = R₁₃.via-mono Mid.thirteen 128 fourteen

  image₁₂ : Image 64 (c 12) E₁₂
  image₁₂ = R₁₂.detect Mid.H₁₃ Mid.Twelve.suspends Mid.lower (Odd.bounded 5 17) 1 64 1 thirteen
    Sixth.family Sixth.member

  twelve : Upper {A 12} 1024 (c 12)
  twelve = R₁₂.extend 64 16 (fst Twelve.Current.attaching ∘ fst Seventh.line)
    image₁₂ (λ r x t q → Seventh.At.binary (two 7) (π'-comm 28 {A = S₊∙ 23})
      Twelve.Current.attaching r x t (Twelve.Current.preimage (4 , refl) (3 , refl) x q))
    (source-bound (fst Twelve.Current.attaching ∘ fst Seventh.line) (fin-bound 16))

  bounded₁₂ : Bounded (A 12)
  bounded₁₂ = T.map (λ { (n , t) → _ ,
    Period.extension Eleven.E H₁₂ Eleven.exact (suc n) 240 t
      (Chart.period 239 _ (seventh-stem 12)) }) (Odd.bounded 4 17)
