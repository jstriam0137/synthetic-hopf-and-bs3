{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module EighteenFourthExponent where

-- The quaternionic splitting and the binary exponent on S³
-- bound the exponent on S⁴ independently of the extension on S⁵.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_; _^_)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Fin.Base using (Fin)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import ChosenCharts using (C; _⊕_)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemThree.FiniteFamilyBound using (isPropBound)
open import ThreeByThree using (send; Period)
open import OddSphereFiniteness using (module Odd)
open import UnstableClient using (quaternionic)
open import BoundedSuspension using (Bounded)
open import FifteenSevenLower using (B₇)
open import FifteenThroughSeven using (G₇)
open import FifteenMiddle using (twenty-two-seven)
open import EighteenFourthBinaryImage using (A₄; c₄)
open import EighteenThirdKernel using (G; c)
open import FifteenBinaryAxes using (Z; all; eight; module At)
open import FiniteKernelLift using (Family)
open import BinaryBounds using (Upper)
import BinaryProductBound
import EighteenThirdExponent

split : GroupEquiv (B₇ ⊕ G) A₄
split = quaternionic 20
private module P = BinaryProductBound.At c₄ c split

module Seven (a : GroupEquiv G₇ B₇) where
  open At (C 8) a public using (binary; mono; cover)

  family : Family 64 (fst B₇)
  family = (λ i → fst binary (fst all i)) , λ {i} {j} q →
    sym (Cubical.Foundations.Equiv.retEq all i) ∙ cong (invEq all) (mono q) ∙ Cubical.Foundations.Equiv.retEq all j

  abstract
    order : (i : Fin 64) → Period 8 B₇ (fst family i)
    order i = send {n = 8} binary _ (eight (fst all i))

    reduced : (r : ℕ) (u : fst B₇) → Period (2 ^ r) B₇ u → Period 8 B₇ u
    reduced r u t = let x , e = cover r u t in subst (Period 8 B₇) e (send {n = 8} binary x (eight x))

private
  u : GroupHom A₄ B₇
  u = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv split)) (fst , makeIsGroupHom (λ _ _ → refl))
  v : GroupHom A₄ G
  v = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv split)) (snd , makeIsGroupHom (λ _ _ → refl))

  abstract
    period : (x : fst B₇) (y : fst G) → Period 8 B₇ x → Period 4 G y → Period 8 (B₇ ⊕ G) (x , y)
    period x y p q = ≡-× p (multiply G y 2 4 ∙ cong (pos 2 ℤ[ G ]·_) q ∙ rUnitℤ· G _)

abstract
  finite : Bounded A₄
  finite = T.map2 (λ { (m , a) (n , b) → n + m · suc n , P.finite m n a b })
    (Odd.bounded 2 14) (Odd.bounded 0 17)

  reduced : (r : ℕ) (x : fst A₄) → Period (2 ^ r) A₄ x → Period 8 A₄ x
  reduced r x t = T.rec (S.squash₂ _ _) (λ a → subst (Period 8 A₄) (secEq (fst split) x)
    (send {n = 8} (GroupEquiv→GroupHom split) (fst u x , fst v x) (period (fst u x) (fst v x)
      (Seven.reduced a r _ (send {n = 2 ^ r} u x t))
      (EighteenThirdExponent.reduced r _ (send {n = 2 ^ r} v x t))))) twenty-two-seven

  cancel : Upper {A₄} 1024 c₄ → Upper {G} 16 c
  cancel small r = T.rec (isPropBound _ _) (λ a →
    P.bound 63 16 3 small (Seven.family a) (Seven.order a) r) twenty-two-seven
