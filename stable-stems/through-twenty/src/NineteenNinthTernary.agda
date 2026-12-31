{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NineteenNinthTernary where

-- The order-three rim on S⁷ dies after two suspensions. Its
-- nonzero image in the two-letter stage detects the incoming
-- third-stem boundary of the 24-cell.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)

private module NineteenNinthRim where
  -- The octonionic splitting reads the projected S¹⁵ rim as twice
  -- the identity up to sign. It detects the kernel on both sides
  -- of the lower suspension.

  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
  open import Cubical.Algebra.Group.Base using (GroupStr)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm; isSurjective)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import StableStems.Range using (module Stem)
  open import StableStems.Vanishing using (fourth-stem; fifth-stem)
  open import StemSeven.TorsionTransfer using (inverse)
  open import PrimaryHeight using (cancel)
  open import ThreeByThree using (send; Period; Reflects)
  open import MultipleLift using (Divides)
  open import EighthRimGap using (module R; F; V; r; cover; next)
  open R using (module M)
  import FibreLiftingSquare
  import OctonionicSignedColumn
  import TwelfthStable
  open IsGroupHom

  private
    module A = OctonionicSignedColumn.At 24
    E = A.E₇
    j = M.Q.A→B 25
    p = M.Q.fib→A 25
    B = π'Gr 25 (S₊∙ 8)
    X = π'Gr 26 F

    abstract
      onto : isSurjective A.E₁₄
      onto x = let e = fst (Stem.step 11 1) in T.∣ invEq e x , secEq e x ∣₁

      kernel : (z : fst V) → isInIm E (fst p z) → Period 2 V z
      kernel z a = T.rec (S.squash₂ _ _) (λ { (v , t) → subst (Period 2 V) t
        (send {n = 2} r v (A.Via.kernel onto v (subst (isInIm E)
          (sym (cong (fst p) t) ∙ A.P.agrees v) a))) }) (cover (fourth-stem 17) z)

      reflect : Reflects 3 p
      reflect z t k = cancel {V} 3 2 (inverse 3 2 2 1 refl) z t
        (kernel z T.∣ 1π' 25 , pres1 (snd E) ∙ sym k ∣₁)

      zero : (x : fst X) → x ≡ 1π' 27
      zero x = sym (GroupStr.·IdR (snd X) x) ∙ next (fifth-stem 16) (TwelfthStable.stable 1) x

  abstract
    earlier : Reflects 3 (compGroupHom E j)
    earlier x t k = T.rec (S.squash₂ _ _) (λ { (v , a) → A.mono _ (cancel {B} 3 2
      (inverse 3 2 2 1 refl) _ (send {n = 3} E x t)
      (subst (Period 2 B) a (send {n = 2} p v (kernel v T.∣ x , sym a ∣₁)))) })
      (M.Q.Ker-A→B⊂Im-fib→A 25 _ k)

    square : Divides 3 (M.Q.A→B 26)
    square = FibreLiftingSquare.At.square 3 25 M.bottom
      (λ x → T.∣ x , zero (pos 3 ℤ[ X ]· x) ∙ sym (zero x) ∣₁) reflect

open import Cubical.Foundations.Pointed
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; BijectionIsoToGroupEquiv)
open import StableStems.Third using (third-stem)
open import StableStems.Vanishing using (fourth-stem)
open import HopfKernel.AttachmentKernel using (post-surjective; post-injective)
open import StemSeven.TorsionTransfer using (inverse; module Torsion)
open import ChosenCharts using (C)
open import RelativeMultiple using (Killed)
open import ThreeByThree using (send)
open import MultipleLift using (Divides; module By)
open import PrimeTransfer using (module Along)
open import EighteenSevenEightMarked using (module Ternary)
open import EighteenEighthImage using (module Here)
open import CofibrePowers using (onto)
import EighteenNinthLine
import JamesColumnStep
import NinthColumn as Column
module Rim = NineteenNinthRim
import NineteenSeventhTernary as Lower
import NineteenEighthTernary as Middle

module A = JamesColumnStep.At 6 24
E² = A.step
G = π'Gr 27 (S₊∙ 9)
comm = π'-comm 26 {A = S₊∙ 9}
module Primary = Torsion G comm 3

private
  module Q = A.Over Column.Y Column.j
  module P = Q.ByMap Column.comparison Column.agrees
  z = Ternary.value

  abstract
    lost : isInKer A.E² z
    lost = T.rec (S.squash₂ _ _) (λ { (v , t) → sym t ∙
      EighteenNinthLine.reduced v (cong (pos 3 ℤ[ π'Gr 26 (S₊∙ 9) ]·_) t
        ∙ send {n = 3} A.E² z Ternary.period) }) (Here.eighth (fst A.first z))

    high : Divides 3 A.high
    high = By.compose 3 A.next (A.M.Q.A→B 26) Middle.square Rim.square

  module Detect = P.Lost z Ternary.period Ternary.nonzero lost Rim.earlier
    (post-injective 25 Column.comparison (isConnectedFunSubtr 28 3 _ Column.connected))

  module Comparisons {X Y : Pointed₀} (f : X →∙ Y) (c : isConnectedFun 29 (fst f)) where
    b : BijectionIso (π'Gr 26 X) (π'Gr 26 Y)
    BijectionIso.fun b = π'∘∙Hom 26 f
    BijectionIso.inj b = post-injective 26 f c
    BijectionIso.surj b = post-surjective 26 f (isConnectedFunSubtr 28 1 _ c)
    equivalence = BijectionIsoToGroupEquiv b

  module Over (g : S₊∙ 24 →∙ Column.Y) (c : isConnectedFun 29 (fst g)) where
    abstract
      after : Killed 1 (π'Gr 27 Column.Y)
      after = onto (π'∘∙Hom 27 g) 1 (λ x → isContr→isProp (fourth-stem 18) _ _)
        (post-surjective 27 g c)

      transfer : Divides 3 E²
      transfer = P.square 1 (inverse 1 3 1 2 refl) after
        (Detect.reflect 23 8 refl (inverse 3 8 2 5 refl)
          (compGroupEquiv (third-stem 19) (Comparisons.equivalence g c))) high
        (By.equivalence 3 (Comparisons.equivalence Column.comparison
          (isConnectedFunSubtr 29 2 _ Column.connected)))

abstract
  square : Divides 3 E²
  square x y p = T.rec T.squash₁ (λ { (g , c) → Over.transfer g c x y p }) Column.cover

private module Transfer = Along 3 Lower.comm comm E² square Lower.reduced
open Transfer public using (equivalence; reduce) renaming (target to reduced)

chart : GroupEquiv (C 3) Primary.group
chart = compGroupEquiv Lower.chart equivalence

generator = fst E² Lower.generator

marked : fst (fst (fst chart) fone) ≡ generator
marked = refl

twenty-eight-nine : GroupEquiv (C 3) Primary.group
twenty-eight-nine = chart
