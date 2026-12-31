{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineteenThirdJames where

-- The boundary with source π₂₂(S⁵) has order four on the
-- long coordinate. Its kernel is the double suspension of
-- the two short coordinates on S³.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Nat using (ℕ; zero; suc; _^_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import StemSeven.TorsionTransfer using (Inverse; inverse; compose)
open import ThreeByThree using (send; Period)
open import ThirteenLow using (module Hopf)
open import ReflectingJamesReadout using (james)
open import JamesTest using (Agreement)
open import ThirdJamesMark using (module L)
open import SeventeenLowMarked using (twenty-three)
open import SeventeenFifthMarked using (twenty-two-five; plane)
open import SeventeenSixExact using (A₅)
open import SeventeenThirdIntegral using (P)
open import SplitKernel using (Klein)
open import KleinByKlein using (Model; two)
open import EighteenThirdInput using (embed)
open import EighteenThirdKernel using (e; X; four; c₂; exp; module On)
open import NineteenThirdTransition using (p; q; G; z; Correction; Cases)
import CyclicPlaneKernel as Axis
import DivisibleKernelImage
import PlaneExchange
import BinaryEHPKernel
open IsGroupHom

H = L.H james 20
Y = π'Gr 22 (S₊∙ 5)
project = GroupEquiv→GroupHom (invGroupEquiv twenty-two-five)
b = compGroupHom H project
tail : GroupHom Model Klein
tail = snd , makeIsGroupHom (λ _ _ → refl)
read = compGroupHom b tail

module At (r : Agreement james) (fix : Correction) where
  private module A = On james r
  module D = A.With twenty-three

  private
    module E = BinaryEHPKernel.At.On (S₊∙ 2) (S₊∙ 4) james A.J.D.X.j (λ _ → refl) 19 using (module With)
  i = compGroupHom D.inclusion A.i
  d = compGroupHom (GroupEquiv→GroupHom twenty-two-five) A.d
  private
    module Compare = DivisibleKernelImage.At c₂ A.i A.divide 3 2 exp using (kernel)
    direct = compGroupEquiv twenty-three e
    abstract
      inject : isInjective i
      inject x t = cong fst (sym (retEq (fst direct) (fst embed x))
        ∙ cong (invEq (fst direct)) (sym (snd (inverse 4 3 3 2 refl) X (fst D.inclusion x)
          (send {n = 4} D.inclusion x (four x)))
          ∙ cong (pos 3 ℤ[ X ]·_) (Compare.kernel _ t) ∙ rUnitℤ· X (pos 3) ∙ sym (pres1 (snd direct)))
        ∙ retEq (fst direct) (GroupStr.1g (snd P)))

      before : (x : fst Model) → isInKer p x → isInIm d (fst i x)
      before x t = T.map (λ { (v , s) → invEq (fst twenty-two-five) v ,
        cong (fst A.d) (secEq (fst twenty-two-five) v) ∙ s }) (A.previous (fst D.inclusion x) t)

      off : (x : fst Klein) → isInKer d (fst Axis.plane x)
      off x = cong (fst A.d) (plane x) ∙ A.lift (fst D.R.lower (fst Axis.plane x))
        (send {n = 2} (compGroupHom Axis.plane D.R.lower) x (two x))

      exact : (x : fst G) → isInKer A.d (fst H x)
      exact x = A.F.Im-A→B⊂Ker-B→fib 19 _ T.∣ fst (L.Source.down 20) x ,
        sym (Iso.ret (fst A.V.adj) _) ∣₁

    module B = PlaneExchange.Boundary p d i inject off before fix using (plane-only)
  abstract
    plane-only : (x : fst G) → fst b x ≡ fst Axis.plane (fst read x)
    plane-only x = B.plane-only (fst b x) (cong (fst A.d) (secEq (fst twenty-two-five) _) ∙ exact x)
    kernel : (x : fst G) → isInKer read x → isInKer H x
    kernel x t = sym (secEq (fst twenty-two-five) _) ∙ cong (fst (fst twenty-two-five))
      (plane-only x ∙ cong (fst Axis.plane) t) ∙ pres1 (snd twenty-two-five)
  module With (order : (x : fst Y) → Period 24 Y x) where
    module R = E.With A.J.Cancellation.cancel 3 1 order
    private
      power : (n : ℕ) → Inverse 3 (2 ^ n)
      power zero = inverse 3 1 1 0 refl
      power (suc n) = compose (inverse 3 2 2 1 refl) (power n)
    abstract
      project₂ : (k : ℕ) (x : fst G) → Period (2 ^ k) G x → isInKer read x → isInIm q x
      project₂ k x t w = T.map (λ { (v , e′) → invEq (fst (Hopf.chart 18)) v ,
        cong (fst (suspMapπ'Hom {A = S₊∙ 2} 20)) (secEq (fst (Hopf.chart 18)) v) ∙ e′ })
        (R.descend k (power k) x (kernel x w) T.∣ 1π' 21 , pres1 (snd (suspMapπ'Hom {A = S₊∙ 2} 20)) ∙ sym t ∣₁)
