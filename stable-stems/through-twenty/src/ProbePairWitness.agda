{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module ProbePairWitness where

-- Identify the two residual words on G. One is Sq⁵ of the
-- integral equation, so it disappears on U. The other is Sq⁹v.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; suc; zero)
open import Cubical.Data.List.Base using ([]; _∷_)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomHom∙; coHomFun∙; 0ₕ∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM; isHomogeneousEM)
open import HopfInvariantOne.Geometry.ProductCohomologyRange using (Product∙)
open import HopfInvariantOne.Geometry.SteenrodConnecting using (SqRed⁺; SqRed⁺-natural; SqRed⁺Hom)
open import AdamsTerms using (H; module At)
open import SuspendedProjectiveClass using (K)

private module ProbePairSplit where
  -- Classes of degree 60 on the projective factor vanish. Thus
  -- restriction to the two Eilenberg–Mac Lane factors is faithful.
  open IsGroupHom

  import BinarySubspace as Sub

  open import Cubical.Homotopy.Connected
  open import HopfInvariantOne.Geometry.DeloopConnectivity using (connected-sigma)
  open import TowerProbe using (P; G; iv; ir; module L)
  open import TowerProbeLines using (gap60)
  open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
  import StablePrimitiveClass as Primitive

  private
    abstract
      rising : (n : ℕ) → isConnected n (typ (L.U n))
      rising zero = isConnectedZero _
      rising (suc n) = isConnectedSusp n (rising n)

      a : isConnected 42 (typ (K 51))
      a = isConnectedSubtr 42 10 (isConnectedEM 51)
      b : isConnected 42 (typ (K 48))
      b = isConnectedSubtr 42 7 (isConnectedEM 48)

    module U = Primitive.Split ℤ/2 60 40 40 {P} {Product∙ (K 51) (K 48)}
      (isConnectedSubtr 42 1 (rising 43))
      (connected-sigma {A = typ (K 51)} {B = λ _ → typ (K 48)} 42 a (λ _ → b)) (20 , refl)
      using (combine; p; q; r)
    module J = Primitive.Split ℤ/2 60 40 40 {K 51} {K 48} a b (20 , refl) using (D; combine; l; r)
    module F = Functor ℤ/2 60 using (compose)
    module A = AbGroupStr (snd (H G 60))
    module B₀ = AbGroupStr (snd (H J.D 60))
    module C = AbGroupStr (snd (H (K 51) 60))
    module D = AbGroupStr (snd (H (K 48) 60))

  abstract
    same : (x y : fst (H G 60)) →
      coHomFun∙ 60 iv x ≡ coHomFun∙ 60 iv y →
      coHomFun∙ 60 ir x ≡ coHomFun∙ 60 ir y → x ≡ y
    same x y p q = U.combine x _ _ (gap60 _) refl
      ∙ cong (λ z → coHomFun∙ 60 U.p (0ₕ∙ 60) A.+ coHomFun∙ 60 U.q z) reduced
      ∙ sym (U.combine y _ _ (gap60 _) refl)
      where
      reduced : coHomFun∙ 60 U.r x ≡ coHomFun∙ 60 U.r y
      reduced = J.combine (coHomFun∙ 60 U.r x) _ _
        (F.compose J.l U.r x ∙ p ∙ sym (F.compose J.l U.r y))
        (F.compose J.r U.r x ∙ q ∙ sym (F.compose J.r U.r y))
        ∙ sym (J.combine (coHomFun∙ 60 U.r y) _ _ refl refl)

open import Cubical.Data.Bool using (Bool; true; false; if_then_else_)
open IsGroupHom

open import TowerProbeEquations using (module C)
open import TowerProbe using (G; iv; ir)
open import HopfInvariantOne.Geometry.CofiberCohomologyExact using (module Functor)
import ProbeSecondKernel as V₀
import ProbeThirdKernel as R₀
module V = V₀.Certified
module R = R₀.Certified

open import TowerProbe using (v)
open import ProbeAxesValues using (module Second; module Third; u₄₈; u₅₁)
import HopfInvariantOne.Algebra.AdemWordCancellation as Cancel

a b : fst (H G 60)
a = SqRed⁺ 51 9 ∣ v ∣₂
b = SqRed⁺ 55 5 C.h

private
  module A = At (K 48)
  module B₁ = At (K 51) using (module M; module R; V; two)
  module L = Cancel.At.With A.V A.M.action A.two (fst (A.R.embed 48) u₄₈) using (sound)
  module M = Cancel.At.With B₁.V B₁.M.action B₁.two (fst (B₁.R.embed 51) u₅₁)
  module F = AbGroupStr (snd A.V)
  module F₁ = AbGroupStr (snd B₁.V)

  abstract
    right : SqRed⁺ 55 5 (SqRed⁺ 51 4 (SqRed⁺ 48 3 u₄₈)) ≡ R.value
    right = A.R.faithful 60 _ _ (A.R.word-agrees 48 (5 ∷ 4 ∷ 3 ∷ []) u₄₈
      ∙ sym (F.+IdR _) ∙ sym (L.sound 10 ((5 ∷ 4 ∷ 3 ∷ []) ∷ []))
      ∙ L.sound 10 ((9 ∷ 3 ∷ []) ∷ []) ∙ F.+IdR _
      ∙ sym (R.S.reads (9 ∷ 3 ∷ []) refl))

    left : SqRed⁺ 55 5 (SqRed⁺ 52 3 (SqRed⁺ 51 1 u₅₁)) ≡ 0ₕ∙ 60
    left = B₁.R.faithful 60 _ _ (B₁.R.word-agrees 51 (5 ∷ 3 ∷ 1 ∷ []) u₅₁
      ∙ sym (F₁.+IdR _) ∙ M.cancels 10 ((5 ∷ 3 ∷ 1 ∷ []) ∷ []) refl
      ∙ sym (pres1 (snd (B₁.R.embed 60))))

abstract
  av : coHomFun∙ 60 iv a ≡ V.value
  av = SqRed⁺-natural 51 9 iv ∣ v ∣₂ ∙ cong (SqRed⁺ 51 9)
    (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl))
    ∙ sym (transportRefl _ ) ∙ V.A.on-point (9 ∷ []) refl

  ar : coHomFun∙ 60 ir a ≡ 0ₕ∙ 60
  ar = SqRed⁺-natural 51 9 ir ∣ v ∣₂ ∙ cong (SqRed⁺ 51 9)
    (cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM {G = ℤ/2} 51) refl))
    ∙ pres1 (snd (SqRed⁺Hom {A = K 48} 51 9))

  bv : coHomFun∙ 60 iv b ≡ 0ₕ∙ 60
  bv = SqRed⁺-natural 55 5 iv C.h ∙ cong (SqRed⁺ 55 5) (Second.A.base ∙ Second.base) ∙ left

  br : coHomFun∙ 60 ir b ≡ R.value
  br = SqRed⁺-natural 55 5 ir C.h ∙ cong (SqRed⁺ 55 5) (Third.A.base ∙ Third.base) ∙ right

module G₁ = AbGroupStr (snd (H G 60))
module G₂ = AbGroupStr (snd (H (K 51) 60))
module G₃ = AbGroupStr (snd (H (K 48) 60))

abstract
  combine : (x : fst (H G 60)) (i k : Bool) →
    coHomFun∙ 60 iv x ≡ V.D.scale V.value i →
    coHomFun∙ 60 ir x ≡ R.D.scale R.value k →
    x ≡ G₁._+_ (if i then a else 0ₕ∙ 60) (if k then b else 0ₕ∙ 60)
  combine x false false p q = ProbePairSplit.same x (0ₕ∙ 60)
    (p ∙ sym (pres1 (snd (coHomHom∙ 60 iv)))) (q ∙ sym (pres1 (snd (coHomHom∙ 60 ir))))
    ∙ sym (G₁.+IdR _)
  combine x true false p q = ProbePairSplit.same x a (p ∙ sym av) (q ∙ sym ar)
    ∙ sym (G₁.+IdR a)
  combine x false true p q = ProbePairSplit.same x b (p ∙ sym bv) (q ∙ sym br)
    ∙ sym (G₁.+IdL b)
  combine x true true p q = ProbePairSplit.same x (a G₁.+ b)
    (p ∙ sym (pres· (snd (coHomHom∙ 60 iv)) a b ∙ cong₂ G₂._+_ av bv ∙ G₂.+IdR _))
    (q ∙ sym (pres· (snd (coHomHom∙ 60 ir)) a b ∙ cong₂ G₃._+_ ar br ∙ G₃.+IdL _))
