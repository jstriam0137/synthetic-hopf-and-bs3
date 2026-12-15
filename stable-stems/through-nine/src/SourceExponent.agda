{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SourceExponent where

-- Stop the evaluation after ONE suspension of π₁₁(S³).
-- The quaternionic Hopf sequence reflects zero at this stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected; isConnectedPathSⁿ)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; suspFunComp; suspFunConst)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π')
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.EnhancedChain using (Enhanced; stages)
open import StemSeven.NineRunExcision using (up)
open import StemSeven.CircleExponents using (Exponent)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.EtaPre using (module With)
open import SuspendedClasses using (pointed)
import LowDescent
open LowDescent.Four using (A₃; A₄; E₃; faithful)
open import LoopTen using (adj)
open import PairExcision using (Σ²)
import StemEightFiltration as F
import PairExcision
import BottomPower
import TopPair

private
  -- As in LoopTen, normalize the loop at the basepoint. We need
  -- only the one-fold suspension of the adjoint here.
  abstract
    represented : (f : S₊ 10 → L) → Sphere.value 9 f ≡ ST.∣ adj f , refl ∣₂
    represented f = Tr.rec (ST.squash₂ _ _) (λ e →
      cong ST.∣_∣₂ (ΣPathP ((funExt λ
        { north → refl ; south → refl
        ; (merid x i) → λ j → (cong (λ z → f x ∙ sym z) e ∙ sym (rUnit (f x))) j i })
        , refl)))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedPathSⁿ 2 (ptSn 3) (ptSn 3)))
        (f (ptSn 10)) refl))

  module Read {A : Type₀} (f : A → L) where
    eval : Σ² A →∙ S₊∙ 4
    eval = suspFun (adj f) , refl

    abstract
      compare : (y : S₊ 10 → A) → fst E₃ (Sphere.value 9 (f ∘ y))
        ≡ fst (π'∘∙Hom 11 eval) ST.∣ up 2 y , refl ∣₂
      compare y = cong (fst E₃) (represented (f ∘ y))
        ∙ cong ST.∣_∣₂ (sym (With.to-normal (adj (f ∘ y) , refl)))
        ∙ pointed (isConnectedSubtr 3 2 (sphereConnected 4))
          (suspFun (adj (f ∘ y)) , refl) (eval ∘∙ (up 2 y , refl))
          (cong suspFun natural ∙ suspFunComp (adj f) (suspFun y))
        where
        natural : adj (f ∘ y) ≡ adj f ∘ suspFun y
        natural = funExt λ { north → refl ; south → refl ; (merid x i) → refl }

      bottom : {B : Type₀} (i : B → A) → ((b : B) → f (i b) ≡ refl) →
        fst eval ∘ up 2 i ≡ (λ _ → north)
      bottom i zero = sym (suspFunComp (adj f) (suspFun i))
        ∙ cong suspFun (funExt λ { north → refl ; south → refl
          ; (merid x r) → λ s → zero x s r }) ∙ suspFunConst north

module On (e : Enhanced) where
  module X = F.On e
  module P = BottomPower.On e
  private
    module R = Read (P.raise X.read)
    abstract
      eight : (y : S₊ 10 → X.X₈) →
        pos 8 ℤ[ A₃ ]· Sphere.value 9 (P.raise X.read ∘ y) ≡ 1π' 11
      eight y = faithful _ (homPresℤ· E₃ _ (pos 8)
        ∙ cong (pos 8 ℤ[ A₄ ]·_) (R.compare y)
        ∙ T.rec (ST.squash₂ _ _) (λ p → PairExcision.On.bound e R.eval
          (R.bottom P.bottom p) (TopPair.On.eight e) ST.∣ up 2 y , refl ∣₂)
          (P.null X.read))

  abstract
    exponent : Exponent 32 A₃
    exponent x = T.rec (ST.squash₂ _ _) (λ { (y , p) →
      multiply A₃ x 8 4 ∙ cong (pos 8 ℤ[ A₃ ]·_)
        (sym (cong (pos 4 ℤ[ A₃ ]·_) p) ∙ sym (P.scale X.read y)) ∙ eight y })
      (X.represent x)

abstract
  exponent : Exponent 32 A₃
  exponent = T.rec (isPropΠ λ _ → ST.squash₂ _ _) On.exponent stages
