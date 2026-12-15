{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineCellExponent where

-- Stop the evaluation after one suspension of π₁₂(S³).
-- The quaternionic Hopf sequence reflects zero at this stage.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected; isConnectedPathSⁿ)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; suspFunComp; suspFunConst)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'∘∙Hom; 1π'; π'Gr)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.ProjectiveExtension using (L; power; module Sphere)
open import StemSeven.EnhancedChain using (Enhanced; stages)
open import StemSeven.NineRunExcision using (up)
open import StemSeven.CircleExponents using (Exponent)
open import StemThree.TwoPrimaryReadout using (multiply)
open import StemSeven.EtaPre using (module With)
open import SuspendedClasses using (pointed)
open import LoopTen using (adj)
open import PairExcision using (Σ²)
open import Cubical.Algebra.Group.Morphisms using (isInjective; IsGroupHom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import StemSeven.FourthStem using (q; chart)
open import StemSeven.SphereAction using (scale)
open import StemSeven.PairCollapse using (inc)
open import StemSeven.CellChain using (module On)
import Cubical.HITs.Pushout as P
import StemSeven.JamesCoordinates as Coordinates
import StemSeven.NineRunLift as Lift7
import BottomPower
import NineCellBound
import NineCellCompress as Compression

A₃ = Compression.A
A₄ = π'Gr 12 (S₊∙ 4)
E₃ = suspMapπ'Hom {A = S₊∙ 3} 11

private
  module Q = Coordinates.On q chart 11
  abstract
    faithful : isInjective E₃
    faithful x p = Q.injective x (cong (fst Q.∂) p ∙ IsGroupHom.pres1 (snd Q.∂))

private
  -- As in LoopTen, normalize the loop at the basepoint. We need
  -- only the one-fold suspension of the adjoint here.
  abstract
    represented : (f : S₊ 11 → L) → Sphere.value 10 f ≡ ST.∣ adj f , refl ∣₂
    represented f = Tr.rec (ST.squash₂ _ _) (λ e →
      cong ST.∣_∣₂ (ΣPathP ((funExt λ
        { north → refl ; south → refl
        ; (merid x i) → λ j → (cong (λ z → f x ∙ sym z) e ∙ sym (rUnit (f x))) j i })
        , refl)))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedPathSⁿ 2 (ptSn 3) (ptSn 3)))
        (f (ptSn 11)) refl))

  module Read {A : Type₀} (f : A → L) where
    eval : Σ² A →∙ S₊∙ 4
    eval = suspFun (adj f) , refl

    abstract
      compare : (y : S₊ 11 → A) → fst E₃ (Sphere.value 10 (f ∘ y))
        ≡ fst (π'∘∙Hom 12 eval) ST.∣ up 2 y , refl ∣₂
      compare y = cong (fst E₃) (represented (f ∘ y))
        ∙ cong ST.∣_∣₂ (sym (With.to-normal (adj (f ∘ y) , refl)))
        ∙ pointed (isConnectedSubtr 3 2 (sphereConnected 4))
          (suspFun (adj (f ∘ y)) , refl) (eval ∘∙ (up 2 y , refl))
          (cong suspFun natural ∙ suspFunComp (adj f) (suspFun y))
        where
        natural : adj (f ∘ y) ≡ adj f ∘ suspFun y
        natural = funExt λ { north → refl ; south → refl ; (merid x i) → refl }


    abstract
      kill : NineCellBound.Everywhere 32 (typ (Σ² A)) → (y : S₊ 11 → A) →
        pos 32 ℤ[ A₃ ]· Sphere.value 10 (f ∘ y) ≡ 1π' 12
      kill ex y = faithful _ (homPresℤ· E₃ _ (pos 32)
        ∙ cong (pos 32 ℤ[ A₄ ]·_) (compare y)
        ∙ sym (homPresℤ· (π'∘∙Hom 12 eval) _ (pos 32))
        ∙ cong (fst (π'∘∙Hom 12 eval)) (ex north ST.∣ up 2 y , refl ∣₂)
        ∙ IsGroupHom.pres1 (snd (π'∘∙Hom 12 eval)))

module Stage (e : Enhanced) where
  open Enhanced e
  open On t using (link; X₁₀)
  module C = NineCellBound.On e
  private
    open Lift7.On e using (X₇; X₈; c₇)
    module B = BottomPower.On e
    module T₁₀ = LoopTen.For t
    g = inc a₉ ∘ inc a₈
    f : X₁₀ → L
    f = fst ∘ link

    step : {X : Type₀} {Y : Type₀} (a : X → Y) → isConnected 4 Y → isConnected 3 X →
      isConnected 4 (P.cofib a)
    step a cy cx = isConnectedCofib 2 (isConnectedFunCancel' a (λ _ → tt) 3
      (isConnected→isConnectedFun 4 cy) (isConnected→isConnectedFun 3 cx))

    conn : isConnected 4 X₁₀
    conn = step a₉ (step a₈ (step a₇ c₇ (isConnectedSubtr 3 5 (sphereConnected 7)))
      (isConnectedSubtr 3 6 (sphereConnected 8))) (isConnectedSubtr 3 7 (sphereConnected 9))

    module M = Compression.On link conn T₁₀.covers-ten

    abstract
      reaches : (y : S₊ 11 → X₁₀) → pos 128 ℤ[ A₃ ]· Sphere.value 10 (f ∘ y) ≡ 1π' 12
      reaches y = multiply A₃ _ 32 4 ∙ cong (pos 32 ℤ[ A₃ ]·_) (sym (scale 10 4 (f ∘ y)))
        ∙ T.rec (ST.squash₂ _ _) (λ p →
          let s , h = C.descend (power 4 ∘ f) refl p in
          cong (pos 32 ℤ[ A₃ ]·_) (cong (Sphere.value 10) (funExt λ t → sym (h (y t))))
            ∙ Read.kill s C.bound (C.q10 ∘ y)) (B.null (f ∘ g))

  abstract
    kill : Exponent 256 A₃
    kill x = T.rec (ST.squash₂ _ _) (λ { (v , p) →
      multiply A₃ x 128 2 ∙ cong (pos 128 ℤ[ A₃ ]·_) (sym p) ∙ reaches v }) (M.compress x)

abstract
  exponent : Exponent 256 A₃
  exponent = T.rec (isPropΠ λ _ → ST.squash₂ _ _) Stage.kill stages
