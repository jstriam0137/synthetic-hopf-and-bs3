{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StableStems.SixthSuspension where

-- Fifth suspension on π₉(S³) is zero, before any postcomposition.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit; rCancel)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected; isConnectedPathSⁿ)
open import Cubical.HITs.Susp using (north; south; merid; suspFun; suspFunComp; suspFunConst)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; botᵣ)
open import StemSeven.ProjectiveExtension using (L; module Sphere)
open import StemSeven.EnhancedChain using (Enhanced; stages)
open import StemSeven.PairCollapse using (inc; module Under)
open import StemSeven.NineRunExcision using (up; compose; quotient; c-up; cf-up)
open import StemSeven.NineRunRead using (E)
open import StemSeven.EtaPre using (module With)
open import StemSeven.FourthStem using (fourth-stem)
open import StemSeven.FifthStem using (fifth-stem)
open import StemSeven.ThirdPrimary using (covers)
open import JoinCompositionClass using (mark-path)
open import StableStems.SixthProducts using (G)
import StableStems.SixthCells as Cells
import StemSeven.NineRunBottom as Bottom
import StemSeven.NineRunLift as Lift7
import StemSeven.NineRunSplit as Split
import StemSeven.NineRunShort as Short

private
  class : (S₊ 13 → S₊ 7) → fst G
  class f = ST.∣ suspFun f , refl ∣₂

  adj : {A : Type₀} → (A → L) → Cubical.HITs.Susp.Susp A → S₊ 3
  adj f north = ptSn 3
  adj f south = ptSn 3
  adj f (merid x i) = f x i

  abstract
    five : (r : S₊∙ 9 →∙ S₊∙ 3) → fst E ST.∣ r ∣₂ ≡ class (up 4 (fst r))
    five r =
      let a = suspMap 8 r
          b = suspMap 9 a
          c = suspMap 10 b
          d = suspMap 11 c
      in cong ST.∣_∣₂ (sym (With.to-normal d) ∙ cong With.straight
        (sym (With.to-normal c) ∙ cong With.straight
        (sym (With.to-normal b) ∙ cong With.straight
        (sym (With.to-normal a) ∙ cong With.straight (sym (With.to-normal r))))))

    read : {A : Type₀} (f : A → L) (y : S₊ 8 → A) →
      fst E (Sphere.value 7 (f ∘ y)) ≡ class (up 4 (adj f) ∘ up 5 y)
    read f y = Tr.rec (ST.squash₂ _ _) (λ p →
      let h = f ∘ y
          u = botᵣ {A = S₊∙ 2} 8 ((λ x → h x ∙ sym (h (ptSn 8))) , rCancel _)
          path : fst u ≡ adj f ∘ suspFun y
          path = funExt λ { north → refl ; south → refl
            ; (merid x i) → λ j → (cong (λ z → h x ∙ sym z) p ∙ sym (rUnit (h x))) j i }
      in five u ∙ cong class (cong (up 4) path ∙ compose 4 (adj f) (suspFun y)))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 1 (isConnectedPathSⁿ 2 (ptSn 3) (ptSn 3)))
        (f (y (ptSn 8))) refl))

  module On (e : Enhanced) where
    open Enhanced e using (a₃; a₄; a₅; a₆)
    open Lift7.On e using (X₇; r₇; seven; c₄)
    i = up 5 (inc a₆)
    g = up 4 (adj r₇)
    module K = Split.For i (quotient 5 (inc a₆) (Under.sphere a₆))
    module C = Split.Cell a₆

    c₅ : isConnected 4 (P.cofib a₄)
    c₅ = isConnectedCofib 2 (isConnectedFunCancel' a₄ (λ _ → tt) 3
      (isConnected→isConnectedFun 4 c₄)
      (isConnected→isConnectedFun 3 (isConnectedSubtr 3 2 (sphereConnected 4))))

    module F = Cells.Filter (up 5 (inc a₃)) (up 5 (inc a₄)) (up 5 (inc a₅))
      (quotient 5 (inc a₃) (Under.sphere a₃)) (quotient 5 (inc a₄) (Under.sphere a₄))
      (quotient 5 (inc a₅) (Under.sphere a₅)) (c-up 5 4 c₅)
      (cf-up 5 6 (inc a₅) (inrConnected 6 (λ _ → tt) a₅
        (isConnected→isConnectedFun 6 (sphereConnected 5))))
      (Bottom.On.three e fourth-stem fifth-stem)

    abstract
      split : C.Split
      split = T.rec T.squash₁ (λ p → C.split north (cong (up 3) p
        ∙ cong (up 2) (suspFunConst north) ∙ cong suspFun (suspFunConst north) ∙ suspFunConst north))
        (Short.split covers e)

      vanish : (y : S₊ 8 → X₇) → class (g ∘ up 5 y) ≡ 1π' 14
      vanish y = T.rec (ST.squash₂ _ _) (λ { (r , eq) → T.rec (ST.squash₂ _ _) (λ h →
        mark-path 12 5 (suspFun (g ∘ up 5 y) , refl) (suspFun (g ∘ i ∘ r ∘ up 5 y) , refl)
          (suspFunComp g (up 5 y) ∙ cong (_∘ suspFun (up 5 y)) h
            ∙ sym (suspFunComp (g ∘ i ∘ r) (up 5 y)))
        ∙ F.vanish (g ∘ i) (r ∘ up 5 y))
        (K.compare fifth-stem g (g ∘ i ∘ r) (sym (cong (λ z → g ∘ i ∘ z) eq))) }) split

      kill : (x : π' 9 (S₊∙ 3)) → fst E x ≡ 1π' 14
      kill x = T.rec (ST.squash₂ _ _) (λ { (y , p) →
        cong (fst E) (sym p) ∙ read r₇ y ∙ vanish y }) (seven x)

abstract
  fifth-suspension-zero : (x : π' 9 (S₊∙ 3)) → fst E x ≡ 1π' 14
  fifth-suspension-zero x = T.rec (ST.squash₂ _ _) (λ e → On.kill e x) stages
