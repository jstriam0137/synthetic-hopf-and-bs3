{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.RimRunReduce where

-- The retraction after five suspensions reduces a general map to
-- the six-skeleton, since the top sphere contributes via stem five.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp^'; north; suspFun; suspFunConst; suspFunComp)
import Cubical.HITs.Pushout as P
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·)
open import StemSeven.LowerStableStems using (Fifth)
open import StemSeven.EnhancedChain using (Enhanced)
open import StemSeven.NineRunExcision using (up; quotient)
open import StemSeven.PairCollapse using (inc; collapse; module Under)
open import StemSeven.EtaPre using (module With)
open import StemSeven.CircleExponents using (Exponent)
open import StemSeven.RimRunBottom using (Last)
import StemSeven.RimRunBottom as Bottom
import StemSeven.NineRunSplit as S

G = π'Gr 14 (S₊∙ 8)
view : (S₊ 14 → S₊ 7) → fst G
view h = ST.∣ suspFun h , refl ∣₂

private
  E = suspMapπ'Hom {A = S₊∙ 7} 13
  abstract
    compare : (f g : S₊ 14 → S₊ 7) → suspFun f ≡ suspFun g → view f ≡ view g
    compare f g p = Tr.rec (ST.squash₂ _ _) (λ q → cong ST.∣_∣₂ (ΣPathP (p , q)))
      (fst (isConnectedPathP 1 {A = λ i → p i (ptSn 15) ≡ ptSn 8}
        (isConnectedPath 2 (isConnectedSubtr 3 6 (sphereConnected 8)) _ _) refl refl))

    lift-to-view : (a : S₊∙ 14 →∙ S₊∙ 7) →
      pos 3 ℤ[ π'Gr 13 (S₊∙ 7) ]· ST.∣ a ∣₂ ≡ 1π' 14 →
      pos 3 ℤ[ G ]· view (fst a) ≡ 1π' 15
    lift-to-view a p = cong (pos 3 ℤ[ G ]·_) (cong ST.∣_∣₂ (With.to-normal a))
      ∙ sym (homPresℤ· E ST.∣ a ∣₂ (pos 3)) ∙ cong (fst E) p ∙ IsGroupHom.pres1 (snd E)

module For (e : Enhanced) where
  open Enhanced e
  module W = Bottom.On e
  module J = S.Cell a₆
  module K = S.For J.i (quotient 5 (inc a₆) (Under.sphere a₆))
  Low = Exponent 3 (π'Gr 8 (P.cofib∙ (collapse ∘ a₅)))
  Split = T.∥ up 2 a₆ ≡ (λ _ → north) ∥₁
  private
    abstract
      retraction : Split → J.Split
      retraction = T.rec T.squash₁ (λ p → J.split north
        (cong (up 3) p ∙ cong (up 2) (suspFunConst north)
          ∙ cong suspFun (suspFunConst north) ∙ suspFunConst north))

      bottom : Low → Fifth → Last → (f : W.B → S₊ 7) (z : S₊ 14 → W.B) →
        pos 3 ℤ[ G ]· view (f ∘ z) ≡ 1π' 15
      bottom low five last f z = Tr.rec (ST.squash₂ _ _) (λ p →
        let b = z (ptSn 14)
            g : (W.B , b) →∙ S₊∙ 7
            g = f , p
        in lift-to-view (g ∘∙ (z , refl)) (W.three low five last b g ST.∣ z , refl ∣₂))
        (fst (isConnectedPath 1 (isConnectedSubtr 2 6 (sphereConnected 7)) (f (z (ptSn 14))) (ptSn 7)))

  abstract
    kill : Split → Low → Fifth → Last → (g : J.B' → S₊ 7) (y : S₊ 14 → J.B') →
      pos 3 ℤ[ G ]· view (g ∘ y) ≡ 1π' 15
    kill s low five last g y = T.rec (ST.squash₂ _ _) (λ { (r , eq) →
      T.rec (ST.squash₂ _ _) (λ p →
        cong (pos 3 ℤ[ G ]·_) (compare (g ∘ y) (g ∘ J.i ∘ r ∘ y)
          (suspFunComp g y ∙ cong (_∘ suspFun y) p ∙ sym (suspFunComp (g ∘ J.i ∘ r) y)))
          ∙ bottom low five last (g ∘ J.i) (r ∘ y))
        (K.compare five g (g ∘ J.i ∘ r) (sym (cong (λ z → g ∘ J.i ∘ z) eq))) })
      (retraction s)

