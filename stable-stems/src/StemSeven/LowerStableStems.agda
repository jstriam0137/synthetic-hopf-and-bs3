{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.LowerStableStems where

-- The lower-stage comparison now only uses sphere data. Its
-- projection to S⁸ is in the fifth stem. Once that projection
-- vanishes, the bottom term factors through the sixth stem.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; fiber; invEq; retEq)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
open import Cubical.HITs.Susp using (Susp; suspFun; congSuspEquiv; suspFunComp)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.Group.Base
open import StemSeven.PairCollapse using (inc; module Under)
import HopfInvariantOne.Geometry.SuspensionCofiber as SC
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

Fourth = isContr (π' 11 (S₊∙ 7))
Fifth = isContr (π' 13 (S₊∙ 8))
Sixth = (x : π' 14 (S₊∙ 8)) → T.∥ Σ[ a ∈ (S₊∙ 11 →∙ S₊∙ 8) ]
  Σ[ b ∈ (S₊∙ 14 →∙ S₊∙ 11) ] ST.∣ a ∘∙ b ∣₂ ≡ x ∥₁

private
  abstract
    null₄ : Fourth → (y : S₊ 11 → S₊ 7) → T.∥ y ≡ (λ _ → ptSn 7) ∥₁
    null₄ c y = Tr.rec T.squash₁ (λ p → T.map (cong fst)
      (Iso.fun (ST.PathIdTrunc₀Iso {a = y , p} {b = const∙ (S₊∙ 11) (S₊∙ 7)})
        (isContr→isProp c _ _)))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 6 (sphereConnected 7)) (y (ptSn 11)) (ptSn 7)))

    null₅ : Fifth → (y : S₊ 13 → S₊ 8) → T.∥ y ≡ (λ _ → ptSn 8) ∥₁
    null₅ c y = Tr.rec T.squash₁ (λ p → T.map (cong fst)
      (Iso.fun (ST.PathIdTrunc₀Iso {a = y , p} {b = const∙ (S₊∙ 13) (S₊∙ 8)})
        (isContr→isProp c _ _)))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 7 (sphereConnected 8)) (y (ptSn 13)) (ptSn 8)))

    null₆ : Fourth → Sixth → (f : S₊ 8 → S₊ 7) (y : S₊ 14 → S₊ 8) →
      T.∥ f ∘ y ≡ (λ _ → ptSn 7) ∥₁
    null₆ c s f y = Tr.rec T.squash₁ (λ p →
      T.rec T.squash₁ (λ { (a , b , e) → T.map2
        (λ q r → cong (λ v → f ∘ fst v) (sym q) ∙ cong (_∘ fst b) r)
        (Iso.fun (ST.PathIdTrunc₀Iso {a = a ∘∙ b} {b = y , p}) e)
        (null₄ c (f ∘ fst a)) }) (s ST.∣ y , p ∣₂))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 7 (sphereConnected 8)) (y (ptSn 14)) (ptSn 8)))

  module Base {A : Type₀} (i : S₊ 7 → A) (ci : isConnectedFun 8 i)
    (ep : P.cofib∙ i ≃∙ S₊∙ 8) where
    e = fst ep
    module BM = BlakersMassey□ (λ (_ : S₊ 7) → tt) i 7 7
      (isConnected→isConnectedFun 8 (sphereConnected 7)) ci

    abstract
      cover : Fifth → (y : S₊ 13 → A) →
        T.∥ Σ[ z ∈ (S₊ 13 → S₊ 7) ] y ≡ i ∘ z ∥₁
      cover c y = T.rec T.squash₁ (λ r →
        let base : fst e (P.inl tt) ≡ ptSn 8
            base = snd ep
            p = funExt⁻ r
            q : (x : S₊ 13) → P.inl tt ≡ inc i (y x)
            q x = sym (retEq e _) ∙ cong (invEq e) (base ∙ sym (p x)) ∙ retEq e _
        in T.map (λ h → (λ x → fst (h x)) , funExt λ x → sym (cong (snd ∘ fst) (snd (h x))))
          (Dim.sphere 13 (λ x → fiber BM.toPullback ((tt , y x) , q x))
            (λ x → BM.isConnected-toPullback ((tt , y x) , q x))))
        (null₅ c (fst e ∘ inc i ∘ y))

    abstract
      kill : Fourth → Fifth → Sixth → (r : A → S₊ 6) → (y : S₊ 13 → A) →
        T.∥ suspFun (r ∘ y) ≡ (λ _ → ptSn 7) ∥₁
      kill four five six r y = T.rec T.squash₁ (λ { (z , p) → T.map
        (λ q → cong (λ w → suspFun (r ∘ w)) p ∙ suspFunComp (r ∘ i) z ∙ q)
        (null₆ four six (suspFun (r ∘ i)) (suspFun z)) }) (cover five y)

module Pair (a : S₊ 3 → S₊ 3) where
  i₃ = inc a
  i₄ = suspFun i₃
  i₅ = suspFun i₄
  i₆ = suspFun i₅
  i₇ = suspFun i₆
  private
    c₃ : isConnectedFun 4 i₃
    c₃ = inrConnected 4 (λ _ → tt) a (isConnected→isConnectedFun 4 (sphereConnected 3))
    c₇ : isConnectedFun 8 i₇
    c₇ = isConnectedSuspFun i₆ 7 (isConnectedSuspFun i₅ 6
      (isConnectedSuspFun i₄ 5 (isConnectedSuspFun i₃ 4 c₃)))
    up : {A B C : Type₀} (i : A → B) → P.cofib i ≃ C → P.cofib (suspFun i) ≃ Susp C
    up i e = compEquiv (fst (SC.Construction.equivalence i)) (congSuspEquiv e)
    e : P.cofib∙ i₇ ≃∙ S₊∙ 8
    e = up i₆ (up i₅ (up i₄ (up i₃ (Under.sphere a)))) , cong (suspFun (fst (up i₅ (up i₄ (up i₃ (Under.sphere a)))))) (snd (SC.Construction.equivalence i₆))

  module Result = Base i₇ c₇ e
  open Result public using (kill)
