{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimDesuspension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_; idfun)
open import Cubical.Foundations.Equiv using (_≃_; idEquiv; invEquiv; compEquiv; invEq; secEq)
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; isoToIsEquiv)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.Pushout as P
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
import JamesPair

-- Desuspend the 14-connected suspended quotient axis and lift it
-- through the projection of the rim. Keep the whole connectivity
-- estimate, since surjectivity on the first group alone loses a cell.
open import Cubical.HITs.Susp using (Susp^'; Susp∙; toSusp; north; merid; suspFun)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import SuspendedClasses using (step; normalize)
open import StemSeven.NineRunExcision using (up; c-up; cf-up)
import RimSphere as R
import RimColumns
import QuaternionicAxes as Axis

module Pair = JamesPair.At R.M.rim R.M.rim-connected
F = R.M.Q.fib

d : S₊ 3 → typ R.W
d = fst Axis.b ∘ toSusp (S₊∙ 3)

Marked : (S₊∙ 10 →∙ R.Q) → Type₀
Marked g = suspFun (fst g) ≡ invEq R.quotient ∘ up 8 d

private
  module E = JamesPair.Quotient 8 7 3 refl (sphereConnected 7) R.M.rim
    (isConnectedFunSubtr 4 6 _ R.M.rim-connected)

  Y = Susp∙ (Susp^' 7 (typ R.W))
  pushed : S₊∙ 11 →∙ Y
  pushed = up 8 d , refl

  abstract
    connected : isConnectedFun 14 (fst pushed)
    connected = cf-up 8 6 d (isConnectedComp (fst Axis.b) _ 6
      (isConnectedFunSubtr 6 1 _ Axis.b-connected)
      (isConnectedσ 2 {A = S₊∙ 3} (sphereConnected 3)))

    lower-axis : (g : S₊∙ 10 →∙ R.Q) →
      isConnectedFun 14 (suspFun (fst g)) → isConnectedFun 13 (fst g)
    lower-axis g h = isConnectedFunCancel' (fst g) (toSusp R.Q) 13
      (isConnectedFunSubtr 14 6 _ (isConnectedσ 9 {A = R.Q} R.connected))
      (subst (isConnectedFun 13) natural
        (isConnectedComp (cong (suspFun (fst g))) (toSusp (S₊∙ 10)) 13
          (isConnectedCong 13 _ h)
          (isConnectedFunSubtr 13 7 _ (isConnectedσ 9 {A = S₊∙ 10} (sphereConnected 10)))))
      where
      natural : cong (suspFun (fst g)) ∘ toSusp (S₊∙ 10) ≡ toSusp R.Q ∘ fst g
      natural = funExt λ x → cong-∙ (suspFun (fst g)) (merid x) (sym (merid (ptSn 10)))
        ∙ cong (merid (fst g x) ∙_) (cong (λ y → sym (merid y)) (snd g))

    desuspend : (z : S₊∙ 11 →∙ Susp∙ (typ R.Q)) →
      T.∥ Σ[ g ∈ (S₊∙ 10 →∙ R.Q) ] suspFun (fst g) ≡ fst z ∥₁
    desuspend z = choose (invEq e ST.∣ z ∣₂) (secEq e _)
      where
      e : π' 10 R.Q ≃ π' 11 (Susp∙ (typ R.Q))
      e = fst (step R.Q 9 9 R.connected (8 , refl))
      choose : (a : π' 10 R.Q) → fst e a ≡ ST.∣ z ∣₂ →
        T.∥ Σ[ g ∈ (S₊∙ 10 →∙ R.Q) ] suspFun (fst g) ≡ fst z ∥₁
      choose = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ g p →
        T.map (λ q → g , cong fst q)
          (Iso.fun ST.PathIdTrunc₀Iso (cong ST.∣_∣₂ (normalize 9 g) ∙ p))

    generator : T.∥ Σ[ g ∈ (S₊∙ 10 →∙ R.Q) ] Marked g ∥₁
    generator = Tr.rec T.squash₁ (λ p → desuspend (invEq R.quotient ∘ fst pushed , p))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 10 (isConnectedSusp 11 R.connected))
        (invEq R.quotient north) north))

abstract
  marked : T.∥ Σ[ v ∈ (S₊∙ 10 →∙ F) ] Marked (Pair.j ∘∙ v) ∥₁
  marked = T.rec T.squash₁ (λ { (g , h) → T.rec T.squash₁ (λ { (u , e) → choose g h u e })
    (E.surjects RimColumns.mono ST.∣ g ∣₂) }) generator
    where
    choose : (g : S₊∙ 10 →∙ R.Q) → Marked g → (u : π' 10 F) →
      fst (π'∘∙Hom 9 Pair.j) u ≡ ST.∣ g ∣₂ →
      T.∥ Σ[ v ∈ (S₊∙ 10 →∙ F) ] Marked (Pair.j ∘∙ v) ∥₁
    choose g h = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ v e →
      T.map (λ p → v , cong (λ z → suspFun (fst z)) p ∙ h)
        (Iso.fun (ST.PathIdTrunc₀Iso {a = Pair.j ∘∙ v} {b = g}) e)

  accurate : (g : S₊∙ 10 →∙ R.Q) → Marked g → isConnectedFun 13 (fst g)
  accurate g p = lower-axis g (subst (isConnectedFun 14) (sym p)
    (isConnectedComp _ _ 14 (isEquiv→isConnected _ (snd (invEquiv R.quotient)) 14) connected))

  axis : T.∥ Σ[ v ∈ (S₊∙ 10 →∙ F) ] isConnectedFun 13 (fst (Pair.j ∘∙ v)) ∥₁
  axis = T.map (λ { (v , p) → v , accurate (Pair.j ∘∙ v) p }) marked
