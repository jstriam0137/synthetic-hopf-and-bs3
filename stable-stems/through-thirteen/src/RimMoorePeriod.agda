{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimMoorePeriod where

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
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom; 1π')


-- Desuspending the attaching map allows us to apply the general
-- Moore incidence calculation. The fourth stem contributes zero.
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Int.Base using (abs; pos; ℤ)
open import Cubical.HITs.Sn.Degree using (degree)
open import Cubical.HITs.Susp using (suspFun)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun; πₙ'Sⁿ≅ℤ-idfun∙)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemSeven.CircleExponents using (Exponent)
open import CellObstruction using (Degree; module Arithmetic)
open import SuspendedClasses using (step; normalize)
import JoinDegree
import SphereWeight
import MooreIncidence
open IsGroupHom

private
  A = S₊∙ 14
  abstract
    desuspend : (g : S₊ 14 → S₊ 14) → T.∥ Σ[ d ∈ (S₊ 13 → S₊ 13) ] suspFun d ≡ g ∥₁
    desuspend g = Tr.rec T.squash₁ (λ p → choose p (invEq e ST.∣ g , p ∣₂) (secEq e _))
      (fst (isConnectedPath 1 (isConnectedSubtr 2 13 (sphereConnected 14)) _ _))
      where
      e : π' 13 (S₊∙ 13) ≃ π' 14 (S₊∙ 14)
      e = fst (step (S₊∙ 13) 12 12 (sphereConnected 13) (11 , refl))
      choose : (p : g (ptSn 14) ≡ ptSn 14) → (a : π' 13 (S₊∙ 13)) → fst e a ≡ ST.∣ g , p ∣₂ →
        T.∥ Σ[ d ∈ (S₊ 13 → S₊ 13) ] suspFun d ≡ g ∥₁
      choose p = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → T.squash₁)) λ d r →
        T.map (λ q → fst d , cong fst q)
          (Iso.fun ST.PathIdTrunc₀Iso (cong ST.∣_∣₂ (normalize 12 d) ∙ r))


    sign : (n : ℕ) (v : S₊∙ (suc n) →∙ S₊∙ (suc n)) →
      abs (degree (suc n) (fst v)) ≡ 2 → Degree n v 2
    sign n v d = let k , e = πₙ'Sⁿ-gen-by-idfun n ST.∣ v ∣₂ in
      k , (cong abs (sym (JoinDegree.pointed n v ∙ SphereWeight.At.coordinate n
        (SphereWeight.At.coord n) (πₙ'Sⁿ≅ℤ-idfun∙ n) ST.∣ v ∣₂ k e)) ∙ d) , e

  module At (off : isContr (π' 18 A)) (u : S₊ 13 → S₊ 13)
      (d : abs (degree 14 (suspFun u)) ≡ 2) where
    module L = MooreIncidence.Pair.At 12 u 16 (9 , refl)
    open L using (G; H; b; r)
    module V = GroupStr (snd G)
    v : A →∙ A
    v = suspFun u , refl
    mark : Degree 13 v 2
    mark = sign 13 v d

    abstract
      low : (x : π' 18 A) → pos 1 ℤ[ G ]· fst b x ≡ V.1g
      low x = V.·IdR _ ∙ cong (fst b) (isContr→isProp off x (1π' 18)) ∙ pres1 (snd b)

      high : (x : fst H) → isInKer r x → pos 2 ℤ[ H ]· x ≡ 1π' 17
      high x z = cong (λ n → pos n ℤ[ H ]· x) (sym (fst (snd mark)))
        ∙ Arithmetic.positive H x (fst mark) (sym (MooreIncidence.Action.scale 12 15 (9 , refl) v mark x) ∙ z)

      bound : Exponent 2 G
      bound = L.bound 1 2 low high

abstract
  moore : isContr (π' 18 A) → (g : S₊ 14 → S₊ 14) → abs (degree 14 g) ≡ 2 → Exponent 2 (π'Gr 17 (P.cofib∙ g))
  moore off g d x = T.rec (ST.squash₂ _ _) (λ { (u , e) →
    subst (λ h → Exponent 2 (π'Gr 17 (P.cofib∙ h))) e (At.bound off u (cong (abs ∘ degree 14) e ∙ d)) x }) (desuspend g)
