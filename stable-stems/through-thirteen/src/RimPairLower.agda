{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimPairLower where

open import Cubical.Foundations.Prelude hiding (lower)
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

-- Desuspend the Moore model once. The adjoint of the comparison
-- lifts through the Freudenthal unit by the dimension of the Moore
-- space, while connectivity descends by cancellation.
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Int.Base using (abs)
open import Cubical.HITs.Sn.Degree using (degree; degreeSusp)
open import Cubical.HITs.Susp using (Susp; Susp∙; toSusp; north; suspFun)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import SuspendedClasses using (step; normalize)
open import StemSeven.NineRunExcision using (quotient)
open import RimPairConnected using (module Pair; module At)
open import RimPairMoore using (V)
import RimPairMoore as Upper
import SyntheticGeometry.Cellular.HomotopyDimension as Dim

Model : V → Type₀
Model v = Σ[ d ∈ (S₊ 13 → S₊ 13) ] (abs (degree 13 d) ≡ 2) ×
  (Σ[ t ∈ (P.cofib d → typ (At.C v)) ] isConnectedFun 16 t)

private
  term : {A : Type₀} → A → Unit
  term _ = tt

  point : (n : ℕ) → Dim.Dimension ℓ-zero n Unit
  point 0 = Dim.unit
  point (suc n) = Dim.weaken (point n)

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

    domain : (d : S₊ 13 → S₊ 13) → isConnected 14 (P.cofib d)
    domain d = isConnectedCofib 12 {f = d} (isConnectedFunCancel' d (λ _ → tt) 13
      (isConnected→isConnectedFun 14 (sphereConnected 13))
      (isConnected→isConnectedFun 13 (isConnectedSubtr 13 1 (sphereConnected 13))))

    dimension : (d : S₊ 13 → S₊ 13) → Dim.Dimension ℓ-zero 14 (P.cofib d)
    dimension d = Dim.pushout 13 term d (Dim.sphere 13) (point 14) (Dim.weaken (Dim.sphere 13))

  module Descent {X Y : Pointed₀} (cX : isConnected 14 (typ X)) (cY : isConnected 14 (typ Y))
      (dim : Dim.Dimension ℓ-zero 14 (typ X))
      (f : Susp (typ X) → Susp (typ Y)) (cf : isConnectedFun 17 f) where
    Goal = T.∥ Σ[ t ∈ (typ X → typ Y) ] isConnectedFun 16 t ∥₁
    module Based (p : f north ≡ north) where
      h : Susp∙ (typ X) →∙ Susp∙ (typ Y)
      h = f , p
      a = fst (Ω→ h) ∘ toSusp X
      abstract
        unit : isConnectedFun 17 (toSusp Y)
        unit = isConnectedFunSubtr 17 9 _ (isConnectedσ 12 {A = Y} cY)

        adjoint : isConnectedFun 16 a
        adjoint = isConnectedComp _ _ 16 (isConnectedΩ→ 16 h cf)
          (isConnectedFunSubtr 16 10 _ (isConnectedσ 12 {A = X} cX))

        factor : Goal
        factor = T.map (λ z → fst ∘ z , isConnectedFunCancel' (fst ∘ z) (toSusp Y) 16 unit
          (subst (isConnectedFun 16) (sym (funExt (snd ∘ z))) adjoint))
          (dim (λ x → fiber (toSusp Y) (a x)) (λ x → isConnectedSubtr 15 2 (unit (a x))))

    abstract
      obtain : Goal
      obtain = Tr.rec T.squash₁ Based.factor
        (fst (isConnectedPath 1 (isConnectedSubtr 2 13 (isConnectedSusp 14 cY)) _ _))

abstract
  lower : (v : V) → isConnectedFun 13 (fst (Pair.f v)) → Upper.Model v → T.∥ Model v ∥₁
  lower v c (g , e , f , cf) = T.rec T.squash₁ (λ { (d , p) → choose d p }) (desuspend g)
    where
    choose : (d : S₊ 13 → S₊ 13) → suspFun d ≡ g → T.∥ Model v ∥₁
    choose d p = T.map (λ { (t , ct) → d , (cong abs (degreeSusp 13 d ∙ cong (degree 14) p) ∙ e) , t , ct })
      (Descent.obtain {P.cofib∙ d} {At.C v} (domain d) (isConnectedCofib 12 {f = fst (Pair.f v)} c)
        (dimension d) (f ∘ fst eq) (isConnectedComp _ _ 17 cf (isEquiv→isConnected _ (snd eq) 17)))
      where
      eq : Susp (P.cofib d) ≃ P.cofib g
      eq = compEquiv (invEquiv (quotient 1 d (idEquiv _)))
        (P.pushoutEquiv term (suspFun d) term g (idEquiv _) (idEquiv _) (idEquiv _) refl p)

  exists : T.∥ Σ[ v ∈ V ] (isConnectedFun 13 (fst (Pair.f v))) × Model v ∥₁
  exists = T.rec T.squash₁ (λ { (v , c , m) → T.map (λ z → v , c , z) (lower v c m) }) Upper.exists
