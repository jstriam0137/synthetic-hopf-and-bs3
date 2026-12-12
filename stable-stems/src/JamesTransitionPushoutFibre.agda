{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module JamesTransitionPushoutFibre where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv.HalfAdjoint using (congIso)
open import Cubical.Data.Nat.Base using (ℕ; suc; _+_; _·_)
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (north)
import Cubical.HITs.Join as J
import Cubical.HITs.Pushout as P
open import Cubical.HITs.Pushout.PushoutProduct using (isConnected×̂)
import Cubical.HITs.James.Inductive.Base as I
import Cubical.HITs.James.Inductive.PushoutFormula as Formula
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import ThirdJamesBoundary using (module Stage)

module Transition (n : ℕ) (x : S₊ 2) (y : Stage.𝕁 (suc n)) where
  private
    a = S₊∙ 2
    Iₙ = I.incl {X∙ = a} {n = n}
    pre : Stage.𝕁 n → S₊ 2 × Stage.𝕁 n
    pre z = north , z
    l = Stage.f {n = n}
    r = Stage.g {n = n}
    pol : S₊ 2 × Stage.𝕁 (suc n)
    pol = x , y
    F : Stage.𝕁Push n → Type₀
    F t = l t ≡ pol
    K = fiber Iₙ y
    L = north ≡ x

    seam : Iso (Σ (Stage.𝕁 n) (λ z → F (P.inl (pre z)))) (K × L)
    Iso.fun seam (u , p) = (u , cong snd p) , cong fst p
    Iso.inv seam ((u , q) , p) = u , λ j → p j , q j
    Iso.sec seam _ = refl
    Iso.ret seam _ = refl

    side₁ : Iso (Σ (S₊ 2 × Stage.𝕁 n) (F ∘ P.inl)) K
    Iso.fun side₁ ((t , u) , p) = u , cong snd p
    Iso.inv side₁ (u , q) = (x , u) , λ j → x , q j
    Iso.sec side₁ _ = refl
    Iso.ret side₁ ((t , u) , p) i = (fst (p (~ i)) , u) , λ j → fst (p (~ i ∨ j)) , snd (p j)

    side₂ : Iso (Σ (Stage.𝕁 (suc n)) (F ∘ P.inr)) L
    Iso.fun side₂ (t , p) = cong fst p
    Iso.inv side₂ p = y , λ i → p i , y
    Iso.sec side₂ _ = refl
    Iso.ret side₂ (u , p) i = snd (p (~ i)) , λ j → fst (p j) , snd (p (~ i ∨ j))

    diagram = P.pushoutEquiv (P.PushoutΣL pre Iₙ F) (P.PushoutΣR pre Iₙ F)
      fst snd (isoToEquiv seam) (isoToEquiv side₁) (isoToEquiv side₂)
      refl (funExt λ { (u , p) → cong (cong fst) (transportRefl p) })

  face-equivalence : fiber l pol ≃ J.join (fiber Iₙ y) (north ≡ x)
  face-equivalence = compEquiv (P.ΣPushout≃PushoutΣ pre Iₙ F)
    (compEquiv diagram (J.joinPushout≃join K L))

  private
    k = (suc n) · 2
    compose-left : Formula.leftMap' a ∘ fst (Formula.𝕁amesPush≃ a n) ≡ l
    compose-left = funExt λ { (P.inl z) → refl ; (P.inr z) → refl ; (P.push z i) → refl }

    left-connected : isConnectedFun (2 + k) l
    left-connected = subst (isConnectedFun _) compose-left (isConnectedComp _ _ _
      (isConnected×̂ (isConnectedPoint 2 (sphereConnected 2) north) (Stage.isConnectedIncl 2 (sphereConnected 2) n))
      (isEquiv→isConnected _ (snd (Formula.𝕁amesPush≃ a n)) _))

    pre-connected : isConnectedFun 2 pre
    pre-connected (a , b) = isConnectedRetractFromIso 2 (iso
      (λ { (u , q) → cong fst q }) (λ p → b , λ j → p j , b)
      (λ p → refl) (λ { (u , q) i → snd (q (~ i)) , λ j → fst (q j) , snd (q (~ i ∨ j)) }))
      (isConnectedPath 2 (sphereConnected 2) north a)

    right-connected : isConnectedFun 3 r
    right-connected = isConnectedFunCancel P.inr r 2
      (inrConnected 2 pre Iₙ pre-connected) isConnectedId

    module BM = BlakersMassey□ l r (suc k) 2 left-connected right-connected
    dim = (suc k) + 2

    group-dom : Iso (Σ[ v ∈ Stage.𝕁 (suc n) ] BM.fib× (pol , v)) (fiber l pol)
    Iso.fun group-dom (v , z , p , q) = z , p
    Iso.inv group-dom (z , p) = r z , z , p , refl
    Iso.sec group-dom _ = refl
    Iso.ret group-dom (v , z , p , q) i = q i , z , p , λ j → q (i ∧ j)

    group-cod : Iso (Σ[ v ∈ Stage.𝕁 (suc n) ] BM.PushoutGenPath× (pol , v))
      (fiber (I.incl {X∙ = a} {n = suc n}) (x I.∷ y))
    group-cod = Σ-cong-iso-snd λ v → compIso
      (congIso (invIso (P.IsoPushoutPushoutGen l r)))
      (compIso (iso sym sym (λ _ → refl) (λ _ → refl))
        (congIso (equivToIso (Formula.≃𝕁ames2+n a n))))

    escape′ : (v : Stage.𝕁 (suc n)) → BM.fib× (pol , v) → BM.PushoutGenPath× (pol , v)
    escape′ v = P.push
    escape = TotalFun escape′
    escape-connected : isConnectedFun dim escape
    escape-connected = FunConnected→TotalFunConnected escape′ dim (BM.BM-f-g.Excision pol)

  fill-transition : fiber l pol → fiber (I.incl {X∙ = a} {n = suc n}) (x I.∷ y)
  fill-transition = Iso.fun group-cod ∘ escape ∘ Iso.inv group-dom

  fill-connected : isConnectedFun ((suc ((suc n) · 2)) + 2) fill-transition
  fill-connected = isConnectedComp _ _ _
    (isEquiv→isConnected _ (isoToIsEquiv group-cod) _)
    (isConnectedComp _ _ _ escape-connected (isEquiv→isConnected _ (isoToIsEquiv (invIso group-dom)) _))
