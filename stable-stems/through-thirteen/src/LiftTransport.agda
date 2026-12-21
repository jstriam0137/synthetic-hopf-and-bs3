{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module LiftTransport where

-- Transport iε = 2Vν through the eight suspensions from S¹⁰ to S¹⁸.
-- The two-cell square tests and a representative of the comparison
-- are available together, without choosing a global coextension.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.SetTruncation as ST using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HopfInvariantOne.Geometry.CofiberCounit using (module PointedArrow; connecting∙)
open import HopfInvariantOne.Geometry.SuspendedSqWitness using (Witness)
open import HopfInvariantOne.Geometry.DegreeTwoSquareDetection using (doubling)
open import SuspendedClasses using (up∙; compose; pointed)
open import SuspensionComposition using (raise; module Along)
open import JoinInterchange using (normalize-many)
import ConeSuspension
import DoubleTransport

module At (η : S₊∙ 11 →∙ S₊∙ 10) (ν : S₊∙ 15 →∙ S₊∙ 12) (g : S₊∙ 18 →∙ S₊∙ 15) where
  module C = ConeSuspension.At η
  η₁₈ = C.map 8
  ν₂₀ = raise 14 11 8 ν
  h = raise 17 14 8 g
  Cη₁₈ = PointedArrow.Cofiber η₁₈
  i = PointedArrow.quotient η₁₈
  q : Cη₁₈ →∙ S₊∙ 20
  q = connecting∙ (fst η₁₈)
  Cη = PointedArrow.Cofiber η
  q₀ = connecting∙ (fst η)
  z : C.source 8 →∙ Cη₁₈
  z = ≃∙map (C.equiv 8)
  j = PointedArrow.quotient η

  abstract
    agrees : Along.ordinary 10 9 8 η ≡ η₁₈
    agrees = normalize-many 10 9 8 η

    connected : isConnected 19 (typ Cη₁₈)
    connected = isConnectedCofib 17 (isConnectedFunCancel' (fst η₁₈) (λ _ → tt) 18
      (isConnected→isConnectedFun 19 (sphereConnected 18))
      (isConnected→isConnectedFun 18 (isConnectedSubtr 18 2 (sphereConnected 19))))

    bottom : (e : S₊∙ 18 →∙ S₊∙ 10) →
      ∣ i ∘∙ raise 17 9 8 e ∣₂ ≡ ∣ z ∘∙ up∙ 8 (j ∘∙ e) ∣₂
    bottom e = cong ∣_∣₂ (cong (i ∘∙_) (sym (normalize-many 17 9 8 e)))
      ∙ pointed (isConnectedSubtr 3 16 connected) (i ∘∙ up∙ 8 e) (z ∘∙ up∙ 8 (j ∘∙ e))
        (funExt λ x → sym (C.bottom 8 (fst (up∙ 8 e) x))
          ∙ cong (λ g → fst z (fst g x)) (sym (compose 8 j e)))

  module With (e : S₊∙ 18 →∙ S₊∙ 10) (v : S₊∙ 15 →∙ Cη) (p : q₀ ∘∙ v ≡ ν)
    (base : ∣ j ∘∙ e ∣₂ ≡ pos 2 ℤ[ π'Gr 17 Cη ]· ∣ v ∘∙ g ∣₂) where
    u : S₊∙ 23 →∙ Cη₁₈
    u = z ∘∙ up∙ 8 v

    abstract
      projects : ∣ q ∘∙ u ∣₂ ≡ ∣ ν₂₀ ∣₂
      projects = pointed (isConnectedSubtr 3 18 (sphereConnected 20)) (q ∘∙ u) (up∙ 8 ν)
        (funExt (λ x → C.top 8 (fst (up∙ 8 v) x))
          ∙ cong fst (sym (compose 8 q₀ v) ∙ cong (up∙ 8) p))
        ∙ cong ∣_∣₂ (normalize-many 14 11 8 ν)

      factor : ∣ z ∘∙ up∙ 8 (v ∘∙ g) ∣₂ ≡ ∣ u ∘∙ h ∣₂
      factor = cong ∣_∣₂ (cong (z ∘∙_) (compose 8 v g)
        ∙ sym (∘∙-assoc z (up∙ 8 v) (up∙ 8 g)))
        ∙ cong ∣_∣₂ (cong (u ∘∙_) (normalize-many 17 14 8 g))

      doubled : ∣ i ∘∙ raise 17 9 8 e ∣₂ ≡ ∣ (u ∘∙ h) ∘∙ doubling 25 ∣₂
      doubled = bottom e ∙ DoubleTransport.At.post 17 (j ∘∙ e) (v ∘∙ g) base 8 z
        ∙ cong (ST.map (_∘∙ doubling 25)) factor

      comparison : PT.∥ Σ[ v ∈ (S₊∙ 23 →∙ Cη₁₈) ] (q ∘∙ v ≡ ν₂₀) ×
        (i ∘∙ raise 17 9 8 e ≡ (v ∘∙ h) ∘∙ doubling 25) ∥₁
      comparison = PT.map2 (λ a b → u , a , b)
        (Iso.fun (ST.PathIdTrunc₀Iso {a = q ∘∙ u} {b = ν₂₀}) projects)
        (Iso.fun (ST.PathIdTrunc₀Iso {a = i ∘∙ raise 17 9 8 e}
          {b = (u ∘∙ h) ∘∙ doubling 25}) doubled)
