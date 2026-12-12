{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfLiftDesuspension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereElim)
open import Cubical.HITs.S1 using (base; isGroupoidS¹)
open import Cubical.HITs.Susp using (north; south; merid; suspFun∙; suspFunComp)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap; S¹Hopf; hopfMap≡HopfMap')
open import Cubical.Homotopy.Group.Pi3S2 using (TotalHopf→∙S²; IsoTotalSpaceJoin')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; isConnectedSuspMap)
open import Cubical.Homotopy.Connected using (isConnectedSuc→isSurjection)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import CapFactorComparison using (module ForFibre)

private
  total : Pointed₀
  total = (Σ (S₊ 2) S¹Hopf , north , base)
  e : S₊∙ 3 ≃∙ total
  e = isoToEquiv (invIso IsoTotalSpaceJoin') , refl

  projection : HopfMap ≡ TotalHopf→∙S² ∘∙ ≃∙map e
  projection = hopfMap≡HopfMap' ∙ ΣPathP (refl , rUnit refl)

  circle-fibres : (z : S₊ 2) → isGroupoid (S¹Hopf z)
  circle-fibres = sphereElim 1 (λ _ → isProp→isSet (isPropIsOfHLevel 3)) isGroupoidS¹

-- A chosen pointed lift, before taking any truncation.  The circle fibre
-- is a groupoid, so the dependent sphere eliminator extends its base value.
lift-over-sphere : (n : ℕ) (f : S₊∙ (suc (suc (suc n))) →∙ S₊∙ 2) →
  Σ[ u ∈ (S₊∙ (suc (suc (suc n))) →∙ S₊∙ 3) ] (HopfMap ∘∙ u ≡ f)
lift-over-sphere n f = u , cong (_∘∙ u) projection ∙ ∘∙-assoc TotalHopf→∙S² (≃∙map e) u
  ∙ cong (TotalHopf→∙S² ∘∙_) (Iso.sec chartIso g) ∙ ΣPathP (refl , sym (rUnit (snd f)))
  where
  base-path = subst-filler S¹Hopf (sym (snd f)) base
  section : (v : S₊ (suc (suc (suc n)))) → S¹Hopf (fst f v)
  section = sphereElim (suc (suc n)) (λ v → isOfHLevelPlus' {n = n} 3 (circle-fibres (fst f v))) (base-path i1)
  g : S₊∙ (suc (suc (suc n))) →∙ total
  fst g v = fst f v , section v
  snd g = ΣPathP (snd f , (λ i → base-path (~ i)))
  chartIso = pre∘∙equiv {A = S₊∙ (suc (suc (suc n)))} e
  u = Iso.inv chartIso g

lift-four-through-Hopf : (f : S₊∙ 4 →∙ S₊∙ 2) →
  Σ[ u ∈ (S₊∙ 4 →∙ S₊∙ 3) ] (HopfMap ∘∙ u ≡ f)
lift-four-through-Hopf = lift-over-sphere 1

lift-through-Hopf : (f : S₊∙ 5 →∙ S₊∙ 2) →
  Σ[ u ∈ (S₊∙ 5 →∙ S₊∙ 3) ] (HopfMap ∘∙ u ≡ f)
lift-through-Hopf = lift-over-sphere 2

private
  usual : {A : Pointed₀} (n : ℕ) (f : S₊∙ (suc n) →∙ A) →
    suspFun∙ (fst f) ≡ suspMap n f
  usual n f k .fst north = north
  usual {A} n f k .fst south = merid (pt A) (~ k)
  usual {A} n f k .fst (merid a i) = compPath-filler (merid (fst f a)) (sym (merid (pt A))) k i
  usual n f k .snd = refl

suspend-composite-at : {A : Pointed₀} (m n : ℕ)
  (a : S₊∙ (suc m) →∙ A) (b : S₊∙ (suc n) →∙ S₊∙ (suc m)) →
  suspMap n (a ∘∙ b) ≡ suspMap m a ∘∙ suspMap n b
suspend-composite-at m n a b = sym (usual n (a ∘∙ b))
  ∙ ΣPathP (suspFunComp (fst a) (fst b) , rUnit refl)
  ∙ cong₂ _∘∙_ (usual m a) (usual n b)

suspend-composite = suspend-composite-at {A = S₊∙ 2} 2 4

module Rim {F : Pointed₀} (chart : F ≃∙ S₊∙ 3) (r : S₊∙ 6 →∙ F) where
  private
    c = ≃∙map chart
    ci = ≃∙map (invEquiv∙ chart)
    chartIso = pre∘∙equiv {A = S₊∙ 6} chart
  spherical-rim : S₊∙ 6 →∙ S₊∙ 3
  spherical-rim = c ∘∙ r

  Desuspends = PT.∥ Σ[ d ∈ (S₊∙ 5 →∙ S₊∙ 2) ] (spherical-rim ≡ suspMap 4 d) ∥₁

  eta-leg : S₊∙ 4 →∙ F
  eta-leg = ci ∘∙ suspMap 2 HopfMap

  FixedFactors = PT.∥ Σ[ b ∈ (S₊∙ 6 →∙ S₊∙ 4) ] (r ≡ eta-leg ∘∙ b) ∥₁

  private
    expand : (d : S₊∙ 5 →∙ S₊∙ 2) → spherical-rim ≡ suspMap 4 d →
      Σ[ b ∈ (S₊∙ 6 →∙ S₊∙ 4) ] (r ≡ eta-leg ∘∙ b)
    expand d p = b , sym (Iso.ret chartIso r)
      ∙ cong (ci ∘∙_) (p ∙ cong (suspMap 4) (sym q) ∙ suspend-composite HopfMap u)
      ∙ sym (∘∙-assoc ci (suspMap 2 HopfMap) b)
      where
      u = fst (lift-through-Hopf d)
      q = snd (lift-through-Hopf d)
      b = suspMap 4 u

  desuspension→fixed : Desuspends → FixedFactors
  desuspension→fixed = PT.map (λ { (d , p) → expand d p })

  ThroughFour = ForFibre.ThroughFour F ST.∣ r ∣₂
  fixed→factors : FixedFactors → ThroughFour
  fixed→factors = PT.map (λ { (b , q) → b , eta-leg , cong ST.∣_∣₂ q })

  private
    contract : (b : S₊∙ 6 →∙ S₊∙ 4) (a : S₊∙ 4 →∙ F) →
      (r ≡ a ∘∙ b) → Desuspends
    contract b a p = PT.rec2 PT.squash₁ (λ { (u , q) (v , t) →
      PT.∣ (u ∘∙ v) , (cong (c ∘∙_) p ∙ sym (∘∙-assoc c a b)
        ∙ cong₂ _∘∙_ (sym q) (sym t) ∙ sym (suspend-composite u v)) ∣₁ })
      (isConnectedSuc→isSurjection {n = 0} (isConnectedSuspMap 2 1) (c ∘∙ a))
      (isConnectedSuc→isSurjection {n = 0} (isConnectedSuspMap 4 2) b)

  factors→desuspension : ThroughFour → Desuspends
  factors→desuspension = PT.rec PT.squash₁ (λ { (b , a , p) →
    PT.rec PT.squash₁ (contract b a) (Iso.fun ST.PathIdTrunc₀Iso p) })
