{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module DiagonalDegree where

-- The fibre inclusion is an isomorphism on π₃ because BT is a 2-type.
-- Thus the absolute degree in the loop sphere is the Brunerie number.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Int.Base using (abs; negsuc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (absℤEquiv)
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn; sphereConnected)
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnectedPath; isConnectedPathP)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ)
open import Cubical.Homotopy.Group.Pi4S3.BrunerieNumber using (fold∘W≡Whitehead)
open import Cubical.Homotopy.Group.Pi4S3.DirectProof using (π₃'S²≅ℤ; η↦-2)
open import SyntheticGeometry.TruncatedMaps using (inclusion-truncated)
open import DiagonalTorus

private
  abstract
    coordinate : GroupEquiv (π'Gr 2 (S₊∙ 2)) ℤGroup
    coordinate = π₃'S²≅ℤ

    count : coordinate .fst .fst ST.∣ whitehead ∣₂ ≡ negsuc 1
    count = cong (π₃'S²≅ℤ .fst .fst) (sym fold∘W≡Whitehead) ∙ η↦-2

    forget : {f g : S₊∙ 3 →∙ S₊∙ 2} → ((x : S₊ 3) → fst f x ≡ fst g x)
      → ST.∣ f ∣₂ ≡ ST.∣ g ∣₂
    forget {f} {g} h = Tr.rec (ST.squash₂ _ _) (λ p → cong ST.∣_∣₂ (ΣPathP (funExt h , p)))
      (fst (isConnectedPathP 1 (isConnectedPath 2 (sphereConnected 2) _ _) (snd f) (snd g)))

abstract
  degree : GroupEquiv (π'Gr 2 (S₊∙ 3)) ℤGroup
  degree = GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ 2)

  degree-law : degree ≡ GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ 2)
  degree-law = refl

module AtDegree {ℓ : Level} {B : Type ℓ} (t : T → B)
  (s : S₊∙ 2 ≃∙ (fiber t (t o) , (o , refl)))
  (l : Ω (B , t o) ≃∙ S₊∙ 3) where
  open At t s public

  private
    F : Pointed ℓ
    F = fiber t (t o) , (o , refl)
    G = Ω (B , t o)
    j : G →∙ F
    j = include , refl
    module L = π'LES j

    small : isGroupoid (typ L.fib)
    small = inclusion-truncated (λ x → t x ≡ t o) o 3 (hLevelEM ℤAbGroup 2) (pt F)

    abstract
      van₂ : isContr (π' 2 L.fib)
      van₂ = isOfHLevelRetractFromIso 0 (fst (π'Gr≅πGr 1 L.fib))
        (ST.∣ refl ∣₂ , ST.elim (λ _ → ST.isSetPathImplicit) λ p →
          cong ST.∣_∣₂ (small _ _ _ _ refl p))

      van₃ : isContr (π' 3 L.fib)
      van₃ = isOfHLevelRetractFromIso 0 (fst (π'Gr≅πGr 2 L.fib))
        (ST.∣ refl ∣₂ , ST.elim (λ _ → ST.isSetPathImplicit) λ p →
          cong ST.∣_∣₂ (isProp→isSet (small _ _ _ _) _ _ refl p))

      exact : isEquiv (L.A→B 2 .fst)
      exact = BijectionIsoToGroupEquiv bij .fst .snd
        where
        bij : BijectionIso (π'Gr 2 G) (π'Gr 2 F)
        BijectionIso.fun bij = L.A→B 2
        BijectionIso.inj bij x h = PT.rec (ST.squash₂ _ _) (λ u →
          sym (snd u) ∙ cong (fst (L.fib→A 2)) (isContr→isProp van₃ (fst u) _)
            ∙ IsGroupHom.pres1 (snd (L.fib→A 2))) (L.Ker-A→B⊂Im-fib→A 2 x h)
        BijectionIso.surj bij y = L.Ker-B→fib⊂Im-A→B 1 y (isContr→isProp van₂ _ _)

    comparison : GroupEquiv (π'Gr 2 G) (π'Gr 2 (S₊∙ 2))
    comparison = compGroupEquiv ((fst (L.A→B 2) , exact) , snd (L.A→B 2))
      (GroupIso→GroupEquiv (π'GrIso 2 (invEquiv∙ s)))

    read-loop : GroupEquiv (π'Gr 2 G) ℤGroup
    read-loop = compGroupEquiv (GroupIso→GroupEquiv (π'GrIso 2 l)) degree

    read-fibre = compGroupEquiv comparison coordinate

    same : (u : π' 3 G) → abs (read-loop .fst .fst u) ≡ abs (read-fibre .fst .fst u)
    same u = absℤEquiv (compGroupEquiv (invGroupEquiv read-loop) read-fibre)
      (read-loop .fst .fst u) ∙ cong (λ z → abs (read-fibre .fst .fst z)) (retEq (fst read-loop) u)

  marked : (test (ptSn 3) ≡ refl) → S₊∙ 3 →∙ S₊∙ 3
  marked p = ≃∙map l ∘∙ (test , p)

  two : (p : test (ptSn 3) ≡ refl) → abs (degree .fst .fst ST.∣ marked p ∣₂) ≡ 2
  two p = same ST.∣ test , p ∣₂
    ∙ cong (λ v → abs (coordinate .fst .fst v))
      (forget {f = ≃∙map (invEquiv∙ s) ∘∙ (j ∘∙ (test , p))} {g = whitehead}
        (λ x → cong (invEq (fst s)) (on-origin x) ∙ retEq (fst s) (whitehead .fst x)))
    ∙ cong abs count
