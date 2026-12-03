{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Continuation.ReaderSphereAugmentation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv; isEquiv)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma using (Σ-syntax)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.Loopspace using (Ω→; Ω^_; Ω^→; Ω^→∘∙; isEquivΩ→)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (gen-HⁿSⁿ-raw)
import Cubical.HITs.SetTruncation as ST
import HopfInvariantOne.Geometry.IteratedCofiberCounit as L
import HopfInvariantOne.Geometry.IteratedCounitCohomologyNaturality as N
import HopfInvariantOne.Geometry.IteratedCounitEMNormalization as Coeff
import HopfInvariantOne.Geometry.LoopedCofiberComparisonMap as Map
import HopfInvariantOne.Geometry.LoopedCofiberAugmentation as Aug
import HopfInvariantOne.Geometry.LoopedSphereFundamental as Sphere
import HopfInvariantOne.Geometry.EMModTwoRigidity as Rigidity

private
  K = EM∙ ℤ/2
  Arrow = Σ[ A ∈ Pointed₀ ] Σ[ B ∈ Pointed₀ ] A →∙ B
  dom cod : Arrow → Pointed₀
  dom (A , B , f) = A
  cod (A , B , f) = B
  back : (D : Arrow → Pointed₀) {a b : Arrow} (p : a ≡ b) → D b →∙ D a
  back D {a} p = subst (λ Z → Z →∙ D a) (cong D p) (idfun∙ _)
  back-is-equiv : (D : Arrow → Pointed₀) {a b : Arrow} (p : a ≡ b) → isEquiv (back D p .fst)
  back-is-equiv D {a} = J (λ b p → isEquiv (back D p .fst))
    (subst (λ f → isEquiv (f .fst)) (sym (transportRefl (idfun∙ (D a)))) (idEquiv _ .snd))
  along : {a b : Arrow} (p : a ≡ b) →
    a .snd .snd ∘∙ back dom p ≡ back cod p ∘∙ b .snd .snd
  along {a} = J (λ b p → a .snd .snd ∘∙ back dom p ≡ back cod p ∘∙ b .snd .snd)
    (cong (a .snd .snd ∘∙_) (transportRefl (idfun∙ _)) ∙ ∘∙-idˡ (a .snd .snd)
      ∙ sym (∘∙-idʳ (a .snd .snd)) ∙ cong (_∘∙ a .snd .snd) (sym (transportRefl (idfun∙ _))))
  natural : {A B : Pointed₀} (r : ℕ) (f : A →∙ B) →
    L.loopArrow r f ∘∙ Map.object-back r A ≡ Map.object-back r B ∘∙ Ω^→ r f
  natural {A} {B} r f = cong (L.loopArrow r f ∘∙_) (sym (Map.Target.domain-agrees f r))
    ∙ along (Map.Alignment.compare r (A , B , f)) ∙ cong (_∘∙ Ω^→ r f) (Map.Target.codomain-agrees f r)
  back-equiv : (r : ℕ) (X : Pointed₀) → (Ω^ r) X ≃∙ L.loopObject r X
  back-equiv r X = (Map.object-back r X .fst , subst (λ f → isEquiv (f .fst)) (Map.Target.domain-agrees (idfun∙ X) r)
    (back-is-equiv dom (Map.Alignment.compare r (X , X , idfun∙ X)))) , Map.object-back r X .snd
  coeff : (r d : ℕ) → (Ω^ r) (K (r + d)) ≃∙ K d
  coeff r d = compEquiv∙ (back-equiv r (K (r + d)))
    ((Coeff.coefficient r d .fst , Coeff.coefficient-is-equiv r d) , Coeff.coefficient r d .snd)
  change : {d k : ℕ} (p : d ≡ k) → K d ≃∙ K k
  change {d} = J (λ k _ → K d ≃∙ K k) (idEquiv∙ _)
  change-class : {d k : ℕ} {X : Pointed₀} (p : d ≡ k) (v : X →∙ K d) →
    subst (λ j → coHomRed j ℤ/2 X) p ST.∣ v ∣₂ ≡ ST.∣ ≃∙map (change p) ∘∙ v ∣₂
  change-class {d} {X = X} = J (λ j p → (v : X →∙ K d) →
    subst (λ t → coHomRed t ℤ/2 X) p ST.∣ v ∣₂ ≡ ST.∣ ≃∙map (change p) ∘∙ v ∣₂)
    (λ v → transportRefl _ ∙ cong ST.∣_∣₂
      (sym (∘∙-idʳ v) ∙ cong (λ e → ≃∙map e ∘∙ v) (sym (transportRefl (idEquiv∙ _)))))
  loop-preserves : {A B : Pointed₀} (r : ℕ) (f : A →∙ B) → isEquiv (f .fst) → isEquiv (Ω^→ r f .fst)
  loop-preserves zero f p = p
  loop-preserves (suc r) f p = isEquivΩ→ (Ω^→ r f) (loop-preserves r f p)
  loops : {A B : Pointed₀} (r : ℕ) (e : A ≃∙ B) → (Ω^ r) A ≃∙ (Ω^ r) B
  loops r e = (Ω^→ r f .fst , loop-preserves r f (e .fst .snd)) , Ω^→ r f .snd
    where f = ≃∙map e

module At {A B U V : Pointed₀} (p : A →∙ B) (q : U →∙ V) (r : ℕ)
  (a : A →∙ (Ω^ r) U) (b : B →∙ (Ω^ r) V) (e : Ω^→ r q ∘∙ a ≡ b ∘∙ p) (d : ℕ) where
  private
    module T = Map.Target q r
    module C = Aug.At p q r a b e
    β = T.codomain-back ∘∙ b
    eps = L.iterated-counit r V
  abstract
    computes : (u : V →∙ K (r + d)) → C.base-map d .fst ST.∣ u ∣₂ ≡ ST.∣ ≃∙map (coeff r d) ∘∙ (Ω^→ r u ∘∙ b) ∣₂
    computes u = cong (λ f → Map.desuspend r d B .fst ST.∣ f ∣₂)
      (sym (∘∙-assoc u eps (L.suspendArrow r β)) ∙ cong (_∘∙ L.suspendArrow r β) (N.counit-natural r u)
       ∙ ∘∙-assoc (L.iterated-counit r _) (L.suspendArrow r (L.loopArrow r u)) (L.suspendArrow r β)
       ∙ cong (L.iterated-counit r _ ∘∙_) (sym (N.suspend-comp r (L.loopArrow r u) β)))
      ∙ Coeff.on-representative r d (L.loopArrow r u ∘∙ β)
      ∙ cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM d) (funExt λ x → cong (Coeff.coefficient r d .fst)
        (cong (λ f → L.loopArrow r u .fst (f .fst (b .fst x))) T.codomain-agrees
        ∙ cong (λ f → f .fst (b .fst x)) (natural r u))))

module Oriented {A U : Pointed₀} (r n m : ℕ) (o : Sphere.Oriented r n m)
  (p : A →∙ S₊∙ (suc n)) (q : U →∙ S₊∙ (suc m)) (a : A →∙ (Ω^ r) U)
  (e : Ω^→ r q ∘∙ a ≡ Sphere.Oriented.sphere-map o ∘∙ p) where
  private
    module S = Sphere.Oriented o
    module C = Aug.At p q r a S.sphere-map e
    lo = gen-HⁿSⁿ-raw ℤ/2Ring (suc n)
    hi = gen-HⁿSⁿ-raw ℤ/2Ring (suc m)
  abstract
    generator : (h : suc m ≡ r + suc n) → C.base-map (suc n) .fst
      (subst (λ j → coHomRed j ℤ/2 (S₊∙ (suc m))) h ST.∣ hi ∣₂) ≡ ST.∣ lo ∣₂
    generator h = cong (C.base-map (suc n) .fst) (change-class h hi)
      ∙ At.computes p q r a S.sphere-map e (suc n) (v ∘∙ hi)
      ∙ cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM (suc n)) (funExt λ x →
        cong (λ f → ≃∙map c .fst (f .fst (S.sphere-map .fst x))) (Ω^→∘∙ r v hi)
        ∙ cong (λ f → ≃∙map c .fst (Ω^→ r v .fst (f .fst x))) S.on-fundamental
        ∙ cong (λ f → f .fst (lo .fst x)) (Rigidity.EM-mod2-self-equivalence-identity (suc n) full)))
      where
      v : K (suc m) →∙ K (r + suc n)
      v = ≃∙map (change h)
      c : (Ω^ r) (K (r + suc n)) ≃∙ K (suc n)
      c = coeff r (suc n)
      full : K (suc n) ≃∙ K (suc n)
      full = compEquiv∙ (compEquiv∙ S.coefficients (loops r (change h))) c
