{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SixRimCalibration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (secEq)
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Connected using (isConnectedFunSubtr; isConnectedFun)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'Iso; π'∘∙Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Exact using (SES→isEquiv)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.Unit using (isContr→≡UnitGroup)
open import Cubical.Algebra.Group.ZAction using (characℤ≅ℤ)
open import HopfStable.PositiveHopf using (degree-basis; degree-basis-at-one)
open import HopfKernel.AttachmentKernel using (post-injective; post-surjective)

SameSign : (G : Group ℓ-zero) (x y : fst G) → Type₀
SameSign G x y = (x ≡ y) ⊎ (x ≡ GroupStr.inv (snd G) y)

sign-map : {G H : Group ℓ-zero} (h : GroupHom G H) {x y : fst G}
  → SameSign G x y → SameSign H (fst h x) (fst h y)
sign-map h (inl p) = inl (cong (fst h) p)
sign-map h (inr p) = inr (cong (fst h) p ∙ IsGroupHom.presinv (snd h) _)

point-map : (Unit , tt) →∙ S₊∙ 7
point-map = const∙ _ _
module U = π'LES point-map

loop-fibre : Ω (S₊∙ 7) ≃∙ U.fib
loop-fibre = isoToEquiv (iso (tt ,_) snd (λ _ → refl) (λ _ → refl)) , refl

meridian : S₊∙ 6 →∙ Ω (S₊∙ 7)
meridian = toSuspPointed (S₊∙ 6)

universal-meridian : S₊∙ 6 →∙ U.fib
universal-meridian = ≃∙map loop-fibre ∘∙ meridian

private
  compare : (G : Group ℓ-zero) (p q : GroupEquiv ℤGroup G)
    → SameSign G (fst (fst p) (pos 1)) (fst (fst q) (pos 1))
  compare G p q with characℤ≅ℤ (compGroupEquiv p (invGroupEquiv q))
  ... | inl t = inl (sym (secEq (fst q) _) ∙ cong (fst (fst q)) (λ i → fst (fst (t i)) (pos 1)))
  ... | inr t = inr (sym (secEq (fst q) _) ∙ cong (fst (fst q)) (λ i → fst (fst (t i)) (pos 1))
      ∙ IsGroupHom.presinv (snd q) (pos 1))

  unit-π : (n : ℕ) → isContr (π' (suc n) (Unit , tt))
  unit-π n = ST.∣ const∙ (S₊∙ (suc n)) (Unit , tt) ∣₂ , ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

  abstract
    boundary-iso : GroupEquiv (π'Gr 6 (S₊∙ 7)) (π'Gr 5 U.fib)
    boundary-iso = (fst (U.B→fib 5) , SES→isEquiv
        (isContr→≡UnitGroup {G = π'Gr 6 (Unit , tt)} (unit-π 6)) (isContr→≡UnitGroup {G = π'Gr 5 (Unit , tt)} (unit-π 5))
        (U.A→B 6) (U.B→fib 5) (U.fib→A 5)
        (U.Ker-B→fib⊂Im-A→B 5) (U.Ker-fib→A⊂Im-B→fib 5)) , snd (U.B→fib 5)

    boundary-eq : fst (fst boundary-iso) ≡ fst (U.B→fib 5)
    boundary-eq = refl

    meridian-iso : GroupEquiv (π'Gr 5 (S₊∙ 6)) (π'Gr 5 (Ω (S₊∙ 7)))
    meridian-iso = BijectionIsoToGroupEquiv bij
      where
      conn : isConnectedFun 12 (fst meridian)
      conn = isConnectedσ 5 {A = S₊∙ 6} (sphereConnected 6)
      bij : BijectionIso (π'Gr 5 (S₊∙ 6)) (π'Gr 5 (Ω (S₊∙ 7)))
      BijectionIso.fun bij = π'∘∙Hom 5 meridian
      BijectionIso.inj bij = post-injective 5 meridian (isConnectedFunSubtr 8 4 _ conn)
      BijectionIso.surj bij = post-surjective 5 meridian (isConnectedFunSubtr 7 5 _ conn)

    meridian-eq : fst (fst meridian-iso) ST.∣ idfun∙ (S₊∙ 6) ∣₂ ≡ ST.∣ meridian ∣₂
    meridian-eq = cong ST.∣_∣₂ (∘∙-idˡ meridian)

  p = compGroupEquiv (degree-basis 6) boundary-iso
  q = compGroupEquiv (compGroupEquiv (degree-basis 5) meridian-iso) (π'Iso 5 loop-fibre)

  left : fst (fst p) (pos 1) ≡ fst (U.B→fib 5) ST.∣ idfun∙ (S₊∙ 7) ∣₂
  left = cong (fst (fst boundary-iso)) (degree-basis-at-one 6)
    ∙ (λ i → boundary-eq i ST.∣ idfun∙ (S₊∙ 7) ∣₂)

  right : fst (fst q) (pos 1) ≡ ST.∣ universal-meridian ∣₂
  right = cong (fst (fst (π'Iso 5 loop-fibre)))
    (cong (fst (fst meridian-iso)) (degree-basis-at-one 5) ∙ meridian-eq)

abstract
  universal-sign : SameSign (π'Gr 5 U.fib)
    (fst (U.B→fib 5) ST.∣ idfun∙ (S₊∙ 7) ∣₂) ST.∣ universal-meridian ∣₂
  universal-sign = subst2 (SameSign (π'Gr 5 U.fib)) left right (compare (π'Gr 5 U.fib) p q)
