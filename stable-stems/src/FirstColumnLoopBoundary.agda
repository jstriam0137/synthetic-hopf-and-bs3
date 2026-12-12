{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module FirstColumnLoopBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit)
open import Cubical.Foundations.Path using (sym≡flipSquare; flipSquare)
open import Cubical.Data.Nat.Base using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω^_; Ω^→; Ω→∘)
open import Cubical.Homotopy.Group.LES using
  (module ΩLES; module π'LES; ΩFibreIso; Ω^Fibre≃∙⁻; ←∙∙lCancel-refl-refl)
open import Cubical.Homotopy.Group.Base using (π'; π'∘∙Hom; IsoSphereMapΩ; Ω^→≈post∘∙)
import BoundaryRepresentative as Rep

private
  reverse-preserved : {A B : Pointed₀} (f : A →∙ B) (q : typ (Ω A))
    → fst (Ω→ f) (sym q) ≡ sym (fst (Ω→ f) q)
  reverse-preserved {A} {B} = →∙J {A = A}
    (λ b f → (q : typ (Ω A)) → fst (Ω→ f) (sym q) ≡ sym (fst (Ω→ f) q))
    λ f q → sym (rUnit (cong f (sym q))) ∙ cong sym (rUnit (cong f q))

  one-loop : {A B : Pointed₀} (f : A →∙ B) (q : typ (Ω (Ω B)))
    → Iso.inv (ΩFibreIso f) (refl , snd (Ω→ f) ∙ q)
    ≡ fst (Ω→ (ΩLES.ΩB→fibΩ^f f 0)) (sym q)
  one-loop {A} {B} = →∙J {A = A}
    (λ b f → (q : typ (Ω (Ω (typ B , b))))
       → Iso.inv (ΩFibreIso f) (refl , snd (Ω→ f) ∙ q)
       ≡ fst (Ω→ (ΩLES.ΩB→fibΩ^f f 0)) (sym q)) strict
    where
    strict : (f : typ A → typ B) (q : typ (Ω (Ω (typ B , f (pt A)))))
      → Iso.inv (ΩFibreIso (f , refl)) (refl , sym (rUnit refl) ∙ q)
      ≡ fst (Ω→ (ΩLES.ΩB→fibΩ^f (f , refl) 0)) (sym q)
    strict f q = (λ i j → pt A , ←∙∙lCancel-refl-refl q i j)
      ∙ cong (cong (fst inc)) (sym (sym≡flipSquare q))
      ∙ rUnit (cong (fst inc) (sym q))
      ∙ cong (λ g → fst (Ω→ g) (sym q)) (sym reduce)
      where
      B₀ = typ B , f (pt A)
      inc : Ω B₀ →∙ ΩLES.fibf (f , refl)
      inc = (pt A ,_) , refl
      pad : Ω B₀ →∙ Ω B₀
      pad = (refl ∙_) , sym (rUnit refl)
      erase : pad ≡ idfun∙ (Ω B₀)
      erase = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ p → sym (lUnit p))
      reduce : ΩLES.ΩB→fibΩ^f (f , refl) 0 ≡ inc
      reduce = ΣPathP (refl , rUnit (cong (pt A ,_) (sym (rUnit refl))))
        ∙ cong (inc ∘∙_) erase ∙ ∘∙-idˡ inc

-- Cubical's iterated connecting map interchanges the outer two loop
-- coordinates at each step.  On a double loop this transposition is inversion.
step : {A B : Pointed₀} (f : A →∙ B) (m : ℕ) (x : typ ((Ω^ (suc (suc m))) B))
  → fst (ΩLES.ΩB→Ω^fibf f (suc m)) x
  ≡ fst (Ω→ (ΩLES.ΩB→Ω^fibf f m)) (sym x)
step f m x = cong (fst (Ω→ decode)) (one-loop (Ω^→ m f) x)
  ∙ sym (Ω→∘ decode (ΩLES.ΩB→fibΩ^f f m) (sym x))
  where decode = ≃∙map (Ω^Fibre≃∙⁻ m f)

module Induce {A A' B B' : Pointed₀} (h : A →∙ B) (h' : A' →∙ B')
  (r : B →∙ B') (e : π'LES.fib h →∙ π'LES.fib h')
  (base : e ∘∙ ΩLES.ΩB→Ω^fibf h 0 ≡ ΩLES.ΩB→Ω^fibf h' 0 ∘∙ Ω→ r) where

  natural : (m : ℕ) → Ω^→ m e ∘∙ ΩLES.ΩB→Ω^fibf h m
    ≡ ΩLES.ΩB→Ω^fibf h' m ∘∙ Ω^→ (suc m) r
  natural zero = base
  natural (suc m) = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt law)
    where
    δ = ΩLES.ΩB→Ω^fibf h m
    δ' = ΩLES.ΩB→Ω^fibf h' m
    R = Ω^→ (suc m) r
    E = Ω^→ m e
    law : (x : typ ((Ω^ (suc (suc m))) B))
      → fst (Ω→ E) (fst (ΩLES.ΩB→Ω^fibf h (suc m)) x)
      ≡ fst (ΩLES.ΩB→Ω^fibf h' (suc m)) (fst (Ω→ R) x)
    law x = cong (fst (Ω→ E)) (step h m x)
      ∙ sym (Ω→∘ E δ (sym x))
      ∙ cong (λ g → fst (Ω→ g) (sym x)) (natural m)
      ∙ Ω→∘ δ' R (sym x)
      ∙ cong (fst (Ω→ δ')) (reverse-preserved R x)
      ∙ sym (step h' m (fst (Ω→ R) x))

  private
    post-loops : {X Y : Pointed₀} (n : ℕ) (v : X →∙ Y) (u : S₊∙ (suc n) →∙ X)
      → fst (Ω^→ (suc n) v) (Iso.fun (IsoSphereMapΩ (suc n)) u)
      ≡ Iso.fun (IsoSphereMapΩ (suc n)) (v ∘∙ u)
    post-loops n v u = sym (Iso.sec (IsoSphereMapΩ (suc n)) _)
      ∙ cong (Iso.fun (IsoSphereMapΩ (suc n)))
        (sym (λ i → fst (Ω^→≈post∘∙ n v i) (Iso.fun (IsoSphereMapΩ (suc n)) u))
        ∙ cong (v ∘∙_) (Iso.ret (IsoSphereMapΩ (suc n)) u))

  on-boundary : (n : ℕ) (a : π' (suc (suc n)) B)
    → fst (π'∘∙Hom n e) (fst (π'LES.B→fib h n) a)
    ≡ fst (π'LES.B→fib h' n) (fst (π'∘∙Hom (suc n) r) a)
  on-boundary n = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
    cong (fst (π'∘∙Hom n e)) (Rep.Connecting.represents h n u)
    ∙ cong ST.∣_∣₂
      (sym (Iso.ret (IsoSphereMapΩ (suc n)) _)
      ∙ cong (Iso.inv (IsoSphereMapΩ (suc n)))
        (sym (post-loops n e (Rep.Connecting.representative h n u))
        ∙ cong (fst (Ω^→ (suc n) e)) (Iso.sec (IsoSphereMapΩ (suc n)) _)
        ∙ (λ i → fst (natural (suc n) i) (Iso.fun (IsoSphereMapΩ (suc (suc n))) u))
        ∙ cong (fst (ΩLES.ΩB→Ω^fibf h' (suc n))) (post-loops (suc n) r u)))
    ∙ sym (Rep.Connecting.represents h' n (r ∘∙ u))
