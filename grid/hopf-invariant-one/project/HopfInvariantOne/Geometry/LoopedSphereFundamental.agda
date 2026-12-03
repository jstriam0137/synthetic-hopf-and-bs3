{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.LoopedSphereFundamental where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp.Base using (Susp∙; north; south; merid)
open import Cubical.HITs.Susp.Properties using (ΩSuspAdjointIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω≃∙; Ω^_; Ω^→)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM≃ΩEM+1; EM→ΩEM+1-0ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (gen-HⁿSⁿ-raw)
open import HopfInvariantOne.Geometry.CofiberCounit using (adjoint-postcompose)

private
  S K : ℕ → Pointed₀
  S = λ d → S₊∙ (suc d)
  K = λ d → EM∙ ℤ/2 (suc d)
  fundamental : (d : ℕ) → S d →∙ K d
  fundamental d = gen-HⁿSⁿ-raw ℤ/2Ring (suc d)
  shift : (d : ℕ) → K d ≃∙ Ω (K (suc d))
  shift d = EM≃ΩEM+1 {G = ℤ/2} (suc d) , EM→ΩEM+1-0ₖ {G = ℤ/2} (suc d)
  adjoint-natural : {X Y Z : Pointed₀} (f : Susp∙ (typ X) →∙ Y) (g : Y →∙ Z)
    → Iso.inv (ΩSuspAdjointIso {A = X}) (g ∘∙ f) ≡ Ω→ g ∘∙ Iso.inv (ΩSuspAdjointIso {A = X}) f
  adjoint-natural {X} f g = cong (Iso.inv (ΩSuspAdjointIso {A = X}))
    (cong (g ∘∙_) (sym (Iso.sec (ΩSuspAdjointIso {A = X}) f)) ∙ adjoint-postcompose (Iso.inv (ΩSuspAdjointIso {A = X}) f) g)
    ∙ Iso.ret (ΩSuspAdjointIso {A = X}) (Ω→ g ∘∙ Iso.inv (ΩSuspAdjointIso {A = X}) f)
  first : (d : ℕ) → Iso.inv (ΩSuspAdjointIso {A = S d}) (fundamental (suc d))
    ≡ ≃∙map (shift d) ∘∙ fundamental d
  first d = cong (Iso.inv (ΩSuspAdjointIso {A = S d})) (sym unfolds)
    ∙ Iso.ret (ΩSuspAdjointIso {A = S d}) (≃∙map (shift d) ∘∙ fundamental d)
    where
    unfolds : Iso.fun (ΩSuspAdjointIso {A = S d}) (≃∙map (shift d) ∘∙ fundamental d) ≡ fundamental (suc d)
    unfolds i .fst north = 0ₖ {G = ℤ/2} (suc (suc d))
    unfolds i .fst south = 0ₖ {G = ℤ/2} (suc (suc d))
    unfolds i .fst (merid x j) = ≃∙map (shift d) .fst (fundamental d .fst x) j
    unfolds i .snd = refl

-- The map is the repeated adjoint of an identity on the larger sphere.
-- Its coefficient comparison consists entirely of the actual EM loop equivalences.
record Oriented (r d m : ℕ) : Type₀ where
  field
    sphere-map : S d →∙ (Ω^ r) (S m)
    coefficients : K d ≃∙ (Ω^ r) (K m)
    on-fundamental : Ω^→ r (fundamental m) ∘∙ sphere-map ≡ ≃∙map coefficients ∘∙ fundamental d

private
  end : ℕ → ℕ → ℕ
  end zero d = d
  end (suc r) d = end r (suc d)
  arithmetic : (r d : ℕ) → end r d ≡ d + r
  arithmetic zero d = sym (+-zero d)
  arithmetic (suc r) d = arithmetic r (suc d) ∙ sym (+-suc d r)
  open Oriented
  initial : (d : ℕ) → Oriented 0 d d
  sphere-map (initial d) = idfun∙ _
  coefficients (initial d) = idEquiv _ , refl
  on-fundamental (initial d) = ∘∙-idˡ (fundamental d) ∙ sym (∘∙-idʳ (fundamental d))
  next : {r d m : ℕ} → Oriented r (suc d) m → Oriented (suc r) d m
  sphere-map (next {d = d} A) = Iso.inv (ΩSuspAdjointIso {A = S d}) (sphere-map A)
  coefficients (next {d = d} A) = compEquiv∙ (shift d) (Ω≃∙ (coefficients A))
  on-fundamental (next {r} {d} {m} A) =
    sym (adjoint-natural {X = S d} (sphere-map A) (Ω^→ r (fundamental m)))
    ∙ cong (Iso.inv (ΩSuspAdjointIso {A = S d})) (on-fundamental A)
    ∙ adjoint-natural {X = S d} (fundamental (suc d)) (≃∙map (coefficients A))
    ∙ cong (Ω→ (≃∙map (coefficients A)) ∘∙_) (first d)
    ∙ sym (∘∙-assoc (Ω→ (≃∙map (coefficients A))) (≃∙map (shift d)) (fundamental d))
  raw : (r d : ℕ) → Oriented r d (end r d)
  raw zero d = initial d
  raw (suc r) d = next (raw r (suc d))

oriented : (r d : ℕ) → Oriented r d (d + r)
oriented r d = subst (Oriented r d) (arithmetic r d) (raw r d)
