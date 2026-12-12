{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.CanonicalChart where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Algebra.Group.Exact using (SES→isEquiv)
open import Cubical.Algebra.Group.Instances.Unit using (isContr→≡UnitGroup)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
open import HopfInvariantOne.Geometry.BoundaryFiber using (module BoundaryFiber)
import StemSeven.Projection as P
import StemSeven.SphereRecognition as R

private
  module At (A B : Pointed₀) (u : A →∙ B) where
    module L = π'LES u
    abstract
      induces : isConnected 9 (typ L.fib) → isEquiv (fst (π'∘∙Hom 6 u))
      induces connected = SES→isEquiv
        (isContr→≡UnitGroup (connected-pi'-contractible {A = L.fib} 6 connected))
        (isContr→≡UnitGroup (connected-pi'-contractible {A = L.fib} 5
          (isConnectedSubtr 8 1 connected)))
        (L.fib→A 6) (L.A→B 6) (L.B→fib 5)
        (L.Ker-A→B⊂Im-fib→A 6) (L.Ker-B→fib⊂Im-A→B 5)

  abstract
    compose : {A B C : Pointed₀} (g : B →∙ C) (h : A →∙ B)
      → isEquiv (fst (π'∘∙Hom 6 g)) → isEquiv (fst (π'∘∙Hom 6 h))
      → isEquiv (fst (π'∘∙Hom 6 (g ∘∙ h)))
    compose g h eg eh = subst isEquiv (funExt
      (ST.elim (λ _ → ST.isSetPathImplicit)
        (λ u → cong ST.∣_∣₂ (sym (∘∙-assoc g h u)))))
      (snd (compEquiv (fst (π'∘∙Hom 6 h) , eh) (fst (π'∘∙Hom 6 g) , eg)))

  S = S₊∙ 7
  T = Ω (S₊∙ 8)
  unit : S →∙ T
  unit = toSuspPointed S

  abstract
    unit-iso : isEquiv (fst (π'∘∙Hom 6 unit))
    unit-iso = At.induces S T unit
      (isConnectedSubtr 9 5 (isConnectedσ 6 {A = S} (sphereConnected 7) (pt T)))

-- The suspension unit followed by the genuine loop-to-fibre boundary
-- selects a map independently of the witness of sphericality. The mere
-- witness is used only to prove that this selected map is invertible.
module On (f : P.Projection) (s : P.SphereFibre f) where
  private
    module Q = P.On f
    F = Q.L.fib
    β : T →∙ F
    β = boundary f
    module L = π'LES β

    abstract
      beta-iso : isEquiv (fst (π'∘∙Hom 6 β))
      beta-iso = At.induces T F β
        (isConnectedRetractFromIso 9
          (equivToIso (fst (BoundaryFiber.canonical-equivalence f)))
          (isConnectedSubtr 9 6 (isConnectedPath 15 (sphereConnected 15) _ _)))

      canonical : isEquiv (fst (β ∘∙ unit))
      canonical = R.On.recognizes 6 F (β ∘∙ unit)
        (Q.pointed-chart s) (compose β unit beta-iso unit-iso)

  chart : S₊∙ 7 ≃∙ π'LES.fib f
  chart = (fst (β ∘∙ unit) , canonical) , snd (β ∘∙ unit)

  abstract
    groups : GroupEquiv P.D₇ (P.On.D f)
    groups = π'Iso 13 chart

    eval : Ω (S₊∙ 8) →∙ S₊∙ 7
    eval = ≃∙map (invEquiv∙ chart) ∘∙ β

    eval-unit : eval ∘∙ toSuspPointed (S₊∙ 7) ≡ idfun∙ (S₊∙ 7)
    eval-unit = ∘∙-assoc (≃∙map (invEquiv∙ chart)) β unit ∙ fst (≃∙→ret/sec∙ chart)
