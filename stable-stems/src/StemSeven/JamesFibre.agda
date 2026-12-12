{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesFibre where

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
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Sn using (S₊)
import StemSeven.SphereRecognition as R

private
  module At (A B : Pointed₀) (u : A →∙ B) where
    module L = π'LES u
    abstract
      induces : isConnected 5 (typ L.fib) → isEquiv (fst (π'∘∙Hom 2 u))
      induces connected = SES→isEquiv
        (isContr→≡UnitGroup (connected-pi'-contractible {A = L.fib} 2 connected))
        (isContr→≡UnitGroup (connected-pi'-contractible {A = L.fib} 1
          (isConnectedSubtr 4 1 connected)))
        (L.fib→A 2) (L.A→B 2) (L.B→fib 1)
        (L.Ker-A→B⊂Im-fib→A 2) (L.Ker-B→fib⊂Im-A→B 1)

  abstract
    compose : {A B C : Pointed₀} (g : B →∙ C) (h : A →∙ B)
      → isEquiv (fst (π'∘∙Hom 2 g)) → isEquiv (fst (π'∘∙Hom 2 h))
      → isEquiv (fst (π'∘∙Hom 2 (g ∘∙ h)))
    compose g h eg eh = subst isEquiv (funExt
      (ST.elim (λ _ → ST.isSetPathImplicit)
        (λ u → cong ST.∣_∣₂ (sym (∘∙-assoc g h u)))))
      (snd (compEquiv (fst (π'∘∙Hom 2 h) , eh) (fst (π'∘∙Hom 2 g) , eg)))

  S = S₊∙ 3
  T = Ω (S₊∙ 4)
  unit : S →∙ T
  unit = toSuspPointed S

  abstract
    unit-iso : isEquiv (fst (π'∘∙Hom 2 unit))
    unit-iso = At.induces S T unit
      (isConnectedSubtr 5 1 (isConnectedσ 2 {A = S} (sphereConnected 3) (pt T)))

-- The suspension unit followed by the genuine loop-to-fibre boundary
-- selects a map independently of the witness of sphericality. The mere
-- witness is used only to prove that this selected map is invertible.
Map = S₊∙ 7 →∙ S₊∙ 4
Chart : Map → Type₀
Chart f = PT.∥ π'LES.fib f ≃∙ S₊∙ 3 ∥₁

module On (f : Map) (s : Chart f) where
  private
    module Q = π'LES f
    F = Q.fib
    β : T →∙ F
    β = boundary f
    module L = π'LES β

    abstract
      beta-iso : isEquiv (fst (π'∘∙Hom 2 β))
      beta-iso = At.induces T F β
        (isConnectedRetractFromIso 5
          (equivToIso (fst (BoundaryFiber.canonical-equivalence f)))
          (isConnectedSubtr 5 2 (isConnectedPath 7 (sphereConnected 7) _ _)))

      canonical : isEquiv (fst (β ∘∙ unit))
      canonical = R.On.recognizes 2 F (β ∘∙ unit)
        s (compose β unit beta-iso unit-iso)

  chart : S₊∙ 3 ≃∙ π'LES.fib f
  chart = (fst (β ∘∙ unit) , canonical) , snd (β ∘∙ unit)

