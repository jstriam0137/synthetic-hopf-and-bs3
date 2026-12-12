{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.Projection where

-- The map is an input. Neither multiplication nor a global family of charts
-- occurs here. The two generation implications hold even before assuming
-- that the homotopy fibre is a sphere.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (ℤ; pos)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected; isConnectedPathSⁿ)
open import Cubical.HITs.Truncation using (propTruncTrunc1Iso)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Connected using (isConnectedSubtr)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ; πₙ'Sⁿ≅ℤ-idfun∙)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap)
open import Cubical.Algebra.Group.Base using (Group₀)
open import Cubical.Algebra.Group.Exact using (IsExact; im∈ker; ker∈im)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import HopfStable.Connectivity using (connected-pi'-contractible)
open import ImageGeneration using (Onto; onto-from-other-column)
open import StemThree.FiniteFamilyBound using (Bound; isPropBound)
open import StemThree.BoundTransfers using (equivalence-bound)
import HopfKernel.Brunerie as B

module W = B.Octonionic
A G D₇ : Group₀
A = π'Gr 14 (S₊∙ 8)
G = π'Gr 15 (S₊∙ 9)
D₇ = π'Gr 13 (S₊∙ 7)
Projection = S₊∙ 15 →∙ S₊∙ 8

SphereFibre : Projection → Type₀
SphereFibre f = T.∥ typ (π'LES.fib f) ≃ S₊ 7 ∥₁

private
  abstract
    degree : (n : ℕ) → GroupEquiv ℤGroup (π'Gr n (S₊∙ (suc n)))
    degree n = invGroupEquiv (GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ n))

    degree-one : (n : ℕ) → fst (fst (degree n)) (pos 1) ≡ ∣ idfun∙ (S₊∙ (suc n)) ∣₂
    degree-one n = sym (cong (invEq (fst (GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ n))))
                     (πₙ'Sⁿ≅ℤ-idfun∙ n))
                   ∙ retEq (fst (GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ n))) ∣ idfun∙ _ ∣₂

    vanishing : isContr (π' 14 (S₊∙ 15))
    vanishing = connected-pi'-contractible {A = S₊∙ 15} 13 (sphereConnected 15)

  basis = degree 14
  basis-one = degree-one 14


module On (f : Projection) where
  module L = π'LES f
  D : Group₀
  D = π'Gr 13 L.fib

  h : fst A
  h = ∣ f ∣₂
  x : fst G
  x = ∣ suspMap 14 f ∣₂
  col : GroupHom ℤGroup A
  col = compGroupHom (GroupEquiv→GroupHom basis) (L.A→B 14)
  ∂ : GroupHom A D
  ∂ = L.B→fib 13
  b : fst D
  b = fst ∂ W.square
  stable : GroupHom ℤGroup G
  stable = compGroupHom col W.E

  abstract
    at-one : fst col (pos 1) ≡ h
    at-one = cong (fst (L.A→B 14)) basis-one ∙ cong ∣_∣₂ (∘∙-idˡ f)

    stable-at-one : fst stable (pos 1) ≡ x
    stable-at-one = cong (fst W.E) at-one

    exact : IsExact col ∂
    im∈ker (exact a) p = L.Im-A→B⊂Ker-B→fib 13 a
      (T.map (λ { (z , q) → fst (fst basis) z , q }) p)
    ker∈im (exact a) p = T.map (λ { (u , q) → invEq (fst basis) u ,
      cong (fst (L.A→B 14)) (secEq (fst basis) u) ∙ q })
      (L.Ker-B→fib⊂Im-A→B 13 a p)

    onto : isSurjective ∂
    onto d = L.Ker-fib→A⊂Im-B→fib 13 d (isContr→isProp vanishing _ _)

    pointed-chart : SphereFibre f → T.∥ L.fib ≃∙ S₊∙ 7 ∥₁
    pointed-chart = T.rec T.squash₁ λ e →
      T.map (λ p → e , p) (Iso.inv propTruncTrunc1Iso
        (fst (isConnectedSubtr 1 6 (isConnectedPathSⁿ 6 (fst e (pt L.fib)) (pt (S₊∙ 7))))))

    charts : SphereFibre f → T.∥ GroupEquiv D D₇ ∥₁
    charts s = T.map (π'Iso 13) (pointed-chart s)

    fibre-bound : {m : ℕ} → SphereFibre f → Bound m (fst D₇) → Bound m (fst D)
    fibre-bound {m} s bd = T.rec (isPropBound m (fst D))
      (λ e → equivalence-bound (fst (invGroupEquiv e)) bd) (charts s)

  whitehead-column : ℤ → fst A
  whitehead-column z = z ℤ[ A ]· W.square
  BoundaryGenerates = Onto (λ z → fst ∂ (whitehead-column z))
  HopfGenerates = isSurjective stable

  abstract
    boundary-to-stem : BoundaryGenerates → HopfGenerates
    boundary-to-stem = onto-from-other-column ∂ W.E (fst col) whitehead-column
      W.suspension-onto (λ u → ker∈im (exact u))
      (λ z → W.multiple→kernel (whitehead-column z) T.∣ z , refl ∣₁)

    stem-to-boundary : HopfGenerates → BoundaryGenerates
    stem-to-boundary = onto-from-other-column W.E ∂ whitehead-column (fst col)
      onto W.kernel→multiple (λ z → im∈ker (exact (fst col z)) T.∣ z , refl ∣₁)
