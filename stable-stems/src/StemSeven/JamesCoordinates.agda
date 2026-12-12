{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module StemSeven.JamesCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (Iso; invIso)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (Susp∙; toSuspPointed)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (botᵣ⁻; botᵣIso; bot□; hom-botᵣ⁻'; suspMapπ'Hom)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import HopfInvariantOne.Geometry.FiberSquareNaturality using (boundary)
open import HopfInvariantOne.Geometry.BoundaryFiber using (module BoundaryFiber)
import StemSeven.JamesFibre as Canon

private
  -- Equal fibres of the first map give equal outputs of the second one.
  compare : {A B C : Group₀} (f : GroupHom A B) (g : GroupHom A C)
    → ((a : fst A) → isInKer f a → isInKer g a)
    → (a b : fst A) → fst f a ≡ fst f b → fst g a ≡ fst g b
  compare {A} {B} {C} f g ker a b q =
    sym (Z.·IdR _) ∙ cong (fst g a Z.·_) (sym (Z.·InvL (fst g b)))
    ∙ Z.·Assoc _ _ _ ∙ cong (Z._· fst g b) out ∙ Z.·IdL _
    where
    module X = GroupStr (snd A)
    module Y = GroupStr (snd B)
    module Z = GroupStr (snd C)
    open IsGroupHom
    diff : (D : Group₀) (u : GroupHom A D) →
      fst u (a X.· X.inv b) ≡ GroupStr._·_ (snd D) (fst u a) (GroupStr.inv (snd D) (fst u b))
    diff D u = pres· (snd u) _ _ ∙ cong (GroupStr._·_ (snd D) (fst u a)) (presinv (snd u) b)
    out = sym (diff C g) ∙ ker (a X.· X.inv b)
      (diff B f ∙ cong (Y._· Y.inv (fst f b)) q ∙ Y.·InvR (fst f b))

  -- The adjunction on homotopy groups and its naturality for postcomposition.
  module Adj (n : ℕ) (X : Pointed₀) where
    Y = Susp∙ (typ X)
    adj : GroupIso (π'Gr (suc n) Y) (π'Gr n (Ω Y))
    fst adj = ST.setTruncIso (invIso (botᵣIso {A = X} (suc n)))
    snd adj = makeIsGroupHom (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
      (λ f g → cong ST.∣_∣₂ (hom-botᵣ⁻' {A = X} n f g)))
    h = GroupIso→GroupHom adj

  abstract
    natural : (n : ℕ) (X Y : Pointed₀) (f : Adj.Y n X →∙ Adj.Y n Y)
      (u : π' (suc (suc n)) (Adj.Y n X)) →
      fst (Adj.h n Y) (fst (π'∘∙Hom (suc n) f) u)
      ≡ fst (π'∘∙Hom n (Ω→ f)) (fst (Adj.h n X) u)
    natural n X Y f = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt (λ x → Ω→∘ f u (fst (toSuspPointed (S₊∙ (suc n))) x))))

    unit : (n : ℕ) (X : Pointed₀) (u : S₊∙ (suc n) →∙ X)
      → botᵣ⁻ {A = X} (suc n) (Cubical.Homotopy.Group.SuspensionMap.suspMap n u)
        ≡ toSuspPointed X ∘∙ u
    unit n X u = cong (botᵣ⁻ {A = X} (suc n)) (bot□ n u)
      ∙ Iso.ret (botᵣIso {A = X} (suc n)) (toSuspPointed X ∘∙ u)

module On (f : Canon.Map) (s : Canon.Chart f) (n : ℕ) where
  module Q = π'LES f
  A = π'Gr (suc n) (S₊∙ 4)
  D = π'Gr n Q.fib
  D₃ = π'Gr n (S₊∙ 3)
  ∂ = Q.B→fib n
  E : GroupHom D₃ A
  E = suspMapπ'Hom {A = S₊∙ 3} n

  private
    module C = Canon.On f s
    module K = BoundaryFiber f
    module U = Adj n (S₊∙ 6)
    module V = Adj n (S₊∙ 3)
    β = boundary f
    module L = π'LES β

    other : GroupHom A D
    other = compGroupHom V.h (L.A→B n)
    pre : GroupEquiv (π'Gr n L.fib) (π'Gr (suc n) (S₊∙ 7))
    pre = compGroupEquiv (π'Iso n K.canonical-equivalence)
      (invGroupEquiv (GroupIso→GroupEquiv U.adj))
    back = fst (fst pre)
    top = Q.A→B (suc n)
    proj = L.fib→A n

    abstract
      square : (z : π' (suc n) L.fib)
        → fst V.h (fst top (back z)) ≡ fst proj z
      square z = natural n (S₊∙ 6) (S₊∙ 3) f (back z)
        ∙ cong (fst (π'∘∙Hom n (Ω→ f))) (Iso.sec (fst U.adj)
            (fst (fst (π'Iso n K.canonical-equivalence)) z))
        ∙ align z
        where
        align : (z : π' (suc n) L.fib)
          → fst (π'∘∙Hom n (Ω→ f)) (fst (fst (π'Iso n K.canonical-equivalence)) z)
            ≡ fst proj z
        align = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
          (sym (∘∙-assoc (Ω→ f) (≃∙map K.canonical-equivalence) u)
            ∙ cong (_∘∙ u) K.projection-square)

      other→boundary : (a : fst A) → isInKer other a → isInKer ∂ a
      other→boundary a p = Q.Im-A→B⊂Ker-B→fib n a
        (PT.map (λ { (z , q) → back z , sym (Iso.ret (fst V.adj) (fst top (back z)))
          ∙ cong (Iso.inv (fst V.adj)) (square z ∙ q) ∙ Iso.ret (fst V.adj) a })
          (L.Ker-A→B⊂Im-fib→A n (fst V.h a) p))

      boundary→other : (a : fst A) → isInKer ∂ a → isInKer other a
      boundary→other a p = L.Im-fib→A⊂Ker-A→B n (fst V.h a)
        (PT.map (λ { (b , q) → invEq (fst pre) b ,
          sym (square (invEq (fst pre) b))
            ∙ cong (fst V.h) (cong (fst top) (secEq (fst pre) b) ∙ q) })
          (Q.Ker-B→fib⊂Im-A→B n a p))

      read : (d : fst D₃) → fst other (fst E d) ≡ fst (fst (π'Iso n C.chart)) d
      read = ST.elim (λ _ → ST.isSetPathImplicit) λ u → cong ST.∣_∣₂
        (cong (β ∘∙_) (unit n (S₊∙ 3) u) ∙ sym (∘∙-assoc β (toSuspPointed (S₊∙ 3)) u))

    coord = fst (π'Iso n C.chart)

  abstract
    representative : (a : fst A) → Σ[ d ∈ fst D₃ ] fst ∂ (fst E d) ≡ fst ∂ a
    representative a = invEq coord (fst other a) , compare other ∂ other→boundary _ a
        (read (invEq coord (fst other a)) ∙ secEq coord (fst other a))

    injective : isInjective (compGroupHom E ∂)
    injective d p = sym (retEq coord d)
      ∙ cong (invEq coord) (sym (read d) ∙ boundary→other (fst E d) p
        ∙ sym (IsGroupHom.pres1 (snd (π'Iso n C.chart))))
      ∙ retEq coord (1π' (suc n))

