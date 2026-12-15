{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixFibre where

-- With all abelian coefficients, the degree-sixteen comparison
-- gives vanishing in two adjacent degrees of the second fibre.
-- The other two terms in the exact sequences are stable stems 4 and 5.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Equiv using (isEquiv; compEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; invIso; isoToEquiv)
open import Cubical.Foundations.HLevels using (isOfHLevelRetractFromIso)
open import Cubical.Functions.Embedding using (isEmbedding; isEquiv→isEmbedding)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (fiberProjIso)
open import Cubical.HITs.Sn using (S₊∙; sphereConnected)
open import Cubical.HITs.Susp using (toSuspPointed)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Freudenthal using (isConnectedσ)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□; botᵣIso)
open import Cubical.Algebra.AbGroup.Base using (AbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; BijectionIso)
open import Cubical.Algebra.Group.MorphismProperties using (BijectionIsoToGroupEquiv)
open import StableStems.Vanishing using (fourth-stem; fifth-stem)
open import FibreCohomology using (fibre; down)
open import SixFibreDetection using (All; detect)
import JamesFibreComparison as Lift
import SixRestriction as R

-- Two ways that adjacent zero groups give an equivalence in the LES.
module Along {A B : Pointed₀} (f : A →∙ B) (n : ℕ) where
  private
    module L = π'LES f
    open IsGroupHom
    open BijectionIso

  abstract
    projection : isContr (fst (π'Gr n B)) → isContr (fst (π'Gr (suc n) B))
      → isEquiv (fst (L.fib→A n))
    projection below above = snd (fst (BijectionIsoToGroupEquiv e))
      where
      e : BijectionIso (π'Gr n L.fib) (π'Gr n A)
      fun e = L.fib→A n
      inj e x p = PT.rec (ST.squash₂ _ _) (λ { (y , r) → sym r
        ∙ cong (fst (L.B→fib n)) (isContr→isProp above y _) ∙ pres1 (snd (L.B→fib n)) })
        (L.Ker-fib→A⊂Im-B→fib n x p)
      surj e x = L.Ker-A→B⊂Im-fib→A n x (isContr→isProp below _ _)

    inclusion : isContr (fst (π'Gr n L.fib)) → isContr (fst (π'Gr (suc n) L.fib))
      → isEquiv (fst (L.A→B (suc n)))
    inclusion below above = snd (fst (BijectionIsoToGroupEquiv e))
      where
      e : BijectionIso (π'Gr (suc n) A) (π'Gr (suc n) B)
      fun e = L.A→B (suc n)
      inj e x p = PT.rec (ST.squash₂ _ _) (λ { (y , r) → sym r
        ∙ cong (fst (L.fib→A (suc n))) (isContr→isProp above y _) ∙ pres1 (snd (L.fib→A (suc n))) })
        (L.Ker-A→B⊂Im-fib→A (suc n) x p)
      surj e x = L.Ker-B→fib⊂Im-A→B n x (isContr→isProp below _ _)

private
  X = S₊∙ 5
  Y = S₊∙ 10
  Z = Ω (S₊∙ 11)
  σ = toSuspPointed X
  E = suspMapπ'Hom {A = X} 13
  adj = ST.setTruncIso (botᵣIso {A = X} 14)

  abstract
    four : isContr (fst (π'Gr 13 Z))
    four = isOfHLevelRetractFromIso 0 (ST.setTruncIso (botᵣIso {A = Y} 14)) (fourth-stem 5)

    five : isContr (fst (π'Gr 14 Z))
    five = isOfHLevelRetractFromIso 0 (ST.setTruncIso (botᵣIso {A = Y} 15)) (fifth-stem 4)

James = Ω (S₊∙ 6) →∙ Z

Comparison : James → Type₁
Comparison h = (A : AbGroup ℓ-zero) → isEmbedding (R.Extend.compare A 16 (fst h))

module On (h : James) (p : h ∘∙ σ ≡ const∙ X Z) where
  module F = π'LES h
  j = Lift.FibreLift.lift h σ p
  module G = π'LES j
  project = F.fib→A 13
  include = G.A→B 13

  abstract
    connected-projection : isConnectedFun 10 (λ (a : typ F.fib) → fst a)
    connected-projection x = isConnectedRetractFromIso 10
      (invIso (fiberProjIso _ (λ x → fst h x ≡ refl) x))
      (isConnectedPath 10 (isConnectedPath 11 (sphereConnected 11) _ _) _ _)

    first : isConnected 6 (typ F.fib)
    first = connectedFunPresConnected 6 {f = fst}
      (isConnectedPath 6 (sphereConnected 6) _ _) (isConnectedFunSubtr 6 4 _ connected-projection)

    second : isConnected 9 (typ G.fib)
    second = isConnectedFunCancel' (fst j) fst 9 connected-projection
      (isConnectedFunSubtr 9 1 _ (isConnectedσ 4 {A = X} (sphereConnected 5))) (pt F.fib)

    acyclic : Comparison h → All G.fib 14
    acyclic comparison A = fibre (fst j) (isConnectedSubtr 3 3 first) A 14
      (isEquiv→isEmbedding (R.restriction (fst h) refl (fst j) (λ _ → refl)
        A 15 (comparison A))) (pt F.fib)

    thirteen : Comparison h → isContr (fst (π'Gr 12 G.fib))
    thirteen comparison = detect 12 G.fib (isConnectedSubtr 3 6 second)
      (λ A → down A 13 (acyclic comparison A))

    fourteen : Comparison h → isContr (fst (π'Gr 13 G.fib))
    fourteen comparison = detect 13 G.fib (isConnectedSubtr 3 6 second) (acyclic comparison)

    square : (x : fst (π'Gr 13 X)) → fst E x ≡ Iso.fun adj (fst project (fst include x))
    square = ST.elim (λ _ → ST.isSetPathImplicit) λ u →
      cong ST.∣_∣₂ (bot□ {A = X} 13 u)
      ∙ cong (Iso.fun adj) (cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _) refl))

    complete : Comparison h → isEquiv (fst E)
    complete comparison = subst isEquiv (sym (funExt square))
      (snd (compEquiv (fst include , Along.inclusion j 12 (thirteen comparison) (fourteen comparison))
        (compEquiv (fst project , Along.projection h 13 four five) (isoToEquiv adj))))
