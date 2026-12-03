{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module HopfInvariantOne.Geometry.SphericalSmashRightRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Fin.Base using (fzero)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀comm→; ⋀comm→∙; ⋀comm→²)
open import Cubical.HITs.SmashProduct.SymmetricMonoidal using (⋀comm-sq)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import HopfInvariantOne.Geometry.HomotopyLES using (πAb; πAbMap)
open import HopfInvariantOne.Geometry.CanonicalLoopLES using (πAbMap-compose-point; πAbMap-constant-zero)
import HopfInvariantOne.Geometry.SphereSmashProjectionNull as Left
import HopfInvariantOne.Geometry.SphereHomotopyFactorization as Reps
import HopfInvariantOne.Geometry.SmashHomotopyPairing as Products
import HopfInvariantOne.Geometry.EMHomotopyEvaluation as E

module At {B C : Pointed₀} (f : B →∙ C) (A : Pointed₀) (p q : ℕ) (kills : Left.Kills f (2 + q)) where
  private
    S = S₊∙ (2 + p)
    k = (2 + p) + q
    d = 2 + k
    D = EM∙ ℤ/2 d
    module Source = Products.Universal S B p q
    module Target = Products.Universal A C p q
    module V = E.Evaluation ℤ/2 k
    module G = AbGroupStr (ℤ/2 .snd)
    module R = Reps.At {ℓ = ℓ-zero} p
    γ = R.cl (idfun∙ S)
    degree-path : (2 + p) + (2 + q) ≡ d
    degree-path = solveℕ!

    reverse-null : (s : S →∙ A) (u : C ⋀∙ A →∙ D) → PT.∥ u ∘∙ (f ⋀→∙ s) ≡ const∙ (B ⋀∙ S) D ∥₁
    reverse-null s = subst (λ t → (u : C ⋀∙ A →∙ EM∙ ℤ/2 t) → PT.∥ u ∘∙ (f ⋀→∙ s) ≡ const∙ (B ⋀∙ S) (EM∙ ℤ/2 t) ∥₁)
      degree-path (Left.Restrict.along f (2 + p) (2 + q) kills s)

    null : (s : S →∙ A) (u : A ⋀∙ C →∙ D) → PT.∥ u ∘∙ (s ⋀→∙ f) ≡ const∙ (S ⋀∙ B) D ∥₁
    null s u = PT.map (λ eq → →∙Homogeneous≡ (isHomogeneousEM d)
      (funExt λ x → cong (u .fst) (sym (⋀comm→² ((s ⋀→∙ f) .fst x)))
        ∙ cong (λ a → u .fst (⋀comm→ a)) (λ t → ⋀comm-sq s f t .fst x)
        ∙ (λ t → eq t .fst (⋀comm→ x)))) (reverse-null s (u ∘∙ ⋀comm→∙))

    on-sphere : (s : S →∙ A) (b : πAb q B .fst) (u : A ⋀∙ C →∙ D) →
      V.evaluate ST.∣ u ∣₂ .fst (Target.universal (R.cl s) (πAbMap q f .fst b)) ≡ fzero
    on-sphere s b u = PT.rec (G.is-set _ _) go (null s u)
      where
      prod = s ⋀→∙ f
      α = Source.universal γ b
      read : πAbMap k prod .fst α ≡ Target.universal (R.cl s) (πAbMap q f .fst b)
      read = Products.natural s f prod (idfun∙ (S ⋀∙ B)) (idfun∙ (A ⋀∙ C))
        (∘∙-idˡ prod ∙ sym (∘∙-idʳ prod)) p q γ b
        ∙ cong (λ x → Target.universal x (πAbMap q f .fst b)) (R.natural s (idfun∙ S) ∙ cong R.cl (∘∙-idˡ s))
      go : u ∘∙ prod ≡ const∙ (S ⋀∙ B) D →
        V.evaluate ST.∣ u ∣₂ .fst (Target.universal (R.cl s) (πAbMap q f .fst b)) ≡ fzero
      go eq = cong (V.evaluate ST.∣ u ∣₂ .fst) (sym read)
        ∙ cong (E.Coefficients.coefficient-hom ℤ/2 k .fst)
          (sym (πAbMap-compose-point k u prod α) ∙ cong (λ t → πAbMap k t .fst α) eq ∙ πAbMap-constant-zero k α)
        ∙ IsGroupHom.pres1 (E.Coefficients.coefficient-hom ℤ/2 k .snd)

  abstract
    zero : (a : πAb p A .fst) (b : πAb q B .fst) (u : coHomRed d ℤ/2 (A ⋀∙ C)) →
      V.evaluate u .fst (Target.universal a (πAbMap q f .fst b)) ≡ fzero
    zero a b = ST.elim (λ _ → isProp→isSet (G.is-set _ _)) λ u →
      PT.rec (G.is-set _ _) (λ { (s , e) → cong (λ x → V.evaluate ST.∣ u ∣₂ .fst
        (Target.universal x (πAbMap q f .fst b))) (sym e) ∙ on-sphere s b u }) (R.representative A a)
