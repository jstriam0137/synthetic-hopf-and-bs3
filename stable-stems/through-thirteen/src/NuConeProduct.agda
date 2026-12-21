{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuConeProduct where

-- Quotient description of the remaining summand of the two-cell group.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'-comm; π'∘∙Hom)
open import Cubical.Algebra.Group.Base using (GroupStr; Group₀)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Subgroup using (imGroup)
open import Cubical.Algebra.Group.QuotientGroup using (_/_)
open import Cubical.Algebra.Group.IsomorphismTheorems using (isoThm1; kerNormalSubgroup)
open import StemSeven.TorsionTransfer using (Comm)
open import ThirteenJames using (Stable)
open import MooreEta using (M; H)
open import NuConeExact using (Nine; Cone; top; bottom; Cν; kernel; onward)
open import NuConeChoice using (include; retract)
open import NuConeSections using (axes; section; projects; entry)
open import NuConeVariation using (same)
import ProductLift
open IsGroupHom

module Split {K G V : Group₀} (comm : Comm G) (f : GroupHom K G) (p : GroupHom G V)
    (s : GroupHom V G) (r : (x : fst V) → fst p (fst s x) ≡ x)
    (at-G : (x : fst G) → isInKer p x ≡ isInIm f x) where
  private
    j : GroupHom (imGroup f) G
    j = fst , makeIsGroupHom (λ _ _ → refl)

    opaque
      mono : isInjective j
      mono x q = Σ≡Prop (λ _ → T.squash₁) q

      killed : (i : fst (imGroup f)) → isInKer p (fst i)
      killed i = transport (sym (at-G (fst i))) (snd i)

      covers : (x : fst G) → isInKer p x → isInIm j x
      covers x q = T.∣ (x , transport (at-G x) q) , refl ∣₁

    module Result = ProductLift.Split comm p s j
      (λ x q → sym (r x) ∙ q) mono killed covers (λ x → T.∣ fst p x , r (fst p x) ∣₁)

  chart : GroupEquiv (DirProd V (imGroup f)) G
  chart = Result.chart

  quotient : GroupEquiv (DirProd V (K / kerNormalSubgroup f)) G
  quotient = compGroupEquiv (GroupEquivDirProd idGroupEquiv
    (invGroupEquiv (GroupIso→GroupEquiv (isoThm1 f)))) chart

  opaque
    projection : (x : fst V) (i : fst (imGroup f)) → fst p (fst (fst chart) (x , i)) ≡ x
    projection x i = pres· (snd p) (fst s x) (fst i)
      ∙ cong₂ (GroupStr._·_ (snd V)) (r x) (killed i) ∙ GroupStr.·IdR (snd V) x

open Split (π'-comm 26 {A = Cν}) bottom top include retract kernel public
