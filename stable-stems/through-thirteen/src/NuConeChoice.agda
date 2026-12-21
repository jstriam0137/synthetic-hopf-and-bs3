{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NuConeChoice where

-- The induced homomorphism, unlike its geometric representatives,
-- needs no choice of an extension or a nullhomotopy. The resulting
-- splitting is an actual equivalence of groups.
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
open import NuConeLift using (Choice; suspend; possible; map; on-map)
open import NuConeSections using (axes; section; projects; entry)
open import NuConeVariation using (same)
import ProductLift
open IsGroupHom

module Select {I : Type₀} {A B : Group₀}
  (exists : T.∥ I ∥₁) (h : I → GroupHom A B) (p : GroupHom B A)
  (at : (i : I) (x : fst A) → fst p (fst (h i) x) ≡ x)
  (agree : (i j : I) (x : fst A) → fst (h i) x ≡ fst (h j) x) where
  private
    module X = GroupStr (snd B)
    module V = GroupStr (snd A)
    read : fst A → T.∥ I ∥₁ → fst B
    read x = T.rec→Set X.is-set (λ i → fst (h i) x) (λ i j → agree i j x)

    value : fst A → fst B
    value x = read x exists

    opaque
      computes : (i : I) (x : fst A) → value x ≡ fst (h i) x
      computes i x = cong (read x) (T.squash₁ exists T.∣ i ∣₁)

      hom : IsGroupHom (snd A) value (snd B)
      hom = makeIsGroupHom λ x y → T.rec (X.is-set _ _) (λ i →
        computes i _ ∙ pres· (snd (h i)) x y
          ∙ cong₂ X._·_ (sym (computes i x)) (sym (computes i y))) exists

  include : GroupHom A B
  include = value , hom

  opaque
    retract : (x : fst A) → fst p (fst include x) ≡ x
    retract x = T.rec (V.is-set _ _) (λ i → cong (fst p) (computes i x) ∙ at i x) exists

private
  module X = GroupStr (snd Cone)
  opaque
    unique : (c d : Choice) (x : fst H) → fst (entry c) x ≡ fst (entry d) x
    unique c d = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong (fst (π'∘∙Hom 27 (map c))) (on-map 19 8 g) ∙ same c d g
        ∙ cong (fst (π'∘∙Hom 27 (map d))) (sym (on-map 19 8 g))

    equal : (c d : Choice) (x : fst Nine) → fst (section c) x ≡ fst (section d) x
    equal c d x = unique c d (invEq (fst axes) x)

open Select possible section top projects equal public
