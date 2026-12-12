{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module SphereTwoGysinPullback where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (preCompEquiv)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Transport
open import Cubical.Data.Sigma
open import Cubical.Functions.Embedding using (liftEmbedding; isEmbedding→hasPropFibers)
import Cubical.Functions.Fibration as Fib
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.HITs.Susp using (congSuspIso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Gysin using (module Gysin)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Morphisms

module At (B : Pointed (ℓ-suc ℓ-zero)) (A : Type₀) (i : A → typ B)
  (spherical : fiber i (pt B) ≃ S₊ 2)
  (paths : (b d : typ B) → ST.∥ b ≡ d ∥₂)
  (H¹ : isContr (coHom 1 (typ B))) (H² : isContr (coHom 2 (typ B))) where

  private
    up = Lift {ℓ = ℓ-zero} (ℓ-suc ℓ-zero)
    small : (b : typ B) → fiber up (fiber i b)
    small b = ST.rec (isProp→isSet (isEmbedding→hasPropFibers (liftEmbedding _ _) _))
      (λ p → subst (λ b → fiber up (fiber i b)) p
        (S₊ 2 , ua (compEquiv (invEquiv LiftEquiv) (invEquiv spherical)))) (paths (pt B) b)

    P : typ B → Type₀
    P b = small b .fst
    fiber-chart : (b : typ B) → P b ≃ fiber i b
    fiber-chart b = compEquiv LiftEquiv (pathToEquiv (small b .snd))
    module G = Gysin B P paths 3
      (congSuspIso (equivToIso (compEquiv (fiber-chart (pt B)) spherical))) refl

    total : A ≃ G.E'
    total = compEquiv (Fib.totalEquiv i) (Σ-cong-equiv-snd (λ b → invEquiv (fiber-chart b)))

    abstract
      projection-equiv : isEquiv (fst (G.p-hom 4))
      projection-equiv = BijectionIsoToGroupEquiv bij .fst .snd
        where
        bij : BijectionIso (coHomGr 4 (typ B)) (coHomGr 4 G.E')
        BijectionIso.fun bij = G.p-hom 4
        BijectionIso.inj bij x null = PT.rec (ST.squash₂ _ _)
          (λ { (v , p) → sym p ∙ cong (fst (G.⌣-hom 1)) (isContr→isProp H¹ v (0ₕ 1))
            ∙ IsGroupHom.pres1 (snd (G.⌣-hom 1)) }) (G.Ker-p⊂Im-⌣e 1 x null)
        BijectionIso.surj bij y = G.KerSusp∘ϕ⊂Im-p 1 y (isContr→isProp H² _ _)

    precomp : coHom 4 G.E' ≃ coHom 4 A
    precomp = isoToEquiv (ST.setTruncIso (equivToIso (preCompEquiv total)))

    calculation : (λ z → precomp .fst (G.p-hom 4 .fst z)) ≡ coHomMorph 4 i .fst
    calculation = funExt (ST.elim (λ _ → ST.isSetPathImplicit) (λ f → refl))

  pullback : GroupEquiv (coHomGr 4 (typ B)) (coHomGr 4 A)
  pullback .fst .fst = coHomMorph 4 i .fst
  pullback .fst .snd = subst isEquiv calculation
    (compEquiv (G.p-hom 4 .fst , projection-equiv) precomp .snd)
  pullback .snd = coHomMorph 4 i .snd
