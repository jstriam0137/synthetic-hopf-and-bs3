{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module UnstableFibre where

-- For the collapse J₂(S⁴) → S⁸ the adjacent segment at π₁₀
-- is right exact. All classes in π₁₀J₂ already lift from S⁴.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv; invEq; retEq)
open import Cubical.Foundations.GroupoidLaws using (lUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base using (π'Gr; π'Iso; π'∘∙Hom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; invGroupEquiv)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.SquareTests using (onto-B)
open import StemSeven.TwoRims using (four)
import StemSeven.LowerRims as R
import StemSeven.JamesReading as J

F = π'Gr 9 J.Q.fib
A = π'Gr 9 J.stage
U = π'Gr 10 (S₊∙ 5)

δ : GroupHom (π'Gr 10 (S₊∙ 8)) F
δ = J.Q.B→fib 9

forget : GroupHom F A
forget = J.Q.fib→A 9

private
  module M = J.M
  module W = M.InDegree 9

  change : J.stage ≃∙ M.stage
  change = idEquiv _ , snd J.identity

  project : J.Q.fib →∙ J.stage
  project = fst , refl

  include = π'∘∙Hom 9 J.bottom

  abstract
    triangle : J.identity ∘∙ (project ∘∙ J.bottom) ≡ M.bottom
    triangle = ΣPathP (refl ,
      (cong (λ p → cong (fst J.identity) p ∙ snd J.identity) (sym (lUnit refl))
        ∙ sym (lUnit (snd J.identity))))

    origin : (x : fst (π'Gr 9 (S₊∙ 4))) →
      fst (fst (π'Iso 9 change)) (fst forget (fst include x)) ≡ fst (M.Q.A→B 9) x
    origin = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂
      (cong (J.identity ∘∙_) (sym (∘∙-assoc project J.bottom f))
      ∙ sym (∘∙-assoc J.identity (project ∘∙ J.bottom) f)
      ∙ cong (_∘∙ f) triangle)

abstract
  comparison : GroupEquiv A U
  comparison = compGroupEquiv (π'Iso 9 change) (W.equiv (0 , refl))

  realizes : (x : fst (π'Gr 9 (S₊∙ 4))) →
    fst (fst comparison) (fst forget (fst include x)) ≡ fst R.B.E x
  realizes x = cong (fst W.realize) (origin x) ∙ W.realize-bottom x

  onto : isSurjective forget
  onto y = T.map (λ { (x , p) → fst include x ,
    sym (retEq (fst comparison) (fst forget (fst include x)))
      ∙ cong (invEq (fst comparison)) (realizes x ∙ p)
      ∙ retEq (fst comparison) y }) (onto-B four (fst (fst comparison) y))

  chart : GroupEquiv (ℤGroup/ 2) U → GroupEquiv (ℤGroup/ 2) A
  chart e = compGroupEquiv e (invGroupEquiv comparison)

  exact : (x : fst F) → isInKer forget x → isInIm δ x
  exact = J.Q.Ker-fib→A⊂Im-B→fib 9

  zero : (x : fst F) → isInIm δ x → isInKer forget x
  zero = J.Q.Im-B→fib⊂Ker-fib→A 9
