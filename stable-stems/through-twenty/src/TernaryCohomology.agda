{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module TernaryCohomology where

-- A cohomology group which is naturally one copy of the coefficients.
-- A map between two such groups is invertible as soon as it is
-- nonconstant with coefficients in ℤ/3.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoToIsEquiv; iso)
open import Cubical.Data.Nat using (ℕ; zero)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as T
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Algebra.AbGroup.Base using (AbGroup; AbGroupHom; AbGroup→Group)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (inducedFun-EM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤAbGroup/_)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
open import StemThree.CyclicPower using (module Generated)
open import LoopDetection using (Killed)
import Cubical.Data.Empty
import StemThree.TwoPrimaryReadout
open import Cubical.Data.Fin.Base using (Fin)

Ab = AbGroup ℓ-zero
Small : Ab → Type₀
Small A = Killed 3 (AbGroup→Group A)
C = ℤAbGroup/ 3

H : Type₀ → ℕ → Ab → Type₀
H X n A = S.∥ (X → EM A n) ∥₂

post : {X : Type₀} {n : ℕ} {A B : Ab} → AbGroupHom A B → H X n A → H X n B
post {n = n} f = S.map (inducedFun-EM f n ∘_)

pull : {X Y : Type₀} {n : ℕ} {A : Ab} → (X → Y) → H Y n A → H X n A
pull f = S.map (_∘ f)

Quiet : Type₀ → ℕ → Type₁
Quiet X n = (A : Ab) → Small A → isContr (H X n A)

Bij : {X Y : Type₀} → (X → Y) → ℕ → Type₁
Bij f n = (A : Ab) → Small A → isEquiv (pull {n = n} {A} f)

record Line (X : Type₀) (n : ℕ) : Type₁ where
  field
    read : (A : Ab) → Small A → fst A ≃ H X n A
    law : {A B : Ab} (a : Small A) (b : Small B) (f : AbGroupHom A B) (x : fst A) →
      post {X} {n} f (fst (read A a) x) ≡ fst (read B b) (fst f x)
open Line public

private
  abstract
    three : Small C
    three (0 , _) = refl
    three (1 , _) = refl
    three (2 , _) = refl
    three (3 , ())

    scalar : (A : Ab) → Small A → (j : Fin 3) → ¬ (j ≡ (0 , tt)) →
      isEquiv (λ (x : fst A) → pos (fst j) ℤ[ AbGroup→Group A ]· x)
    scalar A a (0 , p) live = Cubical.Data.Empty.rec (live refl)
    scalar A a (1 , p) live = subst isEquiv (sym (funExt G.·IdR)) (snd (idEquiv (fst A)))
      where module G = GroupStr (snd (AbGroup→Group A))
    scalar A a (2 , p) live = isoToIsEquiv (iso d d twice twice)
      where
      B : Cubical.Algebra.Group.Base.Group₀
      B = AbGroup→Group A
      module G = GroupStr (snd B)
      d : fst A → fst A
      d = λ x → pos 2 ℤ[ B ]· x
      twice : (x : fst A) → d (d x) ≡ x
      twice x = sym (StemThree.TwoPrimaryReadout.multiply B x 2 2) ∙ cong (x G.·_) (a x) ∙ G.·IdR x
    scalar A a (3 , ())

    commute : {X Y : Type₀} {n : ℕ} {A B : Ab} (f : X → Y) (g : AbGroupHom A B) (x : H Y n A) →
      pull {n = n} {B} f (post {Y} {n} g x) ≡ post {X} {n} g (pull {n = n} {A} f x)
    commute f g = S.elim (λ _ → S.isSetPathImplicit) λ _ → refl

module Test {X Y : Type₀} {n : ℕ} (f : X → Y) (r : Line X n) (s : Line Y n) where
  private
    h : (A : Ab) → Small A → fst A → fst A
    h A a x = invEq (read r A a) (pull {n = n} {A} f (fst (read s A a) x))
    j : Fin 3
    j = h C three (1 , tt)

    abstract
      formula : (A : Ab) (a : Small A) (x : fst A) → h A a x ≡ pos (fst j) ℤ[ AbGroup→Group A ]· x
      formula A a x = cong (invEq t) (cong (pull {n = n} {A} f) (sym (cong (fst (read s A a))
          (GroupStr.·IdR (snd (AbGroup→Group A)) x)) ∙ sym (law s three a u (1 , tt))) ∙ commute {n = n} f u _
        ∙ cong (post {X} {n} u) (sym (secEq (read r C three) _)) ∙ law r three a u j) ∙ retEq t _
        where
        u : AbGroupHom C A
        u = Generated.hom (AbGroup→Group A) x 2 (a x)
        t : fst A ≃ H X n A
        t = read r A a

      nonzero : (p q : H Y n C) → ¬ (pull {n = n} {C} f p ≡ pull {n = n} {C} f q) →
        ¬ (j ≡ (0 , tt))
      nonzero p q live e = live (same p ∙ sym (same q))
        where
        t : Fin 3 ≃ H X n C
        t = read r C three
        u : Fin 3 ≃ H Y n C
        u = read s C three
        same : (v : H Y n C) → pull {n = n} {C} f v ≡ fst t (0 , tt)
        same v = sym (secEq t _) ∙ cong (fst t) (cong (invEq t ∘ pull {n = n} {C} f) (sym (secEq u v))
          ∙ formula C three (invEq u v) ∙ cong (λ z → pos (fst z) ℤ[ AbGroup→Group C ]· invEq u v) e)

  abstract
    enough : (p q : H Y n C) → ¬ (pull {n = n} {C} f p ≡ pull {n = n} {C} f q) → Bij f n
    enough p q live A a = rCancelIsEquiv (pull {n = n} {A} f) (fst (read s A a))
      (lCancelIsEquiv (invEq (read r A a)) _ (subst isEquiv (sym (funExt (formula A a)))
        (scalar A a j (nonzero p q live))) (snd (invEquiv (read r A a)))) (snd (read s A a))
