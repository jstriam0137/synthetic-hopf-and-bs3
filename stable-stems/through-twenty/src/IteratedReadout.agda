{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module IteratedReadout where

-- Use a pointed map into a loop space as a detector. Postcomposition
-- commutes with adjunction, and each suspension unit contributes one
-- ordinary suspension to the value on homotopy groups.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneousPath; →∙Homogeneous≡)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat.Base using (ℕ; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (Susp∙; toSuspPointed; north; south; merid)
open import Cubical.HITs.SetTruncation as S using (∣_∣₂)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘)
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; bot□; botᵣ)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; GroupHom; isInjective)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; invGroupIso; GroupIso→GroupHom)
import AdditiveAdjunction
open IsGroupHom

module J = AdditiveAdjunction.On.At
up : (X : Pointed₀) (n : ℕ) → GroupHom (π'Gr n (Ω X)) (π'Gr (suc n) X)
up X n = GroupIso→GroupHom (invGroupIso (J.adj X n))

module At {A B : Pointed₀} (f : A →∙ B) (n : ℕ) where
  private
    module X = J A n
    module Y = J B n
    post = π'∘∙Hom (suc n) f
    loop = π'∘∙Hom n (Ω→ f)

    abstract
      down : (u : π' (suc (suc n)) A) →
        Iso.fun (fst Y.adj) (fst post u) ≡ fst loop (Iso.fun (fst X.adj) u)
      down = S.elim (λ _ → S.isSetPathImplicit) λ u →
        cong ∣_∣₂ (→∙Homogeneous≡ (isHomogeneousPath _ _)
          (funExt λ x → Ω→∘ f u (fst (toSuspPointed (S₊∙ (suc n))) x)))

  abstract
    natural : (x : fst (π'Gr n (Ω A))) →
      fst (up B n) (fst loop x) ≡ fst post (fst (up A n) x)
    natural x = cong (fst (up B n)) (cong (fst loop) (sym (Iso.sec (fst X.adj) x))
      ∙ sym (down (fst (up A n) x))) ∙ Iso.ret (fst Y.adj) _

module Unit (A : Pointed₀) (n : ℕ) where
  B = Susp∙ (typ A)
  u = π'∘∙Hom n (toSuspPointed A)
  E = suspMapπ'Hom {A = A} n

  abstract
    bot : (x : fst (π'Gr n (Ω B))) →
      fst (up B n) x ≡ S.map (botᵣ {A = A} (suc n)) x
    bot = S.elim (λ _ → S.isSetPathImplicit) λ f → cong ∣_∣₂
      (ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , refl))

    formula : (x : fst (π'Gr n A)) → fst (up B n) (fst u x) ≡ fst E x
    formula = S.elim (λ _ → S.isSetPathImplicit) λ g →
      bot (fst u ∣ g ∣₂) ∙ cong ∣_∣₂ (sym (bot□ n g))

Ω² Ω³ Ω⁴ : Pointed₀ → Pointed₀
Ω² A = Ω (Ω A)
Ω³ A = Ω (Ω² A)
Ω⁴ A = Ω (Ω³ A)

up² : (X : Pointed₀) (n : ℕ) → GroupHom (π'Gr n (Ω² X)) (π'Gr (suc (suc n)) X)
up² X n = compGroupHom (up (Ω X) n) (up X (suc n))
up³ : (X : Pointed₀) (n : ℕ) → GroupHom (π'Gr n (Ω³ X)) (π'Gr (suc (suc (suc n))) X)
up³ X n = compGroupHom (up (Ω² X) n) (up² X (suc n))
up⁴ : (X : Pointed₀) (n : ℕ) → GroupHom (π'Gr n (Ω⁴ X)) (π'Gr (suc (suc (suc (suc n)))) X)
up⁴ X n = compGroupHom (up (Ω³ X) n) (up³ X (suc n))

abstract
  inject : (X : Pointed₀) (n : ℕ) → isInjective (up X n)
  inject X n x p = isoFunInjective (fst (invGroupIso (J.adj X n))) x _ (p ∙ sym (pres1 (snd (up X n))))

  inject³ : (X : Pointed₀) (n : ℕ) → isInjective (up³ X n)
  inject³ X n x p = inject (Ω² X) n _ (inject (Ω X) (suc n) _ (inject X (suc (suc n)) _ p))

  inject⁴ : (X : Pointed₀) (n : ℕ) → isInjective (up⁴ X n)
  inject⁴ X n x p = inject (Ω³ X) n _ (inject³ X (suc n) _ p)

module Once {A B : Pointed₀} (f : Susp∙ (typ A) →∙ B) where
  read = Ω→ f ∘∙ toSuspPointed A
  module In (n : ℕ) where
    post = π'∘∙Hom (suc n) f
    abstract
      formula : (x : fst (π'Gr n A)) →
        fst (up B n) (fst (π'∘∙Hom n read) x) ≡ fst post (fst (Unit.E A n) x)
      formula x = cong (fst (up B n)) (assoc x)
        ∙ At.natural f n (fst (Unit.u A n) x)
        ∙ cong (fst post) (Unit.formula A n x)
        where
        assoc : (t : fst (π'Gr n A)) → fst (π'∘∙Hom n read) t ≡
          fst (π'∘∙Hom n (Ω→ f)) (fst (Unit.u A n) t)
        assoc = S.elim (λ _ → S.isSetPathImplicit) λ g → cong ∣_∣₂ (∘∙-assoc _ _ g)

module Twice (A : Pointed₀) {B : Pointed₀} (f : Susp∙ (typ (Susp∙ (typ A))) →∙ B) where
  module L = Once {A = Susp∙ (typ A)} f
  module K = Once {A = A} L.read
  read = K.read
  module In (n : ℕ) where
    E = compGroupHom (Unit.E A n) (Unit.E (Susp∙ (typ A)) (suc n))
    result = compGroupHom E (π'∘∙Hom (suc (suc n)) f)
    abstract
      formula : (x : fst (π'Gr n A)) →
        fst (up² B n) (fst (π'∘∙Hom n read) x) ≡ fst result x
      formula x = cong (fst (up B (suc n))) (K.In.formula n x)
        ∙ L.In.formula (suc n) (fst (Unit.E A n) x)

  abstract
    loops : (n : ℕ) (x : fst (π'Gr n (Ω A))) →
      fst (up³ B n) (fst (π'∘∙Hom n (Ω→ read)) x) ≡
        fst (In.result (suc n)) (fst (up A n) x)
    loops n x = cong (fst (up² B (suc n))) (At.natural read n x)
      ∙ In.formula (suc n) (fst (up A n) x)

    double : (n : ℕ) (x : fst (π'Gr n (Ω² A))) →
      fst (up⁴ B n) (fst (π'∘∙Hom n (Ω→ (Ω→ read))) x) ≡
        fst (In.result (suc (suc n))) (fst (up² A n) x)
    double n x = cong (fst (up³ B (suc n))) (At.natural (Ω→ read) n x)
      ∙ loops (suc n) (fst (up (Ω A) n) x)
