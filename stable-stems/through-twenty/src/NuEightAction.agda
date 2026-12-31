{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module NuEightAction where

-- Vanishing of the composites needed on the two Moore cells.

module Nine where
  -- The unstable relation π₁₀(S⁷) ∘ π₁₈(S¹⁰) = 0 lifts along
  -- simultaneous suspension of the two arguments.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed using (_→∙_)
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Nat using (ℕ; _+_)
  open import Cubical.HITs.Sn.Base using (S₊∙)
  import Cubical.HITs.SetTruncation as T
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
  open import Cubical.Algebra.Group.Morphisms using (GroupHom; isInKer; IsGroupHom)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupEquiv; isSetGroupHom)
  open import StableStems.Range using (module Stem)
  open import SuspensionComposition using (iterate; raise; module Post)
  import EightThree

  abstract
    suspended : (k : ℕ) (g : S₊∙ 10 →∙ S₊∙ 7) (x : fst (Stem.G 8 0)) →
      isInKer (π'∘∙Hom (k + 17) (raise 9 6 k g)) (fst (iterate 17 9 k) x)
    suspended k g x = sym (Post.natural 17 9 6 g k x)
      ∙ cong (fst (iterate 17 6 k)) (EightThree.left g x)
      ∙ IsGroupHom.pres1 (snd (iterate 17 6 k))

  private
    left = compGroupEquiv (Stem.step 3 2) (Stem.step 3 3)
    right = Stem.stabilize 8 2
    after : fst (Stem.G 3 4) → GroupHom (Stem.G 8 2) (π'Gr 19 (S₊∙ 9))
    after = T.rec isSetGroupHom (π'∘∙Hom 19)

    abstract
      both : (x : fst (Stem.G 8 0)) (v : fst (Stem.G 3 2)) →
        isInKer (after (fst (fst left) v)) (fst (fst right) x)
      both x = T.elim (λ _ → T.isSetPathImplicit) λ g → suspended 2 g x

  abstract
    vanishes : (f : S₊∙ 12 →∙ S₊∙ 9) (x : fst (π'Gr 19 (S₊∙ 12))) →
      isInKer (π'∘∙Hom 19 f) x
    vanishes f x = sym (cong₂ (λ z y → fst (after z) y)
      (secEq (fst left) T.∣ f ∣₂) (secEq (fst right) x))
      ∙ both (invEq (fst right) x) (invEq (fst left) T.∣ f ∣₂)

module Seven where
  -- The marked generator is ν₇² because its suspension is ν₈².
  -- Its inner ν-factor annihilates the entire eighth stem.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Pointed using (_→∙_; _∘∙_; ∘∙-assoc; constantPointed≡)
  open import Cubical.Foundations.Equiv using (invEq; secEq)
  open import Cubical.Data.Fin.Base using (Fin; fone)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.HITs.Sn.Base using (S₊∙)
  open import Cubical.HITs.SetTruncation as T using (∣_∣₂)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
  open import StableStems.Range using (module Stem)
  open import SuspensionComposition using (iterate; module Post)
  open import LowProducts using (ν; ν·ν)
  open import UnstableClient using (thirteen-seven)
  import MarkedSixth
  open IsGroupHom

  private
    square = ν 2 ∘∙ ν 5
    up = iterate 12 6 1
    post = π'∘∙Hom 20 (ν 2)
    e = Stem.stabilize 8 3

    abstract
      active : ¬ (∣ square ∣₂ ≡ 1π' 13)
      active p = MarkedSixth.nonzero (sym (ν·ν 0)
        ∙ sym (Post.natural 12 9 6 (ν 2) 1 ∣ ν 5 ∣₂)
        ∙ cong (fst up) p ∙ pres1 (snd up))

      mark : fst (fst thirteen-seven) fone ≡ ∣ square ∣₂
      mark = choose (invEq (fst thirteen-seven) ∣ square ∣₂) (secEq (fst thirteen-seven) _)
        where
        choose : (i : Fin 2) → fst (fst thirteen-seven) i ≡ ∣ square ∣₂ →
          fst (fst thirteen-seven) fone ≡ ∣ square ∣₂
        choose (0 , _) p = Empty.rec (active (sym p ∙ pres1 (snd thirteen-seven)))
        choose (1 , _) p = p
        choose (2 , ())

      inner : (x : fst (Stem.G 8 3)) → isInKer (π'∘∙Hom 20 (ν 5)) x
      inner x = cong (fst (π'∘∙Hom 20 (ν 5))) (sym (secEq (fst e) x))
        ∙ Nine.suspended 3 (ν 2) (invEq (fst e) x)

      composite : (g : S₊∙ 21 →∙ S₊∙ 13) → ∣ square ∘∙ g ∣₂ ≡ 1π' 21
      composite g = cong ∣_∣₂ (∘∙-assoc (ν 2) (ν 5) g) ∙ cong (fst post) (inner ∣ g ∣₂)
        ∙ pres1 (snd post)

      kill : (x : fst (π'Gr 12 (S₊∙ 7))) (g : S₊∙ 21 →∙ S₊∙ 13) →
        T.map (_∘∙ g) x ≡ 1π' 21
      kill x g = cong (T.map (_∘∙ g)) (sym (secEq (fst thirteen-seven) x))
        ∙ cases (invEq (fst thirteen-seven) x)
        where
        cases : (i : Fin 2) → T.map (_∘∙ g) (fst (fst thirteen-seven) i) ≡ 1π' 21
        cases (0 , _) = cong (T.map (_∘∙ g)) (pres1 (snd thirteen-seven))
          ∙ cong ∣_∣₂ (constantPointed≡ _ refl)
        cases (1 , _) = cong (T.map (_∘∙ g)) mark ∙ composite g
        cases (2 , ())

  abstract
    vanishes : (f : S₊∙ 13 →∙ S₊∙ 7) (x : fst (π'Gr 20 (S₊∙ 13))) →
      isInKer (π'∘∙Hom 20 f) x
    vanishes f = T.elim (λ _ → T.isSetPathImplicit) (kill ∣ f ∣₂)
