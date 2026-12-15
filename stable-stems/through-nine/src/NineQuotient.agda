{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module NineQuotient where

module Complement where
  -- A kernel of size at most two with a point over the nonzero bit
  -- meets every coset of the complementary factor exactly once.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Equiv using (invEq; secEq; retEq)
  open import Cubical.Data.Nat.Base using (suc)
  open import Cubical.Data.Fin.Base using (Fin; fzero; fone; flast; fzero≠fone)
  open import Cubical.Data.Sigma using (≡-×)
  open import Cubical.Data.Sum.Base using (_⊎_; inl; inr)
  open import Cubical.Data.Unit using (tt)
  import Cubical.Data.Empty as Empty
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
  open import Cubical.Algebra.Group.DirProd using (DirProd)
  open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
  open import Cubical.Algebra.Group.Morphisms
    using (GroupHom; GroupEquiv; IsGroupHom; isInIm; isInKer; isInjective; isSurjective; bijIso)
  open import Cubical.Algebra.Group.MorphismProperties
    using (GroupEquiv→GroupHom; makeIsGroupHom; compGroupHom; BijectionIsoToGroupEquiv)
  open import Cubical.Algebra.Group.Subgroup using (kerGroup)
  open import StemThree.FiniteFamilyBound using (Bound; Labels)
  open import StemSeven.JamesDescent using (module Tiny)

  private
    C₂ = ℤGroup/ 2
    module C = GroupStr (snd C₂)
    open IsGroupHom
    one : fst C₂
    one = 1 , tt

  module Split (P A D : Group₀) (e : GroupEquiv (DirProd C₂ P) A)
    (p : GroupHom A D) (onto : isSurjective p) (b : Bound 2 (fst (kerGroup p)))
    (w : fst A) (kill : isInKer p w) (odd : fst (invEq (fst e) w) ≡ one) where
    private
      module G = GroupStr (snd P)
      module D = GroupStr (snd D)
      f = compGroupHom (GroupEquiv→GroupHom e) p

      include : GroupHom P (DirProd C₂ P)
      fst include x = C.1g , x
      snd include = makeIsGroupHom λ x y → ≡-× (sym (C.·IdR C.1g)) refl

      restrict = compGroupHom include f
      tail = snd (invEq (fst e) w)

      abstract
        point : fst (fst e) (one , tail) ≡ w
        point = cong (fst (fst e)) (≡-× (sym odd) refl) ∙ secEq (fst e) w

        move : (x : fst P) → fst f (one , x) ≡ fst restrict (x G.· tail)
        move x = sym (D.·IdR _)
          ∙ cong (fst f (one , x) D.·_) (sym (cong (fst p) point ∙ kill))
          ∙ sym (pres· (snd f) (one , x) (one , tail))

        covers : isSurjective restrict
        covers y = T.rec T.squash₁ (λ { (z , r) → T.map
          (λ { (x , q) → x , q ∙ cong (fst p) (secEq (fst e) z) ∙ r })
          (lift-pair (fst (invEq (fst e) z)) (snd (invEq (fst e) z))) }) (onto y)
          where
          lift-pair : (a : fst C₂) (x : fst P) → isInIm restrict (fst f (a , x))
          lift-pair = ℤ/2-elim {A = λ a → (x : fst P) → isInIm restrict (fst f (a , x))}
            (λ x → T.∣ x , refl ∣₁) (λ x → T.∣ x G.· tail , sym (move x) ∣₁)

        faithful : isInjective restrict
        faithful x k = T.rec (G.is-set _ _) (λ { (l , q) →
          cases (l , q) (Tiny.repeated (l fzero) (l fone) (l flast)) }) (b 3 family)
          where
          family : Fin 3 → fst (kerGroup p)
          family (0 , _) = fst (fst e) (C.1g , G.1g) , pres1 (snd f)
          family (1 , _) = fst (fst e) (C.1g , x) , k
          family (2 , _) = w , kill
          family (suc (suc (suc n)) , q) = Empty.rec q

          opposite : {u : fst P} → fst (fst e) (C.1g , u) ≡ w → Empty.⊥
          opposite {u} q = fzero≠fone (cong fst
            (sym (retEq (fst e) (C.1g , u)) ∙ cong (invEq (fst e)) q) ∙ odd)

          cases : ((l , q) : Labels 2 family) →
            (l fzero ≡ l fone) ⊎ ((l fone ≡ l flast) ⊎ (l fzero ≡ l flast)) → x ≡ G.1g
          cases (l , q) (inl r) = cong snd (sym (retEq (fst e) (C.1g , x))
            ∙ cong (invEq (fst e)) (sym (cong fst (q fzero fone r)))
            ∙ retEq (fst e) (C.1g , G.1g))
          cases (l , q) (inr (inl r)) = Empty.rec (opposite {x} (cong fst (q fone flast r)))
          cases (l , q) (inr (inr r)) = Empty.rec (opposite {G.1g} (cong fst (q fzero flast r)))

    equivalence : GroupEquiv P D
    equivalence = BijectionIsoToGroupEquiv (bijIso restrict faithful covers)

    formula : (x : fst P) → fst (fst equivalence) x ≡ fst p (fst (fst e) (C.1g , x))
    formula x = refl

    odd-formula : (x : fst P) →
      fst p (fst (fst e) (one , x)) ≡ fst (fst equivalence) (x G.· snd (invEq (fst e) w))
    odd-formula = move

-- The two surviving low axes and the Moore class form a basis.
-- This argument only needs the first coordinate of the lost class.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Unit using (tt)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
open import StableStems.Range using (module Stem)
open import MuClassification using (Candidate)
open import SixClassification using (P)
open import HopfCoordinates using (at-nine)
open import NineKernel using (A₉; stable; wη; stable-bound; stable-killed)
open import NineWhitehead using (odd)
import TenImage

private
  module Split (c : Candidate) = Complement.Split P A₉ (Stem.G 9 0)
    (at-nine c) stable TenImage.double-onto stable-bound wη stable-killed (odd c)

at-eleven : Candidate → GroupEquiv P (Stem.G 9 0)
at-eleven = Split.equivalence

abstract
  survived : (c : Candidate) (x : fst P) →
    fst (fst (at-eleven c)) x ≡ fst stable (fst (fst (at-nine c)) ((0 , tt) , x))
  survived = Split.formula

  discarded : (c : Candidate) (x : fst P) →
    fst stable (fst (fst (at-nine c)) ((1 , tt) , x)) ≡
    fst (fst (at-eleven c)) (GroupStr._·_ (snd P)
      x (snd (invEq (fst (at-nine c)) wη)))
  discarded = Split.odd-formula
