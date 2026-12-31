{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality #-}
module CrowdedBoundary where

-- K → G → H is exact. If fewer than |G| labels would be
-- available with one fewer element in the kernel, then every
-- map onto that kernel from a sufficiently small group is monic.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq)
open import Cubical.Data.Nat.Base using (ℕ; suc; _·_)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Fin.Base using (Fin)
open import Cubical.Data.Fin.Properties using (pigeonhole; discreteFin)
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no; Discrete)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (idGroupHom)
open import Cubical.Algebra.Group.Subgroup using (kerGroup≡)
open import StemThree.FiniteFamilyBound using (Bound; ImageBound; source-bound)
open import StemThree.BoundTransfers using (fin-bound; equivalence-bound)
open import StemThree.GroupImageBound using (extension; kernel-read)
open import FiniteKernelLift using (Family)
import FiniteQuotientFamily
import BoundaryInjection
open IsGroupHom

private
  decide : {m : ℕ} {Y : Type₀} → Fin m ≃ Y → Discrete Y
  decide {m} e x y with discreteFin {m} (invEq e x) (invEq e y)
  ... | yes p = yes (sym (secEq e x) ∙ cong (fst e) p ∙ secEq e y)
  ... | no f = no (λ p → f (cong (invEq e) p))

module FromImage {G H : Group₀} (q : GroupHom G H)
  {r m : ℕ} (a : Fin r ≃ fst G) (test : Discrete (fst H))
  (small-image : ImageBound m (fst q)) where
  private
    module A = GroupStr (snd G)
    module B = GroupStr (snd H)
    retract : fst G → Ker q
    retract x with test (fst q x) B.1g
    ... | yes p = x , p
    ... | no _ = A.1g , pres1 (snd q)
    fixed : (x : Ker q) → retract (fst x) ≡ x
    fixed (x , t) with test (fst q x) B.1g
    ... | yes p = kerGroup≡ q refl
    ... | no f = Empty.rec (f t)
    compare : (x y : Ker q) → Dec (x ≡ y)
    compare x y with decide a (fst x) (fst y)
    ... | yes p = yes (kerGroup≡ q p)
    ... | no f = no (λ p → f (cong fst p))
    module Search = FiniteQuotientFamily.Search r (λ i → retract (fst a i))
      (λ x → T.∣ invEq a (fst x) , cong retract (secEq a (fst x)) ∙ fixed x ∣₁)
      (λ i j → compare (retract (fst a i)) (retract (fst a j)))

    abstract
      large : (n : ℕ) → m · n < r → ¬ Bound n (Ker q)
      large n p c = T.rec Empty.isProp⊥ (λ { (v , t) →
        let i , j , diff , e = pigeonhole {m = m · n} {n = r} p v
        in diff (sym (retEq a i) ∙ cong (invEq a) (t i j e) ∙ retEq a j) })
        (extension idGroupHom q {m = m} {n = n}
          small-image
          (source-bound (kernel-read idGroupHom q) c) r (fst a))

  witnesses : (n : ℕ) → m · n < r → Family (suc n) (Ker q)
  witnesses n p = Search.family n (large n p)

  abstract
    injective : {K : Group₀} (d : GroupHom K G)
      → ((x : fst G) → isInKer q x → isInIm d x)
      → (n : ℕ) → m · n < r → Bound (suc n) (fst K) → isInjective d
    injective d exact n p small = BoundaryInjection.At.injective d small
      (λ i → fst (fst v i)) (λ {i} {j} e → snd v {i} {j} (kerGroup≡ q e))
      (λ i → exact _ (snd (fst v i)))
      where
      v : Family (suc n) (Ker q)
      v = witnesses n p

-- A finite codomain gives both hypotheses for free.
module At {G H : Group₀} (q : GroupHom G H)
  {r m : ℕ} (a : Fin r ≃ fst G) (b : Fin m ≃ fst H) where
  open FromImage q {m = m} a (decide b)
    (λ l f → equivalence-bound b (fin-bound m) l (λ i → fst q (f i))) public
