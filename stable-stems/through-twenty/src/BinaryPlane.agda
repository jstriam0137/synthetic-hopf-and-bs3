{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module BinaryPlane where

-- A line of involutions in the kernel of h and a second involution
-- lifting its nonzero image span the whole chosen torsion subgroup.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Fin.Base using (fone; fzero)
open import Cubical.Data.Sigma using (≡-×)
open import Cubical.Data.Sum.Base as Sum using (_⊎_)
open import Cubical.Relation.Nullary.Base using (¬_)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; idGroupEquiv; GroupEquiv→GroupHom)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_)
open import StemSeven.TorsionTransfer using (Comm; module Torsion)
open import StemSeven.Cyclic120 using (module Chart)
open import ThreeByThree using (send; Period)
open import KleinKernel using (Klein; module Split)
open IsGroupHom

private
  module Bit = Chart 1 (ℤGroup/ 2) idGroupEquiv
  plane : (v : fst Klein) → Period 2 Klein v
  plane (i , j) = ≡-× (Bit.period i) (Bit.period j)

module At {G J : Group₀} (c : Comm G) (h : GroupHom G J) (u v : fst G)
  (pu : Period 2 G u) (pv : Period 2 G v)
  (nz : ¬ (u ≡ GroupStr.1g (snd G))) (live : ¬ isInKer h v) (zero : isInKer h u)
  (k : ℕ) (ku : Period k G u) (kv : Period k G v)
  (inner : (x : fst G) → Period k G x → isInKer h x →
    T.∥ (x ≡ GroupStr.1g (snd G)) ⊎ (x ≡ u) ∥₁)
  (outer : (x : fst G) → Period k G x → T.∥ isInKer h x ⊎ (fst h x ≡ fst h v) ∥₁)
  where
  module P = Torsion G c k
  private
    module A = GroupStr (snd G)
    pair : GroupHom G (DirProd J G)
    fst pair x = fst h x , fst P.scale x
    snd pair = makeIsGroupHom λ x y → ≡-× (pres· (snd h) x y) (pres· (snd P.scale) x y)

    module K = Split c pair P.scale u v pu pv nz (λ p → live (cong fst p)) (≡-× zero ku)
      ku kv (λ x p → inner x (cong snd p) (cong fst p))
      (λ x p → T.map (Sum.map (λ q → ≡-× q p) (λ q → ≡-× q (p ∙ sym kv))) (outer x p))

  chart : GroupEquiv Klein P.group
  chart = K.kernel

  abstract
    first : fst (fst (fst chart) (fone , fzero)) ≡ u
    first = A.·IdR _ ∙ A.·IdR u

    second : fst (fst (fst chart) (fzero , fone)) ≡ v
    second = A.·IdL _ ∙ A.·IdR v

    exponent : (x : fst G) → Period k G x → Period 2 G x
    exponent x p = cong fst (subst (Period 2 P.group) (secEq (fst chart) (x , p))
      (send {n = 2} (GroupEquiv→GroupHom chart) _ (plane (invEq (fst chart) (x , p)))))
