{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
-- Adapted from jstriam0137/synthetic-hopf-and-bs3
-- commit 76aa58c7d00c08356052c5f954afddee2de15074
-- original source: grid/cubical-thom/supplement/HopfResearch/SphericalThom.agda
-- MIT license: see LICENSE in this directory; original notices retained.
-- Changes: namespace/import relocation; original safe elaboration flags retained.
module HopfInvariantOne.Predecessor.SphericalThom where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Unit
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.HITs.Susp
open import Cubical.HITs.Sn
open import Cubical.HITs.Pushout.Base
open import Cubical.HITs.Pushout.Properties
  using (3-span; 3span; 3-span-equiv; spanEquivToPushoutPath)
open import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Truncation.Properties using (setTruncTrunc2Iso)
open import Cubical.Homotopy.Connected
open import Cubical.Algebra.Group
open import Cubical.Algebra.Group.Instances.Int
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (gen∈Im→isEquiv)
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.Properties
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Groups.Connected
open import Cubical.ZCohomology.Groups.Sn
open import Cubical.ZCohomology.RingStructure.CupProduct
import Cubical.ZCohomology.Gysin as Gysin
import HopfInvariantOne.Predecessor.ThomSquare as Square

open PlusBis

-- A choice of integral generators, including their actual cup-square.
record Classes (d : ℕ) (X : Type₀) : Type₀ where
  field
    lower : GroupEquiv ℤGroup (coHomGr d X)
    upper : GroupEquiv ℤGroup (coHomGr (d +' d) X)
    cup-square : (lower .fst .fst (pos 1) ⌣ lower .fst .fst (pos 1))
               ≡ upper .fst .fst (pos 1)

  coefficient : invEq (fst upper) (lower .fst .fst (pos 1) ⌣ lower .fst .fst (pos 1))
              ≡ pos 1
  coefficient = cong (invEq (fst upper)) cup-square ∙ retEq (fst upper) (pos 1)

module SphereFamily (k m : ℕ) (different : ¬ (suc k ≡ m))
  (b₀ : S₊ (suc (suc k))) (P : S₊ (suc (suc k)) → Type₀)
  (chart : P b₀ ≃ S₊ (suc k)) (total : Σ _ P ≃ S₊ (suc m)) where

  private
    d = suc (suc k)
    B : Pointed₀
    B = S₊ d , b₀

    paths : (x y : typ B) → ∥ x ≡ y ∥₂
    paths x y = Iso.inv setTruncTrunc2Iso
      (isConnectedPath 2 (isConnectedSubtr 3 k
        (subst (λ j → isConnected j (typ B)) (+-comm 3 k) (sphereConnected d))) x y .fst)

    oriented : Iso (Susp (P b₀)) (S₊ d)
    oriented = congSuspIso (equivToIso chart)
    module G = Gysin.Gysin B P paths d oriented refl
    module C = Square.Oriented B P G.0-connB d oriented refl G.c G.c-ptd

    integers = GroupIso→GroupEquiv (invGroupIso (H⁰-connected b₀ (G.0-connB b₀)))
    baseGroup = GroupIso→GroupEquiv (invGroupIso (Hⁿ-Sⁿ≅ℤ (suc k)))

    vanishes : isContr (coHom d (Σ _ P))
    vanishes = isOfHLevelRetractFromIso 0
      (compIso (isoType→isoCohom d (equivToIso total) .fst)
               (Hⁿ-Sᵐ≅0 (suc k) m different .fst)) isContrUnit

    eulerEquiv : GroupEquiv (coHomGr 0 (typ B)) (coHomGr d (typ B))
    eulerEquiv .fst .fst = G.⌣-hom 0 .fst
    eulerEquiv .fst .snd = gen∈Im→isEquiv _ integers _ baseGroup
      (baseGroup .fst .fst (pos 1)) (sym (retEq (fst baseGroup) (pos 1))) (G.⌣-hom 0)
      (G.Ker-p⊂Im-⌣e 0 _ (isContr→isProp vanishes _ _))
    eulerEquiv .snd = G.⌣-hom 0 .snd

    thom₀ = compGroupEquiv (G.ϕ 0) (coHomGr≅coHomRedGr _ _)
    thomᵈ = compGroupEquiv (G.ϕ d) (coHomGr≅coHomRedGr _ _)

  eulerGenerator : GroupEquiv ℤGroup (coHomGr d (typ B))
  eulerGenerator = compGroupEquiv integers eulerEquiv

  euler-at-one : eulerGenerator .fst .fst (pos 1) ≡ G.e
  euler-at-one = cong ∣_∣₂ (funExt λ b → rUnitₖ d _)

  projection : S₊ (suc m) → typ B
  projection x = fst (invEq total x)

  attachment : Type₀
  attachment = Pushout (λ _ → tt) projection

  private
    familySpan projectionSpan : 3-span {ℓ-zero} {ℓ-zero} {ℓ-zero}
    familySpan = 3span {A2 = Σ _ P} (λ _ → tt) fst
    projectionSpan = 3span (λ _ → tt) projection

    spans : 3-span-equiv familySpan projectionSpan
    3-span-equiv.e0 spans = idEquiv Unit
    3-span-equiv.e2 spans = total
    3-span-equiv.e4 spans = idEquiv (typ B)
    3-span-equiv.H1 spans _ = refl
    3-span-equiv.H3 spans z = cong fst (retEq total z)

    overTotal : Classes d C.ThomSpace
    Classes.lower overTotal = compGroupEquiv integers thom₀
    Classes.upper overTotal = compGroupEquiv eulerGenerator thomᵈ
    Classes.cup-square overTotal =
      cong₂ _⌣_ C.thom-unit C.thom-unit ∙ C.thom-square
      ∙ cong (C.thom d) (sym euler-at-one)

  attachment-path : C.ThomSpace ≡ attachment
  attachment-path = spanEquivToPushoutPath spans

  classes : Classes d attachment
  classes = subst (Classes d) attachment-path overTotal
