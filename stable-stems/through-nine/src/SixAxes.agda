{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixAxes where

-- Geometric coordinates on π₁₄(S⁶). The James projection determines
-- the order-24 coordinate. To distinguish the two possible lifts,
-- use the first coordinate detecting the suspended bottom class
-- in the marked basis of π₁₇(S⁹).
open import Cubical.Foundations.Prelude hiding (Cube)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv using (invEq; secEq; isEquiv; isPropIsEquiv)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Functions.Embedding using (_↪_; injEmbedding; isEmbedding→Inj)
open import Cubical.Functions.Surjection using (isEmbedding×isSurjection→isEquiv)
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Fin.Base using (Fin; fzero≠fone)
open import Cubical.Data.Fin.Properties using (discreteFin; Iso-Fin×Fin-Fin·)
open import Cubical.Data.Sum.Base as Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (≡-×)
import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Algebra.Group.Base using (Group₀; GroupStr)
open import Cubical.Algebra.Group.DirProd using (DirProd)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; GroupEquiv; isMono; isInKer; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom; invGroupEquiv;
  isInjective→isMono; compGroupHom; GroupEquiv→GroupHom)
open import StemThree.FiniteFamilyBound using (Bound)
open import StemThree.BoundExhaustion using (exhausts)
open import StableStems.Third using (third-stem)
open import SixDescent using (G; H; p; i; module R)
import StemEightBound as B
open B using (A₅; A₆; A₉; E₅; E₆; E₇; E₈; C₂; Cube)
open import LowClassification using (bound; thirteen-five)
open import EighthClassification using (seventeen-nine)

C₂₄ = ℤGroup/ 24
D = DirProd C₂₄ C₂

private
  module A = GroupStr (snd A₆)
  module C = GroupStr (snd Cube)
  module F = GroupStr (snd C₂)
  open IsGroupHom

  stage : GroupEquiv G A₆
  stage = R.equivalence (0 , refl)

  e : GroupEquiv C₂₄ H
  e = third-stem 5

james : GroupHom A₆ H
james = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv stage)) p

project : GroupHom A₆ C₂₄
project = compGroupHom james (GroupEquiv→GroupHom (invGroupEquiv e))

suspended : fst A₆
suspended = fst E₅ (fst (fst thirteen-five) (1 , tt))

threefold : GroupHom A₆ A₉
threefold = compGroupHom E₆ (compGroupHom E₇ E₈)

read : GroupHom A₆ Cube
read = compGroupHom threefold (GroupEquiv→GroupHom (invGroupEquiv seventeen-nine))

private
  abstract
    survives : ¬ (fst read suspended ≡ C.1g)
    survives r = B.FromThree.survives bound
      (sym (secEq (fst seventeen-nine) (fst threefold suspended))
        ∙ cong (fst (fst seventeen-nine)) r ∙ pres1 (snd seventeen-nine))

    -- James exactness puts the kernel in the image of E₅.
    kernel : (x : fst A₆) → isInKer project x → T.∥ (x ≡ A.1g) ⊎ (x ≡ suspended) ∥₁
    kernel x q = T.map (λ { (v , t) → cases (invEq (fst thirteen-five) v)
      (sym (secEq (fst stage) x) ∙ cong (fst (fst stage)) (sym t)
       ∙ R.realize-bottom v ∙ cong (fst E₅) (sym (secEq (fst thirteen-five) v))) })
      (R.exact (0 , refl) (invEq (fst stage) x)
        (sym (secEq (fst e) (fst james x)) ∙ cong (fst (fst e)) q ∙ pres1 (snd e)))
      where
      P : fst C₂ → Type₀
      P b = x ≡ fst E₅ (fst (fst thirteen-five) b) → (x ≡ A.1g) ⊎ (x ≡ suspended)
      cases : (b : fst C₂) → P b
      cases = ℤ/2-elim {A = P}
        (λ t → inl (t ∙ cong (fst E₅) (pres1 (snd thirteen-five)) ∙ pres1 (snd E₅))) inr

  -- As in LargeFamily, choose the first nonzero bit. This order
  -- uses the Whitehead square, the Toda lift and the composite lift.
  detect : (v : fst Cube) → ¬ (v ≡ C.1g) →
    Σ[ d ∈ GroupHom Cube C₂ ] ¬ (fst d v ≡ F.1g)
  detect (a , b , c) nz with discreteFin {2} a F.1g
  ... | no u = (fst , makeIsGroupHom (λ _ _ → refl)) , u
  ... | yes p₁ with discreteFin {2} b F.1g
  ...   | no u = (fst ∘ snd , makeIsGroupHom (λ _ _ → refl)) , u
  ...   | yes p₂ = (snd ∘ snd , makeIsGroupHom (λ _ _ → refl)) ,
    λ r → nz (≡-× p₁ (≡-× p₂ r))

  small : Bound 48 (fst D)
  small _ g = T.∣ Iso.fun chart ∘ g , (λ i j q → sym (Iso.ret chart (g i))
    ∙ cong (Iso.inv chart) q ∙ Iso.ret chart (g j)) ∣₁
    where chart = Iso-Fin×Fin-Fin· {24} {2}

-- Keep the finite choice of a bit independent of the construction of
-- the homotopy classes. This also avoids reducing their representatives.
module Chart {X : Group₀} (many : T.∥ Fin 48 ↪ fst X ∥₁)
  (proj : GroupHom X C₂₄) (h : GroupHom X Cube) (z : fst X)
  (nz : ¬ (fst h z ≡ C.1g))
  (ker : (x : fst X) → isInKer proj x → T.∥ (x ≡ GroupStr.1g (snd X)) ⊎ (x ≡ z) ∥₁) where
  private
    module U = GroupStr (snd X)
    test = detect (fst h z) nz

  bit : GroupHom X C₂
  bit = compGroupHom h (fst test)

  coordinates : GroupHom X D
  fst coordinates x = fst proj x , fst bit x
  snd coordinates = makeIsGroupHom λ x y → ≡-× (pres· (snd proj) x y) (pres· (snd bit) x y)

  private
    abstract
      mono : isMono coordinates
      mono = isInjective→isMono coordinates λ x r → T.rec (U.is-set _ _)
        (Sum.rec (λ t → t) (λ t → Empty.rec (snd test (cong (fst bit) (sym t) ∙ cong snd r))))
        (ker x (cong fst r))

      complete : isEquiv (fst coordinates)
      complete = T.rec (isPropIsEquiv _) enough many
        where
        enough : (Fin 48 ↪ fst X) → isEquiv (fst coordinates)
        enough (g , emb) = isEmbedding×isSurjection→isEquiv
          (injEmbedding (GroupStr.is-set (snd D)) mono , λ u →
            T.map (λ { (j , r) → g j , r }) (exhausts small (fst coordinates ∘ g)
              (λ {j} {k} r → isEmbedding→Inj emb j k (mono {g j} {g k} r)) u))

  fourteen-six : GroupEquiv D X
  fourteen-six = invGroupEquiv ((fst coordinates , complete) , snd coordinates)

  abstract
    computes : (u : fst D) → fst coordinates (fst (fst fourteen-six) u) ≡ u
    computes = secEq (fst coordinates , complete)

    first-bit : fst bit (fst (fst fourteen-six) ((1 , tt) , (0 , tt))) ≡ (0 , tt)
    first-bit = cong snd (computes ((1 , tt) , (0 , tt)))

    second : fst (fst fourteen-six) ((0 , tt) , (1 , tt)) ≡ z
    second = T.rec (U.is-set _ _)
      (Sum.rec (λ t → Empty.rec (fzero≠fone {k = 0}
        (sym (pres1 (snd bit)) ∙ cong (fst bit) (sym t) ∙ cong snd (computes u)))) (λ t → t))
      (ker (fst (fst fourteen-six) u) (cong fst (computes u)))
      where
      u : fst D
      u = (0 , tt) , (1 , tt)

module Axes = Chart B.Six.lower project read suspended survives kernel
open Axes public using (bit; coordinates; computes; fourteen-six; first-bit; second)

abstract
  james-value : (u : fst D) → fst james (fst (fst fourteen-six) u) ≡ fst (fst e) (fst u)
  james-value u = sym (secEq (fst e) (fst james (fst (fst fourteen-six) u)))
    ∙ cong (fst (fst e)) (cong fst (computes u))

  first : fst james (fst (fst fourteen-six) ((1 , tt) , (0 , tt))) ≡ fst (fst (third-stem 5)) (1 , tt)
  first = james-value ((1 , tt) , (0 , tt))
