{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimProductComparison where

-- A four-column test for a 3-local product comparison in the relative
-- James fibre. The unpointed maps are sufficient for this part.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Sn using (S₊; S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.Truncation as Tr
open import Cubical.Homotopy.Connected
open import TernaryCohomology

private module RimCupTest where
  -- A map from the product model passes each nonzero column test.
  -- Testing the secondary generator at a unit multiple is sufficient.
  open import Cubical.Foundations.Function using (_∘_; idfun)
  open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv; iso)
  open import Cubical.HITs.Susp using (north)
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; hLevelEM)
  open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
  open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
  open import Cubical.Foundations.Isomorphism using (isoFunInjective)
  open import Cubical.Data.Sigma using (_×_)
  open import Cubical.Relation.Nullary using (¬_)
  import Cubical.Data.Empty as Empty
  open import Cubical.ZCohomology.GroupStructure using (0ₖ; _+ₖ_)
  open import RimCupRestrictions using (X; Y; K; module At)
  open import TernaryCup using (Coefficients; module Mix; module Sq; distinct; double)
  open Tr using (∣_∣ₕ)

  private
    abstract
      letter : (n : ℕ) (f g : Coefficients (suc n)) → ¬ (f ≡ g) →
        ¬ (S.∣ (λ (z : S₊ (suc n)) → fst f ∣ z ∣ₕ) ∣₂ ≡ S.∣ (λ z → fst g ∣ z ∣ₕ) ∣₂)
      letter n f g u e = T.rec Empty.isProp⊥ (λ p → u (→∙Homogeneous≡ (isHomogeneousEM (suc n))
        (funExt (Tr.elim (λ _ → isOfHLevelPath (3 + n) (hLevelEM C (suc n)) _ _) (funExt⁻ p)))))
        (Iso.fun S.PathIdTrunc₀Iso e)

    module Product {P : Type₀} (U : Type₀) (e : Y → Y) (a : isEquiv (λ (f : Y → U) → f ∘ e)) where
      right : isEquiv (λ (f : P × Y → U) z → f (fst z , e (snd z)))
      right = isoToIsEquiv (iso _ (λ f z → invEq b (λ y → f (fst z , y)) (snd z))
        (λ f → funExt λ z → funExt⁻ (secEq b (λ y → f (fst z , y))) (snd z))
        (λ f → funExt λ z → funExt⁻ (retEq b (λ y → f (fst z , y))) (snd z)))
        where b = (λ (f : Y → U) → f ∘ e) , a
      left : isEquiv (λ (f : Y × P → U) z → f (e (fst z) , snd z))
      left = isoToIsEquiv (iso _ (λ f z → invEq b (λ y → f (y , snd z)) (fst z))
        (λ f → funExt λ z → funExt⁻ (secEq b (λ y → f (y , snd z))) (fst z))
        (λ f → funExt λ z → funExt⁻ (retEq b (λ y → f (y , snd z))) (fst z)))
        where b = (λ (f : Y → U) → f ∘ e) , a

    abstract
      criterion : {D F : Type₀} (j : D → F) (n : ℕ) (r : Line D (suc n)) (s : Line F (suc n))
        {P : Type₀} (m : P → D) (v : F → K (suc n)) (u : P → K (suc n)) (e : P → P) →
        isEquiv (λ (f : P → EM C (suc n)) → f ∘ e) → S.∣ v ∘ j ∘ m ∣₂ ≡ S.∣ u ∘ e ∣₂ →
        ((f g : Coefficients (suc n)) → ¬ (f ≡ g) → ¬ (S.∣ fst f ∘ u ∣₂ ≡ S.∣ fst g ∘ u ∣₂)) →
        Bij j (suc n)
      criterion {F = F} j n r s {P} m v u e good c k A a = T.rec (isPropIsEquiv _)
        (λ { (f , g , t) → Test.enough j r s (mark f) (mark g)
          (λ p → k f g t (isoFunInjective (S.setTruncIso (equivToIso (_ , good))) _ _
            (cong (S.map (fst f ∘_)) (sym c) ∙ cong (pull {n = suc n} {C} m) p
             ∙ cong (S.map (fst g ∘_)) c))) A a }) (distinct n)
        where
        mark : Coefficients (suc n) → H F (suc n) C
        mark f = S.∣ fst f ∘ v ∣₂

  module Along {D F : Type₀} (j : D → F) (a : X → F) (b : Y → F)
    (e : S₊∙ 10 →∙ S₊∙ 10) (aut : (n : ℕ) → isEquiv (λ (f : Y → EM C n) → f ∘ fst e))
    (x : F → K 7) (y : F → K 10)
    (ax : (z : X) → x (a z) ≡ ∣ z ∣ₕ) (by : (z : Y) → y (b z) ≡ ∣ z ∣ₕ)
    (ya : (z : X) → y (a z) ≡ 0ₖ 10) (xb : (z : Y) → x (b z) ≡ 0ₖ 7)
    (m : Mix.P → D) (l : (s : X) → j (m (s , north)) ≡ a s)
    (r : (s : Y) → j (m (north , s)) ≡ b (fst e s))
    (p : Sq.P → D) (u : (s : Y) → j (p (s , north)) ≡ b (fst e s))
    (w : (s : Y) → j (p (north , s)) ≡ b (fst e s)) where
    private module T₀ = At a b e x y ax by ya xb

    abstract
      seven : Line D 7 → Line F 7 → Bij j 7
      seven c d = criterion j 6 c d (λ z → m (z , north)) x ∣_∣ₕ (idfun _) (snd (idEquiv _))
        (cong S.∣_∣₂ (funExt λ t → cong x (l t) ∙ ax t)) (letter 6)

      ten : Line D 10 → Line F 10 → Bij j 10
      ten c d = criterion j 9 c d (λ z → m (north , z)) y ∣_∣ₕ (fst e) (aut 10)
        (cong S.∣_∣₂ (funExt λ t → cong y (r t) ∙ by _)) (letter 9)

      seventeen : Line D 17 → Line F 17 → Bij j 17
      seventeen c d = criterion j 16 c d m T₀.mixed Mix.v T₀.right
        (Product.right {X} _ (fst e) (aut 17)) (T₀.cross (j ∘ m) l r) Mix.injective

      twenty : Line D 20 → Line F 20 → Bij j 20
      twenty c d = criterion j 19 c d p T₀.square (λ z → Sq.v z +ₖ Sq.v z) T₀.both
        (snd (compEquiv (_ , Product.left {Y} _ (fst e) (aut 20))
          (_ , Product.right {Y} _ (fst e) (aut 20)))) (T₀.diagonal (j ∘ p) u w) double

open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoToIsEquiv; isContr→Iso')
open import Cubical.HITs.Susp using (north)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; hLevelEM)
open import Cubical.ZCohomology.GroupStructure using (0ₖ)
open import RimCupRestrictions using (K)
open import RimProductMap using (X; Y; D; mixed; square; module Along; module A)

import CohomologyEmbedding

record Columns (F : Type₀) : Type₁ where
  field
    f₇ : Line F 7
    f₈ : Quiet F 8
    f₉ : Quiet F 9
    f₁₀ : Line F 10
    f₁₁ : Quiet F 11
    f₁₂ : Quiet F 12
    f₁₃ : Quiet F 13
    f₁₄ : Quiet F 14
    f₁₅ : Quiet F 15
    f₁₆ : Quiet F 16
    f₁₇ : Line F 17
    f₁₈ : Quiet F 18
    f₁₉ : Quiet F 19
    f₂₀ : Line F 20
    f₂₁ : Quiet F 21
    f₂₂ : Quiet F 22

module On {F : Type₀} (c : isConnected 8 F) (z : Columns F) (a : X → F) (b : Y → F)
  (e : S₊∙ 10 →∙ S₊∙ 10) (aut : (n : ℕ) → isEquiv (λ (f : Y → EM C n) → f ∘ fst e))
  (x : F → K 7) (y : F → K 10)
  (ax : (z : X) → x (a z) ≡ Tr.∣ z ∣ₕ) (by : (z : Y) → y (b z) ≡ Tr.∣ z ∣ₕ)
  (ya : (z : X) → y (a z) ≡ 0ₖ 10) (xb : (z : Y) → x (b z) ≡ 0ₖ 7) where
  module B = Along (isConnectedSubtr 3 5 c) a b e
  module Chart (frame : B.Chart) where
    open B.Chart frame
    open Columns z
    private
      module P = RimCupTest.Along j a b e aut x y ax by ya xb mixed mx my square sx sy
      abstract
        early : (n r : ℕ) → r + (2 + n) ≡ 8 → Bij j n
        early n r p H' _ = isoToIsEquiv (S.setTruncIso (Cubical.Foundations.Isomorphism.iso
          (λ (u : F → EM H' n) → u ∘ j) (λ v _ → v v₀)
          (λ v → funExt λ t → path D A.connected v v₀ t)
          (λ u → funExt λ t → path F c u (j v₀) t)))
          where
          v₀ : D
          v₀ = mixed (north , north)
          path : (U : Type₀) → isConnected 8 U → (v : U → EM H' n) → (s t : U) → v s ≡ v t
          path U q v s t = cong (Tr.rec (hLevelEM H' n) v)
            (isContr→isProp (isConnectedSubtr (2 + n) r (subst (λ i → isConnected i U) (sym p) q)) Tr.∣ s ∣ₕ Tr.∣ t ∣ₕ)

        gap : (n : ℕ) → Quiet D n → Quiet F n → Bij j n
        gap n r t V w = isoToIsEquiv (isContr→Iso' (t V w) (r V w) (pull {n = n} {V} j))

        b₇ : Bij j 7
        b₇ = P.seven A.column₇ f₇
        b₁₀ : Bij j 10
        b₁₀ = P.ten A.column₁₀ f₁₀
        b₁₇ : Bij j 17
        b₁₇ = P.seventeen A.column₁₇ f₁₇
        b₂₀ : Bij j 20
        b₂₀ = P.twenty A.column₂₀ f₂₀
    abstract
      equivalence : (V : Ab) → Small V → isEquiv (λ (f : F → EM V 22) → f ∘ j)
      equivalence V w = CohomologyEmbedding.On.equivalence j V 22
        ((((((((((((((((((((((early 0 6 refl V w , early 1 5 refl V w) , early 2 4 refl V w)
         , early 3 3 refl V w) , early 4 2 refl V w) , early 5 1 refl V w)
         , early 6 0 refl V w) , b₇ V w) , gap 8 A.column₈ f₈ V w)
         , gap 9 A.column₉ f₉ V w) , b₁₀ V w) , gap 11 A.column₁₁ f₁₁ V w)
         , gap 12 A.column₁₂ f₁₂ V w) , gap 13 A.column₁₃ f₁₃ V w) , gap 14 A.column₁₄ f₁₄ V w)
         , gap 15 A.column₁₅ f₁₅ V w) , gap 16 A.column₁₆ f₁₆ V w) , b₁₇ V w)
         , gap 18 A.column₁₈ f₁₈ V w) , gap 19 A.column₁₉ f₁₉ V w) , b₂₀ V w)
         , gap 21 A.column₂₁ f₂₁ V w) , gap 22 A.column₂₂ f₂₂ V w)
