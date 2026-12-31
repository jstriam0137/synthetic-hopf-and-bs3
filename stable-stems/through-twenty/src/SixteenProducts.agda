{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SixteenProducts where

-- Both components of ΩS⁴ give products in π₂₁(S⁵) through a
-- ternary class in π₁₁(S⁵), so both vanish on the α₁β₁ direction.
open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'; 1π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap; botᵣIso)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import StemSeven.TorsionTransfer using (inverse)
open import ThreeByThree using (send; Period)
open import RelativeMultiple using (Killed)
open import PrimaryHeight using (cancel)
open import ThirdCubicLifting using (module A)
open import ThirdCubicProductMap using (R; read)
open import HopfLiftDesuspension using (suspend-composite-at)
import StemSeven.EtaPre as P
open IsGroupHom
open ST using (∣_∣₂)

H = π'Gr 10 (S₊∙ 5)
E₄ = suspMapπ'Hom {A = S₊∙ 4} 19
E₃ = suspMapπ'Hom {A = S₊∙ 3} 18
E² = compGroupHom E₃ E₄

module At (two : Killed 2 H) where
  private
    abstract
      vanishes : (x : fst H) → Period 3 H x → x ≡ 1π' 11
      vanishes x t = cancel {H} 3 2 (inverse 3 2 2 1 refl) x t (two x)

    module Small (u : S₊∙ 8 →∙ Ω (S₊∙ 3))
                 (p : Period 3 (π'Gr 7 (Ω (S₊∙ 3))) ∣ u ∣₂) where
      b = Iso.fun (botᵣIso {A = S₊∙ 2} 8) u
      c = suspMap 8 b
      d = suspMap 9 c
      f = compGroupHom (A.up 7) (compGroupHom
        (suspMapπ'Hom {A = S₊∙ 3} 8) (suspMapπ'Hom {A = S₊∙ 4} 9))
      abstract
        lower : ∣ d ∣₂ ≡ 1π' 11
        lower = vanishes _ (send {n = 3} f ∣ u ∣₂ p)

        hit : (β : S₊∙ 18 →∙ S₊∙ 8) → isInKer E² (fst (A.up 17) ∣ u ∘∙ β ∣₂)
        hit β = cong (fst E²) (cong ∣_∣₂ (sym up))
          ∙ cong ∣_∣₂ (cong (suspMap 19) (suspend-composite-at 8 18 b β')
            ∙ suspend-composite-at 9 19 c β'')
          ∙ cong (fst t) lower ∙ pres1 (snd t)
          where
          β' : S₊∙ 19 →∙ S₊∙ 9
          β' = suspMap 17 β
          β'' : S₊∙ 20 →∙ S₊∙ 10
          β'' = suspMap 18 β'
          t : GroupHom H (π'Gr 20 (S₊∙ 5))
          t = P.With.At.by β'' (S₊∙ 5)
          up : b ∘∙ β' ≡ Iso.fun (botᵣIso {A = S₊∙ 2} 18) (u ∘∙ β)
          up = cong (b ∘∙_) (sym (P.With.to-normal β))
            ∙ ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl })
              , sym (rUnit refl))

    module Large (u : S₊∙ 10 →∙ S₊∙ 4)
                 (p : Period 3 (π'Gr 9 (S₊∙ 4)) ∣ u ∣₂) where
      abstract
        hit : (β : S₊∙ 20 →∙ S₊∙ 10) → isInKer E₄ ∣ u ∘∙ β ∣₂
        hit β = cong ∣_∣₂ (suspend-composite-at 9 19 u β)
          ∙ cong (fst (P.With.At.by β (S₊∙ 5))) (vanishes _
            (send {n = 3} (suspMapπ'Hom {A = S₊∙ 4} 9) ∣ u ∣₂ p))
          ∙ pres1 (snd (P.With.At.by β (S₊∙ 5)))

  abstract
    small : (α : S₊∙ 8 →∙ S₊∙ 5) → Period 3 (π'Gr 7 (S₊∙ 5)) ∣ α ∣₂ →
      (x : fst R) (β : π' 18 (S₊∙ 8)) → isInKer E² (fst (read x) (fst (π'∘∙Hom 17 α) β))
    small α p = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
      λ a → ST.elim (λ _ → ST.isSetPathImplicit) λ β →
        cong (λ z → fst E² (fst (A.up 17) ∣ z ∣₂)) (sym (∘∙-assoc a α β))
        ∙ Small.hit (a ∘∙ α) (send {n = 3} (π'∘∙Hom 7 a) ∣ α ∣₂ p) β

    large : (α : S₊∙ 10 →∙ S₊∙ 7) → Period 3 (π'Gr 9 (S₊∙ 7)) ∣ α ∣₂ →
      (q : S₊∙ 7 →∙ S₊∙ 4) (β : π' 20 (S₊∙ 10)) →
      isInKer E₄ (fst (π'∘∙Hom 19 q) (fst (π'∘∙Hom 19 α) β))
    large α p q = ST.elim (λ _ → ST.isSetPathImplicit) λ β →
      cong (λ z → fst E₄ ∣ z ∣₂) (sym (∘∙-assoc q α β))
      ∙ Large.hit (q ∘∙ α) (send {n = 3} (π'∘∙Hom 9 q) ∣ α ∣₂ p) β
