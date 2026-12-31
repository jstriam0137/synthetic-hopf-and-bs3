{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventeenSuspension where

-- Double suspension on π₂₀(S³) has two types of contributions.
-- The bottom part of the cubic fibre becomes 3-divisible, and
-- the part seen by H₃ vanishes on the suspended β product.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap; botᵣIso)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import ThreeByThree using (send)
open import ThirdCubicLifting using (module A)
open import HopfLiftDesuspension using (suspend-composite-at)
import StemSeven.EtaPre as P
import ScalarDivision
import SeventeenShuffle as Low
open IsGroupHom
open ST using (∣_∣₂)

G = π'Gr 19 (S₊∙ 3)
H = π'Gr 21 (S₊∙ 5)
Z = π'Gr 18 (Ω (S₊∙ 3))
module D = ScalarDivision.At H (π'-comm 20 {A = S₊∙ 5}) 3
E₃ = suspMapπ'Hom {A = S₊∙ 3} 19
E₄ = suspMapπ'Hom {A = S₊∙ 4} 20
E² = compGroupHom E₃ E₄
read = compGroupHom (A.up 18) E²

module Bottom (a : S₊∙ 5 →∙ Ω (S₊∙ 3)) (small : Low.Small) where
  private
    u = Iso.fun (botᵣIso {A = S₊∙ 2} 5) a
    v = suspMap 5 u
    w = suspMap 6 v
    E₇ = suspMapπ'Hom {A = S₊∙ 7} 20
    post = π'∘∙Hom 21 w
    pre = π'∘∙Hom 18 a

    abstract
      formula : (x : fst Low.X) → fst read (fst pre x) ≡
        fst post (fst E₇ (fst Low.E₆ (fst Low.E₅ x)))
      formula = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong (fst E²) (cong ∣_∣₂ (sym (up f)))
        ∙ cong ∣_∣₂ (cong (suspMap 20) (suspend-composite-at 5 19 u (suspMap 18 f))
          ∙ suspend-composite-at 6 20 v (suspMap 19 (suspMap 18 f)))
        where
        up : (f : S₊∙ 19 →∙ S₊∙ 5) →
          u ∘∙ suspMap 18 f ≡ Iso.fun (botᵣIso {A = S₊∙ 2} 19) (a ∘∙ f)
        up f = cong (u ∘∙_) (sym (P.With.to-normal f))
          ∙ ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , sym (rUnit refl))

  abstract
    divides : (x : fst Low.X) → D.Has (fst read (fst pre x))
    divides x = D.drop 2 2 1 refl _ T.∣ 1π' 22 ,
      IsGroupHom.pres1 (snd D.P) ∙ sym
        (cong (D.times 2) (formula x)
          ∙ send {n = 2} post _ (send {n = 2} E₇ _ (small x))) ∣₁

module Top (g : S₊∙ 19 →∙ S₊∙ 9) where
  h = suspMap 18 g
  k = suspMap 19 h
  l = suspMap 20 k
  pre = P.With.At.by g (S₊∙ 3)
  post = P.With.At.by k (S₊∙ 5)
  X = π'Gr 9 (S₊∙ 3)
  Y = π'Gr 11 (S₊∙ 5)
  abstract
    killed : ((x : fst Y) → isInKer post x) → (y : fst X) → isInKer E² (fst pre y)
    killed t = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ∣_∣₂ (cong (suspMap 20) (suspend-composite-at 9 19 f h)
        ∙ suspend-composite-at 10 20 (suspMap 9 f) k)
      ∙ t ∣ suspMap 10 (suspMap 9 f) ∣₂
