{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module RimLocalizedKernel where

-- The two lifts are detected independently in π₂₀(S⁴) by the
-- quaternionic splitting. This exhausts the two possible 3-axes
-- of the relative James fibre.

open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import ThreeByThree using (send; Period)

private module RimAxisLifts where
  -- A suspended ten-stem product from either quaternionic axis
  -- disappears in J₂(S⁴) as soon as its class has period three.
  open import Cubical.Foundations.Prelude
  open import Cubical.Foundations.Function using (_∘_)
  open import Cubical.Foundations.Pointed
  open import Cubical.Foundations.GroupoidLaws using (rUnit)
  open import Cubical.Foundations.Isomorphism using (Iso)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Data.Sigma using (ΣPathP)
  open import Cubical.HITs.Susp using (north; south; merid)
  import Cubical.HITs.SetTruncation as ST
  import Cubical.HITs.PropositionalTruncation as T
  open import Cubical.Homotopy.Loopspace using (Ω)
  open import Cubical.Homotopy.Group.Base using (π'Gr; π'-comm; π'∘∙Hom; 1π')
  open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom; suspMap; botᵣIso)
  open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
  open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_)
  open import ThirdCubicLifting using (module A)
  open import HopfLiftDesuspension using (suspend-composite-at)
  import StemSeven.EtaPre as P
  open import Cubical.Algebra.Group.Morphisms using (GroupEquiv)
  open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv; GroupEquiv→GroupHom)
  open import Cubical.Foundations.Equiv using (retEq)
  open import RelativeMultiple using (Killed)
  open import StemSeven.JamesReading using (module M)
  open import ThirdCubicProductMap using (read; R)
  open IsGroupHom
  open ST using (∣_∣₂)

  U = π'Gr 19 (S₊∙ 4)
  B = π'Gr 16 (S₊∙ 7)
  J₂ = π'Gr 9 M.stage
  p = M.Q.fib→A 19
  E₃ = suspMapπ'Hom {A = S₊∙ 3} 18
  E₇ = suspMapπ'Hom {A = S₊∙ 7} 16
  E₈ = suspMapπ'Hom {A = S₊∙ 8} 17
  E₉ = suspMapπ'Hom {A = S₊∙ 9} 18
  E = compGroupHom (compGroupHom E₇ E₈) E₉

  module At (small : Killed 2 (π'Gr 10 (S₊∙ 5))) where
    private
      e = M.InDegree.equiv 9 (0 , refl)
      module V = GroupStr (snd (π'Gr 19 M.stage))
      abstract
        two : Killed 2 J₂
        two x = cong (pos 2 ℤ[ J₂ ]·_) (sym (retEq (fst e) x))
          ∙ send {n = 2} (GroupEquiv→GroupHom (invGroupEquiv e)) _ (small _)

        after : (z : S₊∙ 10 →∙ S₊∙ 4) (v : fst B) →
          Period 2 (π'Gr 19 M.stage) (fst (M.Q.A→B 19) (fst (π'∘∙Hom 19 z) (fst E v)))
        after z = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
          subst (Period 2 (π'Gr 19 M.stage)) (cong ∣_∣₂
            (∘∙-assoc M.bottom z (suspMap 18 (suspMap 17 (suspMap 16 g)))))
            (send {n = 2} (P.With.At.by (suspMap 17 (suspMap 16 g)) M.stage)
              ∣ M.bottom ∘∙ z ∣₂ (two _))

    abstract
      lift-product : (z : S₊∙ 10 →∙ S₊∙ 4) (v : fst B) (x : fst U) →
        x ≡ fst (π'∘∙Hom 19 z) (fst E v) → Period 3 U x → isInIm p x
      lift-product z v x l t = M.Q.Ker-A→B⊂Im-fib→A 19 x
        (sym (V.·IdR _) ∙ cong (fst (M.Q.A→B 19) x V.·_) (sym (subst (Period 2 (π'Gr 19 M.stage))
          (sym (cong (fst (M.Q.A→B 19)) l)) (after z v))) ∙ send {n = 3} (M.Q.A→B 19) x t)

      top : (q : S₊∙ 7 →∙ S₊∙ 4) (a : S₊∙ 10 →∙ S₊∙ 7) (v : fst B) →
        let x = fst (π'∘∙Hom 19 q) (fst (π'∘∙Hom 19 a) (fst E v)) in
        Period 3 U x → isInIm p x
      top q a v = lift-product (q ∘∙ a) v _ (sym (at (fst E v)))
        where
        at : (u : fst (π'Gr 19 (S₊∙ 10))) → fst (π'∘∙Hom 19 (q ∘∙ a)) u ≡
          fst (π'∘∙Hom 19 q) (fst (π'∘∙Hom 19 a) u)
        at = ST.elim (λ _ → ST.isSetPathImplicit) λ g → cong ∣_∣₂ (∘∙-assoc q a g)

    module Lower (b : S₊∙ 8 →∙ S₊∙ 5) where
      class : fst B → fst R → fst U
      class v a = fst E₃ (fst (read a) (fst (π'∘∙Hom 17 b) (fst E₇ v)))
      private
        module Given (a : S₊∙ 5 →∙ Ω (S₊∙ 3)) where
          u = Iso.fun (botᵣIso {A = S₊∙ 2} 8) (a ∘∙ b)
          z = suspMap 8 u
          abstract
            formula : (v : fst B) → class v ∣ a ∣₂ ≡ fst (π'∘∙Hom 19 z) (fst E v)
            formula = ST.elim (λ _ → ST.isSetPathImplicit) λ g →
              cong (fst E₃ ∘ fst (A.up 17)) (cong ∣_∣₂ (sym (∘∙-assoc a b (suspMap 16 g))))
              ∙ cong ∣_∣₂ (cong (suspMap 18) (sym (up g)) ∙ suspend-composite-at 8 18 u (suspMap 17 (suspMap 16 g)))
              where
              up : (g : S₊∙ 17 →∙ S₊∙ 7) → u ∘∙ suspMap 17 (suspMap 16 g) ≡
                Iso.fun (botᵣIso {A = S₊∙ 2} 18) ((a ∘∙ b) ∘∙ suspMap 16 g)
              up g = cong (u ∘∙_) (sym (P.With.to-normal (suspMap 16 g)))
                ∙ ΣPathP (funExt (λ { north → refl ; south → refl ; (merid x i) → refl }) , sym (rUnit refl))

      abstract
        bottom : (v : fst B) (a : fst R) → Period 3 U (class v a) → isInIm p (class v a)
        bottom v = ST.elim (λ _ → isProp→isSet (λ _ _ → funExt (λ _ → T.squash₁ _ _)))
          λ a → lift-product (Given.z a) v _ (Given.formula a v)

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; π'-comm; 1π')
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInIm)
open import StemSeven.FourthStem using (q)
open import StemSeven.Cyclic120 using (module Chart)
open import StemThree.TwoPrimaryReadout using (multiply)
open import UnstableClient using (quaternionic; eleven-five)
open import PrimeTransfer using (Reduced; module Along)
open import ThirdCubicProductMap using (U)
open import ThirteenAlphaBeta using (low; low-three)
open RimAxisLifts using (E₃; p) renaming (U to G)
open import SaturatedKernel using (Hits; DividesKernel)

import TernaryPairHits
import RimLocalizedBound
import SixteenThird as L
import AlphaBetaSubgroup as K
import AlphaBetaFive as P
import BetaSeven as β
import BetaOne as B
import ThirteenOddSpheres as Odd
open IsGroupHom

private
  module A = RimAxisLifts.At (Chart.period 1 _ eleven-five)
  module X = GroupStr (snd G)
  module R = TernaryPairHits.At (π'-comm 18 {A = S₊∙ 7}) L.comm (quaternionic 18)
  a = π'∘∙Hom 19 q
  y = fst L.map P.second
  abstract
    lower : Reduced 3 U
    lower x e = Odd.Five.odd 4 x (multiply U x 3 3 ∙ e)
    upper : Reduced 3 (π'Gr 19 (S₊∙ 7))
    upper x e = Odd.Seven.odd 4 x (multiply (π'Gr 19 (S₊∙ 7)) x 3 3 ∙ e)

    three : Period 3 L.G y
    three = send {n = 3} L.map P.second P.three

    live : ¬ (y ≡ 1π' 19)
    live z = K.five (Along.reflect 3 (π'-comm 16 {A = S₊∙ 5}) L.comm L.map L.square lower
      P.second P.three z)

    first : isInIm p (fst (fst (quaternionic 18)) (low , 1π' 19))
    first = subst (isInIm p) (sym (cong (fst a low X.·_) (pres1 (snd E₃)) ∙ X.·IdR _))
      (A.top q (B.α₁ 2) β.β₁ (send {n = 3} a low low-three))

    second : isInIm p (fst (fst (quaternionic 18)) (1π' 20 , y))
    second = subst (isInIm p) (sym (cong (X._· fst E₃ y) (pres1 (snd a)) ∙ X.·IdL _))
      (A.Lower.bottom (B.α₁ 0) β.β₁ L.Basis.α (send {n = 3} E₃ y three))

abstract
  hits : Hits 9 3 p
  hits = R.Mark.hits p low y low-three three K.seven live first second

  divide : DividesKernel 3 p
  divide = RimLocalizedBound.divide (R.reduced upper L.reduced) hits
