{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module FourteenFirstSuspension where

-- Both generators of π₁₆(S³) factor through S⁶. The factor S⁶ → S²
-- in each Hopf projection has trivial suspension. Thus the bottom
-- suspension vanishes on the fourteenth diagonal as well.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (invEq; secEq)
open import Cubical.Data.Nat.Base using (ℕ)
open import Cubical.Data.Int.Base using (pos)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as S
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'; π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ'Hom)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Algebra.Group.Base using (GroupStr)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; isSetGroupHom)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·)
open import SuspensionComposition using (iterate; module Post)
open import HopfLiftDesuspension using (lift-over-sphere)
open import StemSeven.EtaPre using (module With)
open import PrimaryFactor using (d)
open import JamesMuAxis using (C; G)
open import ThreeImage using (bottom)
open import TenthSuspensions using (A)
open import ThirteenThirdChart using (P; sixteen-three)
import JamesFirstSuspension as First
import JamesMuPoint as Mu
import AlphaBetaMark as AB
import ThirdSquare
import BetaFive
open S using (∣_∣₂)
open IsGroupHom

E = suspMapπ'Hom {A = S₊∙ 2} 15
via = compGroupHom (π'∘∙Hom 15 HopfMap) E

private
  R = π'Gr 16 (S₊∙ 3)
  module X = GroupStr (snd R)
  after : π' 6 (S₊∙ 3) → GroupHom C G
  after = S.rec isSetGroupHom λ a → compGroupHom (iterate 12 2 3) (π'∘∙Hom 15 a)

  abstract
    factors : (a : S₊∙ 6 →∙ S₊∙ 3) (v : π' 16 (S₊∙ 6)) → isInKer via (fst (π'∘∙Hom 15 a) v)
    factors a = S.elim (λ _ → S.isSetPathImplicit) λ g →
      let h = HopfMap ∘∙ a
          pre = With.At.by g (S₊∙ 3)
      in cong (fst E) (cong ∣_∣₂ (sym (∘∙-assoc HopfMap a g)))
        ∙ Post.natural 15 5 1 h 1 ∣ g ∣₂
        ∙ cong (fst pre) (First.zero ∣ h ∣₂) ∙ pres1 (snd pre)

    even : (a : π' 6 (S₊∙ 3)) → isInKer via (fst (after a) (fst bottom Mu.m))
    even = S.elim (λ _ → S.isSetPathImplicit) λ a → factors a (fst (iterate 12 2 3) (fst bottom Mu.m))

    odd : (y : fst (A 5)) (a : π' 6 (S₊∙ 3)) → isInKer via (fst (AB.after a) y)
    odd y = S.elim (λ _ → S.isSetPathImplicit) λ a → factors a (fst (iterate 14 4 1) y)

    beta : isInKer via AB.product
    beta = T.rec (S.squash₂ _ _) (λ { (v , t) → cong (fst via) (AB.marked v t)
      ∙ odd v ThirdSquare.x }) BetaFive.exists

    axis : (x : fst G) → isInKer via x → (n : ℕ) → isInKer via (pos n ℤ[ G ]· x)
    axis x z n = homPresℤ· via x (pos n) ∙ cong (pos n ℤ[ R ]·_) z ∙ rUnitℤ· R (pos n)

    both : (c : fst P) → isInKer via (fst (fst sixteen-three) c)
    both (i , j) =
      pres· (snd via) (pos (fst i) ℤ[ G ]· Mu.x) (pos (fst j) ℤ[ G ]· AB.product)
      ∙ cong₂ X._·_ (axis Mu.x (even d) (fst i)) (axis AB.product beta (fst j)) ∙ X.·IdR X.1g

abstract
  hopf : (v : fst G) → isInKer via v
  hopf v = cong (fst via) (sym (secEq (fst sixteen-three) v)) ∙ both (invEq (fst sixteen-three) v)

  zero : (x : π' 16 (S₊∙ 2)) → isInKer E x
  zero = S.elim (λ _ → S.isSetPathImplicit) λ u →
    let (a , t) = lift-over-sphere 13 u in cong (fst E) (sym (cong ∣_∣₂ t)) ∙ hopf ∣ a ∣₂
