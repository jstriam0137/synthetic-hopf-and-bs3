{-# OPTIONS --safe --cubical --guardedness --lossy-unification --syntactic-equality=1 #-}
module SeventeenShuffle where

-- A low representative of β gives a zero value for ⟨α,3,β⟩
-- after three suspensions. Its defining systems give a compatible
-- value of the companion bracket ⟨α,α,3⟩ annihilated by β.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.Group.Base using (GroupStr)
import HigherStems.Toda as Toda

private module TodaAnnihilator where
  -- A bracket value whose period is coprime to that of the last
  -- letter can be replaced by zero. Rescale just that letter,
  -- then transport its defining homotopy back along class equality.
  open import Cubical.Data.Nat using (ℕ; suc; _+_; _·_)
  open import Cubical.Data.Int.Base using (pos)
  open import Cubical.Homotopy.Group.Base using (π'Gr; 1π')
  open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; rUnitℤ·)
  open import HigherStems.ScalarComposition using (degree; source-degree)
  open import HigherStems.SuspendedDegree using (ordinary-source-degree)
  open import ThreeByThree using (Period)
  open import StemThree.TwoPrimaryReadout using (multiply)
  import HigherStems.TodaNaturality as Natural
  open ST using (∣_∣₂)

  module Right {n : ℕ} {B C D : Pointed₀}
    (f : C →∙ D) (g : B →∙ C) (h : S₊∙ (suc n) →∙ B) where
    module A = Toda.Bracket f g h
    X = π'Gr n B
    Y = π'Gr (suc n) D

    abstract
      zero : (p m a b : ℕ) → a · m ≡ suc (b · p) → Period p X ∣ h ∣₂
        → (x : fst Y) → A.Member x → Period m Y x → A.Member (1π' (2 + n))
      zero p m a b e u x v t = subst A.Member (scale x ∙ multiply Y x a m
        ∙ cong (pos a ℤ[ Y ]·_) t ∙ rUnitℤ· Y (pos a))
        (Natural.SameRightClass.member f g (h ∘∙ d) h same _ (P.member x v))
        where
        d : S₊∙ (suc n) →∙ S₊∙ (suc n)
        d = degree n (a · m)
        module P = Natural.Pre f g h d
        module G = GroupStr (snd X)
        same : ∣ h ∘∙ d ∣₂ ≡ ∣ h ∣₂
        same = source-degree n _ h ∙ cong (λ j → pos j ℤ[ X ]· ∣ h ∣₂) e
          ∙ cong (G._·_ ∣ h ∣₂) (multiply X ∣ h ∣₂ b p
            ∙ cong (pos b ℤ[ X ]·_) u ∙ rUnitℤ· X (pos b)) ∙ G.·IdR _
        scale : (y : fst Y) → P.class-map y ≡ pos (a · m) ℤ[ Y ]· y
        scale = ST.elim (λ _ → ST.isSetPathImplicit) (ordinary-source-degree n (a · m))

open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; suc)
import Cubical.HITs.PropositionalTruncation as T
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom; 1π')
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'Hom)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom; isInKer)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import HigherStems.ScalarComposition using (degree; source-degree; target-degree)
open import HigherStems.SuspendedDegree using (ordinary-degree-class)
open import SuspendedClasses using (normalize)
open import ThreeByThree using (send; Period)
import StemSeven.EtaPre as Pre
import HigherStems.TodaShuffle as Shuffle
import TodaSuspension as Suspension

open ST using (∣_∣₂)
open IsGroupHom

X = π'Gr 18 (S₊∙ 5)
Z = π'Gr 20 (S₊∙ 7)
E₅ = suspMapπ'Hom {A = S₊∙ 5} 18
E₆ = suspMapπ'Hom {A = S₊∙ 6} 19
E₇ = suspMapπ'Hom {A = S₊∙ 7} 20
Small = (x : fst X) → Period 2 Z (fst E₆ (fst E₅ x))

module At (a₅ : S₊∙ 8 →∙ S₊∙ 5) (a₆ : S₊∙ 9 →∙ S₊∙ 6)
  (a₇ : S₊∙ 10 →∙ S₊∙ 7) (a₈ : S₊∙ 11 →∙ S₊∙ 8)
  (b : S₊∙ 17 →∙ S₊∙ 7) where
  b₈ = suspMap 16 b
  b₉ = suspMap 17 b₈
  b₁₀ = suspMap 18 b₉
  b₁₁ = suspMap 19 b₁₀
  b₁₂ = suspMap 20 b₁₁
  module A = Toda.Bracket a₅ (degree 7 3) b₈
  module B = Toda.Bracket a₇ (degree 9 3) b₁₀
  private module F = Shuffle.For a₅ a₈ (degree 10 3) b₁₁
  module L = F.Outer
  private module R = F.Inner
  pre = Pre.With.At.by b₁₁ (S₊∙ 5)

  module Given (p : ∣ suspMap 7 a₅ ∣₂ ≡ ∣ a₆ ∣₂)
    (q : ∣ suspMap 8 a₆ ∣₂ ≡ ∣ a₇ ∣₂) (r : ∣ suspMap 9 a₇ ∣₂ ≡ ∣ a₈ ∣₂)
    (u : Period 3 (π'Gr 7 (S₊∙ 5)) ∣ a₅ ∣₂)
    (v : Period 3 (π'Gr 16 (S₊∙ 7)) ∣ b ∣₂)
    (small : Small) where
    private
      module U = GroupStr (snd Z)
      module V = GroupStr (snd (π'Gr 21 (S₊∙ 8)))
      normalize' = λ {m} {A : Pointed₀} (x : S₊∙ (suc m) →∙ A) → cong ∣_∣₂ (normalize m x)
      abstract
        target : Period 3 (π'Gr 19 (S₊∙ 10)) ∣ b₁₀ ∣₂
        target = send {n = 3} (suspMapπ'Hom {A = S₊∙ 9} 18) ∣ b₉ ∣₂
          (send {n = 3} (suspMapπ'Hom {A = S₊∙ 8} 17) ∣ b₈ ∣₂
            (send {n = 3} (suspMapπ'Hom {A = S₊∙ 7} 16) ∣ b ∣₂ v))

        origin : T.∥ A.Candidate ∥₁
        origin = A.from-null-classes (source-degree 7 3 a₅ ∙ u)
          (target-degree b 3 ∙ send {n = 3} (suspMapπ'Hom {A = S₊∙ 7} 16) ∣ b ∣₂ v)

        twice : (x : fst X) → A.Member x → B.Member (fst E₆ (fst E₅ x))
        twice x h = subst B.Member (cong U.inv (presinv (snd E₆) _) ∙ GroupTheory.invInv Z _)
          (Suspension.Between.member-at a₆ (degree 8 3) b₉ a₇ (degree 9 3) b₁₀
            (normalize' a₆ ∙ q) (ordinary-degree-class 8 3) (normalize' b₉) _
            (Suspension.Between.member-at a₅ (degree 7 3) b₈ a₆ (degree 8 3) b₉
              (normalize' a₅ ∙ p) (ordinary-degree-class 7 3) (normalize' b₈) x h))

        zero : B.Member (1π' 21)
        zero = T.rec T.squash₁ (λ { (x , h) →
          TodaAnnihilator.Right.zero a₇ (degree 9 3) b₁₀ 3 2 2 1 refl target _ (twice x h) (small x) }) origin

    abstract
      inner : R.Member (1π' 22)
      inner = subst R.Member (cong V.inv (pres1 (snd E₇)) ∙ GroupTheory.inv1g (π'Gr 21 (S₊∙ 8)))
        (Suspension.Between.member-at a₇ (degree 9 3) b₁₀ a₈ (degree 10 3) b₁₁
          (normalize' a₇ ∙ r) (ordinary-degree-class 9 3) (normalize' b₁₀) _ zero)

      outer : ∣ a₅ ∘∙ a₈ ∣₂ ≡ 1π' 11 → T.∥ Σ[ c ∈ L.Candidate ] isInKer pre (fst c) ∥₁
      outer h = T.map2 (λ { l ((m , n) , t) → L.from-choices (l , m) ,
        cong (fst (π'∘∙Hom 21 (L.representative l m))) (sym (normalize' b₁₁))
        ∙ F.vanishing-classes l m n t }) (Iso.fun ST.PathIdTrunc₀Iso h) inner
